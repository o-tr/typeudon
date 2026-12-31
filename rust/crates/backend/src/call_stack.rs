//! Expand frame operations after every body has allocated its private slots,
//! but before optimization and continuation-address relocation.
use super::*;
use typeudon_externs::Element;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    pub(super) fn lower_call_stack(
        &mut self,
        routines: &[frame_liveness::Routine],
        roots: &HashSet<LabelId>,
    ) -> Result<Option<(LabelId, SlotId)>> {
        if !self
            .buffer
            .code
            .iter()
            .any(|op| matches!(op, Instruction::SaveFrame(_)))
        {
            return Ok(None);
        }
        // LabelAddress initialization runs once after final layout, not during
        // invocation. Source-only relocation cells need no recursive restore.
        let mut protected = HashSet::default();
        for place in self
            .storage
            .fields
            .values()
            .chain(self.storage.modules.values().flatten())
        {
            protected.extend(place.value.payload);
            protected.extend(place.value.tag);
        }
        protected.extend(
            self.buffer
                .heap
                .iter()
                .enumerate()
                .filter_map(|(index, slot)| {
                    entry_completion::EXPORTS
                        .contains(&slot.symbol.as_str())
                        .then_some(SlotId(index))
                }),
        );
        let readonly = instruction::frame_readonly::copy_sources(&self.buffer.code, &protected);
        for slots in self.call.frame_slots.values_mut() {
            slots.retain(|slot| !readonly.contains(slot));
        }
        let mut restore_of = HashMap::default();
        let mut open = HashMap::default();
        for (index, op) in self.buffer.code.iter().enumerate() {
            match op {
                Instruction::SaveFrame(function) => {
                    open.insert(*function, index);
                }
                Instruction::RestoreFrame(function) => {
                    if let Some(save) = open.remove(function) {
                        restore_of.insert(save, index);
                    }
                }
                _ => {}
            }
        }
        // The sets are chosen on the code as emitted, before the cells below exist.
        let preserved = frame_liveness::preserved_slots(
            &self.buffer.code,
            &self.buffer.extern_inputs,
            &self.call.frames,
            &self.call.frame_slots,
            &restore_of,
            &|function| self.facts.exceptions.escapes(function),
            routines,
        )
        .unwrap_or_default();
        let unchanged = frame_unchanged::unchanged_slots(
            &self.buffer.code,
            &self.buffer.extern_inputs,
            roots,
            &self.call.frames,
            &self.call.frame_slots,
            routines,
            &preserved.entry_live,
        );
        let first_cell = self.buffer.heap.len();
        let code = std::mem::take(&mut self.buffer.code);
        let frames = std::mem::take(&mut self.call.frame_slots);
        // No entry-time reset of `depth`. Saves and restores pair up, so an entry that aborted
        // leaves blocks above the depth that nothing reads again; resetting would cost
        // instructions on every entry.
        // Why the saves and restores are found first and the code between them moved in runs: a
        // program has hundreds of thousands of instructions and a dozen frame operations, and
        // matching and pushing every instruction one at a time cost more than the lowering.
        let mut operations = Vec::new();
        for (position, op) in code.iter().enumerate() {
            let (Instruction::SaveFrame(function) | Instruction::RestoreFrame(function)) = op
            else {
                continue;
            };
            let slots = preserved.at.get(&position).unwrap_or(&frames[function]);
            let slots: Vec<SlotId> = match unchanged.get(function) {
                Some(unchanged) => slots
                    .iter()
                    .copied()
                    .filter(|slot| !unchanged.contains(slot))
                    .collect(),
                None => slots.clone(),
            };
            let save = matches!(op, Instruction::SaveFrame(_));
            operations.push((position, save, self.frame_groups(&slots)));
        }
        let blocks = self.frame_blocks(&operations)?;
        let mut indices = HashMap::default();
        let mut rebuilt = Vec::with_capacity(code.len() + 4096);
        let mut rest = code.into_iter();
        let mut consumed = 0;
        let mut growth = None;
        for (position, save, groups) in &operations {
            rebuilt.extend(rest.by_ref().take(position - consumed));
            consumed = position + 1;
            rest.next();
            // Why each lowering is written to an empty buffer and appended: every helper below
            // reads the buffer only from the length it had when it started.
            if let Some(blocks) = &blocks {
                if *save {
                    self.save_frame(blocks, groups, &mut indices)?;
                } else {
                    self.restore_frame(blocks, groups, &mut indices)?;
                }
            }
            rebuilt.append(&mut self.buffer.code);
        }
        rebuilt.extend(rest);
        if let Some(blocks) = &blocks {
            self.grow_frame_blocks(blocks, &mut indices)?;
            rebuilt.append(&mut self.buffer.code);
            growth = Some((blocks.grow, blocks.grow_return));
        }
        self.buffer.code = rebuilt;
        self.call
            .frame_scratch
            .extend((first_cell..self.buffer.heap.len()).map(SlotId));
        Ok(growth)
    }

    /// The slots of one frame operation by element type: scalars and strings in a block of their
    /// own type so that nothing is boxed, everything else in an `object[]` block.
    fn frame_groups(&self, slots: &[SlotId]) -> Vec<FrameGroup> {
        let mut groups: Vec<FrameGroup> = Vec::new();
        for slot in slots {
            let element = self.buffer.heap[slot.0]
                .ty
                .converted()
                .unwrap_or(Element::Object);
            match groups.iter_mut().find(|(owner, _)| *owner == element) {
                Some((_, group)) => group.push(*slot),
                None => groups.push((element, vec![*slot])),
            }
        }
        groups
    }

    /// One storage per element type: columns indexed by depth while the largest group any
    /// operation saves is small, otherwise a table of one block per depth. `None` when no
    /// operation saves anything.
    fn frame_blocks(
        &mut self,
        operations: &[(usize, bool, Vec<FrameGroup>)],
    ) -> Result<Option<FrameBlocks>> {
        let mut sizes: Vec<(Element, usize)> = Vec::new();
        for (_, _, groups) in operations {
            for (element, slots) in groups {
                match sizes.iter_mut().find(|(owner, _)| owner == element) {
                    Some((_, size)) => *size = (*size).max(slots.len()),
                    None => sizes.push((*element, slots.len())),
                }
            }
        }
        if sizes.is_empty() {
            return Ok(None);
        }
        let mut kinds = Vec::new();
        for (element, size) in sizes {
            let array = format!("System{}Array", element.name());
            // Why not blocks for every size: a block costs a table read on each save and
            // restore and an allocation per depth, which a few slots do not win back. Why not
            // columns for every size: each is a heap cell and its own growth code, and a
            // reference column is cleared by one store per slot instead of one `Array.Clear`.
            let columns = if Self::holds_references(element) {
                2
            } else {
                4
            };
            let layout = if size <= columns {
                Layout::Columns {
                    columns: (0..size)
                        .map(|_| self.heap_cell("frame_stack", &array))
                        .collect(),
                    fresh: self.heap_cell("frame_stack_grown", &array),
                    null: Self::holds_references(element).then(|| {
                        self.heap_cell("frame_null", &format!("System{}", element.name()))
                    }),
                }
            } else {
                Layout::Blocks {
                    table: self.heap_cell("frame_table", "SystemObjectArray"),
                    block: self.heap_cell("frame_stack", &array),
                }
            };
            kinds.push(BlockKind {
                element,
                size,
                layout,
            });
        }
        let blocks = FrameBlocks {
            depth: self.int32_temporary().0,
            cap: self.int32_temporary().0,
            over: self.temporary(ScalarKind::Boolean).slot,
            fresh: kinds
                .iter()
                .any(|kind| matches!(kind.layout, Layout::Blocks { .. }))
                .then(|| self.heap_cell("frame_table_grown", "SystemObjectArray")),
            grow: self.label(),
            grow_return: self.address_slot(),
            kinds,
        };
        // Why only cells that code refers to: the list is dropped whole when one of its cells is
        // pruned as unreferenced, and the start fold then replays the stack as program state.
        let mut stack = vec![blocks.depth, blocks.cap];
        stack.extend(blocks.fresh);
        for kind in &blocks.kinds {
            match &kind.layout {
                Layout::Columns { columns, fresh, .. } => {
                    stack.extend(columns);
                    stack.push(*fresh);
                }
                Layout::Blocks { table, block } => stack.extend([*table, *block]),
            }
        }
        self.call.frame_stacks.push(stack);
        Ok(Some(blocks))
    }

    fn holds_references(element: Element) -> bool {
        matches!(element, Element::String | Element::Object)
    }

    fn kind_of(blocks: &FrameBlocks, element: Element) -> &BlockKind {
        blocks
            .kinds
            .iter()
            .find(|kind| kind.element == element)
            .expect("a block kind exists for every group")
    }

    fn save_frame(
        &mut self,
        blocks: &FrameBlocks,
        groups: &[FrameGroup],
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        if groups.is_empty() {
            return Ok(());
        }
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[blocks.depth, blocks.cap],
            blocks.over,
        );
        let fits = self.label();
        self.push(blocks.over);
        self.buffer.code.push(Instruction::JumpIfFalse(fits));
        // The growth routine returns to `fits`, so the check is not repeated.
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: fits,
        });
        self.copy(address, blocks.grow_return);
        self.buffer.code.push(Instruction::Jump(blocks.grow));
        self.mark(&fits);
        for (element, slots) in groups {
            let kind = Self::kind_of(blocks, *element);
            match &kind.layout {
                Layout::Columns { columns, .. } => {
                    for (column, slot) in columns.iter().zip(slots) {
                        self.store_frame_element(*element, *column, blocks.depth, *slot);
                    }
                }
                Layout::Blocks { table, block } => {
                    self.abi_extern(
                        KnownExtern::ObjectGet.signature(),
                        &[*table, blocks.depth],
                        *block,
                    );
                    for (offset, slot) in slots.iter().copied().enumerate() {
                        let index = self.frame_index(indices, offset)?;
                        self.store_frame_element(*element, *block, index, slot);
                    }
                }
            }
        }
        let one = self.frame_index(indices, 1)?;
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[blocks.depth, one],
            blocks.depth,
        );
        Ok(())
    }

    fn restore_frame(
        &mut self,
        blocks: &FrameBlocks,
        groups: &[FrameGroup],
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        if groups.is_empty() {
            return Ok(());
        }
        let one = self.frame_index(indices, 1)?;
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[blocks.depth, one],
            blocks.depth,
        );
        for (element, slots) in groups {
            let kind = Self::kind_of(blocks, *element);
            // A reference left behind would stay reachable until the depth is used again,
            // which the per-call frames of the linked chain never did.
            let references = Self::holds_references(*element);
            match &kind.layout {
                Layout::Columns { columns, null, .. } => {
                    for (column, slot) in columns.iter().zip(slots) {
                        self.abi_extern(
                            &ids::array_get(element.name()),
                            &[*column, blocks.depth],
                            *slot,
                        );
                        if let Some(null) = null {
                            self.store_frame_element(*element, *column, blocks.depth, *null);
                        }
                    }
                }
                Layout::Blocks { table, block } => {
                    self.abi_extern(
                        KnownExtern::ObjectGet.signature(),
                        &[*table, blocks.depth],
                        *block,
                    );
                    for (offset, slot) in slots.iter().copied().enumerate() {
                        let index = self.frame_index(indices, offset)?;
                        self.abi_extern(&ids::array_get(element.name()), &[*block, index], slot);
                    }
                    if references {
                        let zero = self.frame_index(indices, 0)?;
                        let count = self.frame_index(indices, slots.len())?;
                        self.push(*block);
                        self.push(zero);
                        self.push(count);
                        self.buffer.code.push(Instruction::Extern(
                            KnownExtern::ArrayClear.signature().into(),
                            3,
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn store_frame_element(
        &mut self,
        element: Element,
        array: SlotId,
        index: SlotId,
        value: SlotId,
    ) {
        self.push(array);
        self.push(index);
        self.push(value);
        self.buffer.code.push(Instruction::Extern(
            ids::array_set(element.name()).into(),
            3,
        ));
    }

    /// Copies the first `length` elements of `from` to `to`, when there are any.
    fn copy_frames(
        &mut self,
        blocks: &FrameBlocks,
        from: SlotId,
        to: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        // Copying from the initial null array would throw; nothing is live at capacity 0.
        let zero = self.frame_index(indices, 0)?;
        self.abi_extern(
            KnownExtern::IntGreater.signature(),
            &[blocks.cap, zero],
            blocks.over,
        );
        let empty = self.label();
        self.push(blocks.over);
        self.buffer.code.push(Instruction::JumpIfFalse(empty));
        for slot in [from, to, blocks.cap] {
            self.push(slot);
        }
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ArrayCopyArrayArrayInt32.signature().into(),
            3,
        ));
        self.mark(&empty);
        Ok(())
    }

    /// Doubles the capacity (at least eight depths), and gives every table the blocks of the
    /// new depths. Why one routine: growth is rare and every save site would otherwise repeat it.
    fn grow_frame_blocks(
        &mut self,
        blocks: &FrameBlocks,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let next = self.int32_temporary().0;
        self.mark(&blocks.grow);
        let two = self.frame_index(indices, 2)?;
        let eight = self.frame_index(indices, 8)?;
        self.abi_extern(KnownExtern::IntMul.signature(), &[blocks.cap, two], next);
        self.abi_extern(KnownExtern::IntAdd.signature(), &[next, eight], next);
        let mut tables = Vec::new();
        for kind in &blocks.kinds {
            match &kind.layout {
                Layout::Columns { columns, fresh, .. } => {
                    for column in columns {
                        self.abi_extern(&ids::array_new(kind.element.name()), &[next], *fresh);
                        self.copy_frames(blocks, *column, *fresh, indices)?;
                        self.copy(*fresh, *column);
                    }
                }
                Layout::Blocks { table, block } => {
                    let fresh = blocks.fresh.expect("a block table allocates the cell");
                    self.abi_extern(KnownExtern::ObjectCtor.signature(), &[next], fresh);
                    self.copy_frames(blocks, *table, fresh, indices)?;
                    self.copy(fresh, *table);
                    tables.push((kind.element, kind.size, *table, *block));
                }
            }
        }
        if !tables.is_empty() {
            let at = self.int32_temporary().0;
            let one = self.frame_index(indices, 1)?;
            self.copy(blocks.cap, at);
            let top = self.label();
            let done = self.label();
            self.mark(&top);
            self.abi_extern(KnownExtern::IntLess.signature(), &[at, next], blocks.over);
            self.push(blocks.over);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
            for (element, size, table, block) in tables {
                let size = self.frame_index(indices, size)?;
                self.abi_extern(&ids::array_new(element.name()), &[size], block);
                self.push(table);
                self.push(at);
                self.push(block);
                self.buffer.code.push(Instruction::Extern(
                    KnownExtern::ObjectSet.signature().into(),
                    3,
                ));
            }
            self.abi_extern(KnownExtern::IntAdd.signature(), &[at, one], at);
            self.buffer.code.push(Instruction::Jump(top));
            self.mark(&done);
        }
        self.copy(next, blocks.cap);
        self.buffer
            .code
            .push(Instruction::JumpIndirect(blocks.grow_return));
        Ok(())
    }
}

/// The slots of one element type that an operation saves or restores.
type FrameGroup = (Element, Vec<SlotId>);

/// Every depth's frames, with one counter for all element types.
struct FrameBlocks {
    depth: SlotId,
    cap: SlotId,
    over: SlotId,
    /// The cell a grown table is built in, when some type uses blocks.
    fresh: Option<SlotId>,
    grow: LabelId,
    grow_return: SlotId,
    kinds: Vec<BlockKind>,
}

/// Where one element type's slots are kept.
struct BlockKind {
    element: Element,
    /// The largest number of slots of this type that any operation saves.
    size: usize,
    layout: Layout,
}

enum Layout {
    /// One array per slot position, indexed by depth.
    Columns {
        columns: Vec<SlotId>,
        fresh: SlotId,
        /// What a restored reference's element is set to.
        null: Option<SlotId>,
    },
    /// A table holding one block per depth, and the cell a block is read into.
    Blocks { table: SlotId, block: SlotId },
}
