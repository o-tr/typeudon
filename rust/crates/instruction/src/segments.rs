//! Function segments of the instruction list, each with its own cell and label id space, so that a
//! pass can run on every segment on its own core.
//!
//! A segment is the code from one root label (an entry, a frame, a routine) to the next. `transform`
//! copies each segment into a `View`: the cells it names renumbered from zero, and every jump out
//! of the segment aimed at a block at the end of the segment that leaves through a cell of its own.
//! `close` writes the views back in segment order, giving the cells and labels a pass created
//! fresh ids in that order, so the result does not depend on how the views were scheduled.
//!
//! Why a pass sees a program it can reason about: a jump out of the segment is a call or a tail
//! call, and the passes already take an indirect jump to end a block and to reach every return
//! point of the code they are given. A cell that another segment also names is listed as
//! exported, which no pass removes, renames or assumes unread. A cell only this segment names
//! cannot be touched by another segment, so what a pass proves about it from this code alone holds.
use super::summaries::{Kind, Summaries};
use super::*;
use crate::flow::outside_labels;
use rayon::prelude::*;

/// The cells of a segment: the program's cell for each local one, from zero.
#[derive(Default)]
struct Cells {
    global: Vec<SlotId>,
    local: HashMap<SlotId, SlotId>,
}

impl Cells {
    fn map(&mut self, slot: SlotId) -> SlotId {
        *self.local.entry(slot).or_insert_with(|| {
            self.global.push(slot);
            SlotId(self.global.len() - 1)
        })
    }

    /// The local cell of `slot` when the segment named it among its first `named` cells.
    fn named(&self, slot: SlotId, named: usize) -> Option<SlotId> {
        self.local
            .get(&slot)
            .copied()
            .filter(|local| local.0 < named)
    }
}

/// Stands for the cell that the reads of a summary are copied to, until the exit cells have ids.
const SCRATCH: SlotId = SlotId(usize::MAX);

/// One jump out of a segment before its cell is allocated.
struct Exit {
    target: LabelId,
    /// The return point of this segment that the call comes back to, as a local label.
    point: Option<LabelId>,
    block: LabelId,
    cell: SlotId,
}

/// One segment of the program as a pass sees it. Cell ids index `heap`: first the cells the
/// segment names, then the exit cells of its jumps, then the cells a pass adds.
pub struct View {
    pub code: Vec<Instruction>,
    pub heap: Vec<HeapSlot>,
    /// The return points in this segment and the cells that hold their addresses.
    pub relocations: Vec<LabelAddress>,
    /// The labels another segment can enter at: the root and the targets of jumps from elsewhere.
    pub entries: Vec<LabelId>,
    /// The next label id a pass may create; ids are local, from zero.
    pub labels: usize,
    /// Symbols of the cells no pass may remove: the host's and those another segment also names.
    pub exported: Vec<String>,
    /// The program's cell for each local cell that existed before the passes ran.
    global: Vec<SlotId>,
    /// Each jump out of the segment: its exit cell, the block that leaves through it and the label
    /// it was aimed at.
    exits: Vec<(SlotId, LabelId, LabelId)>,
    /// The program's label for each local label the segment defines.
    label_global: Vec<LabelId>,
    /// The first cell id a pass can have created.
    created_cell: usize,
    /// The label that stands for the return points of other segments in the relocations of the
    /// view, when it has summaries; no block holds it.
    dummy: Option<LabelId>,
    /// How many cells at the start of `global` the segment names itself; the rest are operands of
    /// the externs a summary stands in with, which belong to their own segment.
    named: usize,
}

impl View {
    /// One flag per local cell from the flags of the program's cells; a cell a pass created is
    /// false.
    pub fn local_flags(&self, flags: &[bool]) -> Vec<bool> {
        self.global
            .iter()
            .map(|global| flags.get(global.0).copied().unwrap_or(false))
            .collect()
    }

    /// The cells of `cells` that this segment names, as local ids.
    pub fn local_cells(&self, cells: &HashSet<SlotId>) -> HashSet<SlotId> {
        self.global
            .iter()
            .enumerate()
            .filter(|(_, global)| cells.contains(global))
            .map(|(local, _)| SlotId(local))
            .collect()
    }
}

/// The ranges of `code` that start at index 0 and at each label of `roots`.
pub fn ranges(code: &[Instruction], roots: &HashSet<LabelId>) -> Vec<std::ops::Range<usize>> {
    let mut starts = vec![0];
    for (index, instruction) in code.iter().enumerate() {
        if index > 0
            && let Instruction::Label(label) = instruction
            && roots.contains(label)
        {
            starts.push(index);
        }
    }
    starts.push(code.len());
    starts.windows(2).map(|w| w[0]..w[1]).collect()
}

/// Where the segments are, and which cells and labels more than one of them names.
pub(crate) struct Layout {
    pub(crate) parts: Vec<std::ops::Range<usize>>,
    segment_of: HashMap<LabelId, usize>,
    relocated: Vec<Vec<LabelAddress>>,
    /// The cells named by more than one segment.
    pub(crate) shared: Vec<bool>,
    /// The labels jumped to from another segment, by the segment they are in.
    entered: Vec<Vec<LabelId>>,
    /// A label whose block only jumps on, and where. Why follow it: the program places such blocks
    /// wherever there was room, so a branch of one function can aim at a block in another segment
    /// that jumps straight back, and the view would take the way back for an entry with nothing
    /// known.
    trampoline: HashMap<LabelId, LabelId>,
}

impl Layout {
    /// The segment that holds the instruction at `index`.
    pub(crate) fn segment_at(&self, index: usize) -> usize {
        self.parts
            .partition_point(|range| range.end <= index)
            .min(self.parts.len() - 1)
    }
}

pub(crate) fn layout(
    code: &[Instruction],
    cells: usize,
    relocations: &[LabelAddress],
    roots: &HashSet<LabelId>,
) -> Layout {
    let parts = ranges(code, roots);
    let mut segment_of = HashMap::<LabelId, usize>::default();
    for (segment, range) in parts.iter().enumerate() {
        for instruction in &code[range.clone()] {
            if let Instruction::Label(label) = instruction {
                segment_of.insert(*label, segment);
            }
        }
    }
    let mut relocated = vec![Vec::new(); parts.len()];
    for relocation in relocations {
        if let Some(segment) = segment_of.get(&relocation.label) {
            relocated[*segment].push(*relocation);
        }
    }
    // The cells named by more than one segment, and the labels jumped to from another one.
    // A block that only jumps on, entered by a jump (not by fall-through, a return address or an
    // entry) and aiming at a block that does not itself only jump on.
    let outside = outside_labels(relocations, &roots.iter().copied().collect::<Vec<_>>());
    let mut jumps_on = HashMap::<LabelId, LabelId>::default();
    for (index, pair) in code.windows(2).enumerate() {
        if let [Instruction::Label(from), Instruction::Jump(to)] = pair
            && !outside.contains(from)
            && index > 0
            && matches!(
                code[index - 1],
                Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return
            )
        {
            jumps_on.insert(*from, *to);
        }
    }
    let trampoline: HashMap<LabelId, LabelId> = jumps_on
        .iter()
        .filter(|(_, to)| !jumps_on.contains_key(*to))
        .map(|(from, to)| (*from, *to))
        .collect();
    // The one segment every jump to a trampoline comes from, or none when they come from several.
    let mut referrers = HashMap::<LabelId, Option<usize>>::default();
    for (segment, range) in parts.iter().enumerate() {
        for instruction in &code[range.clone()] {
            if let Instruction::Jump(label) | Instruction::JumpIfFalse(label) = instruction
                && trampoline.contains_key(label)
            {
                let seen = referrers.entry(*label).or_insert(Some(segment));
                if *seen != Some(segment) {
                    *seen = None;
                }
            }
        }
    }
    // Why a trampoline is skipped only then: the jump back of one that every referrer reaches from
    // the segment it jumps back into is a local jump in that segment's view, and must not make its
    // target an entry. A trampoline that anything else can reach keeps its jump, so no entry is lost.
    let skipped: HashSet<LabelId> = trampoline
        .iter()
        .filter(|(from, to)| {
            referrers.get(*from).copied().flatten().is_some()
                && referrers.get(*from).copied().flatten() == segment_of.get(*to).copied()
        })
        .map(|(from, _)| *from)
        .collect();
    let mut owner = vec![usize::MAX; cells];
    let mut shared = vec![false; cells];
    let mut entered = vec![Vec::<LabelId>::new(); parts.len()];
    let mut name = |segment: usize, slot: SlotId| {
        if owner[slot.0] == usize::MAX {
            owner[slot.0] = segment;
        } else if owner[slot.0] != segment {
            shared[slot.0] = true;
        }
    };
    for (segment, range) in parts.iter().enumerate() {
        for (index, instruction) in code[range.clone()].iter().enumerate() {
            let index = range.start + index;
            match instruction {
                Instruction::Push(slot) | Instruction::JumpIndirect(slot) => name(segment, *slot),
                Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                    if index > 0
                        && matches!(&code[index - 1], Instruction::Label(from)
                            if skipped.contains(from))
                    {
                        continue;
                    }
                    if let Some(target) = segment_of.get(label)
                        && *target != segment
                    {
                        entered[*target].push(*label);
                    }
                }
                _ => {}
            }
        }
        for relocation in &relocated[segment] {
            name(segment, relocation.slot);
        }
    }
    Layout {
        parts,
        segment_of,
        relocated,
        shared,
        entered,
        trampoline,
    }
}

/// The segments of `code` as views. `exported` are the symbols the host names. With `summaries`
/// the exit of a call holds what the callee does, and a return point the summaries allow resolves
/// in its view (`summaries.rs`). Independent view construction and its phase run together on the
/// caller's Rayon pool.
#[allow(clippy::too_many_arguments)]
pub fn transform(
    code: &[Instruction],
    heap: &[HeapSlot],
    relocations: &[LabelAddress],
    roots: &HashSet<LabelId>,
    exported: &HashSet<&str>,
    summaries: Option<&Summaries>,
    parallel: bool,
    phase: impl Fn(&mut View) + Sync,
) -> Vec<View> {
    let Layout {
        parts,
        segment_of,
        relocated,
        shared,
        entered,
        trampoline,
    } = layout(code, heap.len(), relocations, roots);
    let through = |label: LabelId| trampoline.get(&label).copied().unwrap_or(label);
    let first_label = |range: &std::ops::Range<usize>| match code.get(range.start) {
        Some(Instruction::Label(label)) => Some(*label),
        _ => None,
    };
    let transform_view = |(segment, range): (usize, &std::ops::Range<usize>)| {
        let mut cells = Cells::default();
        let mut label_global = Vec::<LabelId>::new();
        let mut label_local = HashMap::<LabelId, LabelId>::default();
        for instruction in &code[range.clone()] {
            if let Instruction::Label(label) = instruction {
                label_local.insert(*label, LabelId(label_global.len()));
                label_global.push(*label);
            }
        }
        let mut body: Vec<Instruction> = code[range.clone()]
            .iter()
            .map(|instruction| match instruction {
                Instruction::Push(slot) => Instruction::Push(cells.map(*slot)),
                Instruction::JumpIndirect(slot) => Instruction::JumpIndirect(cells.map(*slot)),
                Instruction::Label(label) => Instruction::Label(label_local[label]),
                other => other.clone(),
            })
            .collect();
        let mut relocations: Vec<LabelAddress> = relocated[segment]
            .iter()
            .map(|r| LabelAddress {
                slot: cells.map(r.slot),
                label: label_local[&r.label],
            })
            .collect();
        // Control that runs off the end of the segment enters the next one.
        if !matches!(
            body.last(),
            Some(Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return)
        ) && let Some(next) = parts.get(segment + 1).and_then(first_label)
        {
            body.push(Instruction::Jump(next));
        }
        // One exit for each target, and for each target and return point when the call can be
        // resolved: the exit of a call that comes back to a point of this segment says so, by
        // holding the address of that point.
        let named = cells.global.len();
        let mut plans = Vec::<Exit>::new();
        let mut next_label = label_global.len();
        for (index, instruction) in body.iter_mut().enumerate() {
            let is_jump = matches!(instruction, Instruction::Jump(_));
            let (Instruction::Jump(label) | Instruction::JumpIfFalse(label)) = instruction else {
                continue;
            };
            if segment_of.get(label) != Some(&segment) && !trampoline.is_empty() {
                let beyond = through(*label);
                if segment_of.get(&beyond) == Some(&segment) {
                    *label = beyond;
                }
            }
            if segment_of.get(label) == Some(&segment) {
                *label = label_local[label];
                continue;
            }
            let point = summaries
                .filter(|_| is_jump && index < range.len())
                .and_then(|summaries| summaries.call_at(range.start + index))
                .and_then(|point| label_local.get(&point).copied());
            let position = match plans
                .iter()
                .position(|plan| plan.target == *label && plan.point == point)
            {
                Some(position) => position,
                None => {
                    plans.push(Exit {
                        target: *label,
                        point,
                        block: LabelId(next_label),
                        cell: SlotId(0),
                    });
                    next_label += 1;
                    plans.len() - 1
                }
            };
            *label = plans[position].block;
        }
        // What each exit stands for, in the cells of this view. A cell the segment does not name
        // is added after the ones it does, so a body can name the operands of an extern.
        let mut bodies = Vec::<Vec<Instruction>>::new();
        let mut scratch = false;
        for plan in &plans {
            let mut window = Vec::<Instruction>::new();
            let effects = summaries.and_then(|summaries| {
                summaries
                    .body(plan.target)
                    .map(|effects| (summaries, effects))
            });
            if let Some((summaries, effects)) = effects {
                for item in &effects.items {
                    match item.kind() {
                        Kind::Write(slot) => {
                            if let Some(slot) = cells.named(slot, named) {
                                window.extend([
                                    Instruction::Push(slot),
                                    Instruction::Push(slot),
                                    Instruction::Copy,
                                ]);
                            }
                        }
                        Kind::Read(slot) => {
                            if let Some(slot) = cells.named(slot, named) {
                                window.extend([
                                    Instruction::Push(slot),
                                    Instruction::Push(SCRATCH),
                                    Instruction::Copy,
                                ]);
                                scratch = true;
                            }
                        }
                        Kind::Extern(id) => {
                            let call = &summaries.externs[id];
                            // A summary says what the callee may write. The read keeps the
                            // extern from looking like a certain overwrite of its cells.
                            for slot in &call.operands {
                                let slot = cells.map(*slot);
                                window.extend([
                                    Instruction::Push(slot),
                                    Instruction::Push(slot),
                                    Instruction::Copy,
                                ]);
                            }
                            for slot in &call.operands {
                                window.push(Instruction::Push(cells.map(*slot)));
                            }
                            window.push(Instruction::Extern(call.signature.clone(), call.count));
                        }
                    }
                }
            }
            bodies.push(window);
        }
        let mut heap_cells: Vec<HeapSlot> = cells
            .global
            .iter()
            .map(|slot| heap[slot.0].clone())
            .collect();
        let mut exported_symbols: Vec<String> = cells
            .global
            .iter()
            .enumerate()
            .zip(&heap_cells)
            .filter(|((index, slot), cell)| {
                shared[slot.0] || *index >= named || exported.contains(cell.symbol.as_str())
            })
            .map(|(_, cell)| cell.symbol.clone())
            .collect();
        for (index, plan) in plans.iter_mut().enumerate() {
            let symbol = format!("__segment_exit_{index}");
            plan.cell = SlotId(heap_cells.len());
            exported_symbols.push(symbol.clone());
            heap_cells.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol,
                ty: SlotType::UINT32,
                initializer: None,
            });
        }
        // Why one cell for every read: the copy only has to name the cell it reads. It lies
        // after the exit cells, so the exits stay at the index their jumps count from.
        let sink = SlotId(heap_cells.len());
        if scratch {
            let symbol = format!("__segment_scratch_{segment}");
            exported_symbols.push(symbol.clone());
            heap_cells.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol,
                ty: SlotType::OBJECT,
                initializer: None,
            });
        }
        let dummy = LabelId(next_label);
        let mut entries: Vec<LabelId> = entered[segment]
            .iter()
            .copied()
            .chain(first_label(range))
            .map(|label| label_local[&label])
            .collect();
        entries.dedup();
        let mut exits = Vec::<(SlotId, LabelId, LabelId)>::new();
        for (plan, window) in plans.iter().zip(bodies) {
            exits.push((plan.cell, plan.block, plan.target));
            body.push(Instruction::Label(plan.block));
            body.extend(window.into_iter().map(|instruction| match instruction {
                Instruction::Push(SCRATCH) => Instruction::Push(sink),
                other => other,
            }));
            body.push(Instruction::JumpIndirect(plan.cell));
            if summaries.is_some() {
                // Why an address in every exit: a jump through a cell that holds nothing the
                // passes can see ends control anywhere, and `link_calls` then resolves no call of
                // the segment. The return point is the only one the exit can come back to.
                relocations.push(LabelAddress {
                    slot: plan.cell,
                    label: plan.point.unwrap_or(dummy),
                });
                entries.push(plan.block);
            }
        }
        if summaries.is_some() {
            // Why an address in every cell a jump goes through that nothing in the segment copies
            // into: the function returns through a cell its callers in other segments fill, and a
            // jump through a cell that holds nothing the passes can see poisons `link_calls` for
            // the whole view.
            let mut copied = HashSet::<SlotId>::default();
            let mut jumped = Vec::<SlotId>::new();
            let mut pushed = Vec::<SlotId>::new();
            for instruction in &body {
                match instruction {
                    Instruction::Push(slot) => pushed.push(*slot),
                    Instruction::Copy => {
                        if let [_, to] = pushed[..] {
                            copied.insert(to);
                        }
                        pushed.clear();
                    }
                    Instruction::JumpIndirect(slot) => {
                        jumped.push(*slot);
                        pushed.clear();
                    }
                    _ => pushed.clear(),
                }
            }
            let held: HashSet<SlotId> = relocations.iter().map(|r| r.slot).collect();
            jumped.sort_unstable_by_key(|slot| slot.0);
            jumped.dedup();
            for slot in jumped {
                if !copied.contains(&slot) && !held.contains(&slot) {
                    relocations.push(LabelAddress { slot, label: dummy });
                }
            }
        }
        if let Some(summaries) = summaries {
            // A return point that a call of another segment can also come back to, or that the
            // whole program does not resolve, starts with nothing known.
            for r in &relocated[segment] {
                if !summaries.resolvable.contains(&r.label) {
                    entries.push(label_local[&r.label]);
                }
            }
            next_label += 1;
        }
        let mut view = View {
            created_cell: heap_cells.len(),
            code: body,
            heap: heap_cells,
            relocations,
            entries,
            labels: next_label,
            label_global,
            exported: exported_symbols,
            global: cells.global,
            exits,
            dummy: summaries.map(|_| dummy),
            named,
        };
        phase(&mut view);
        view
    };
    // No global pool is needed for a sequential caller or a small number of views.
    // Indexed collection retains segment order regardless of completion order.
    if parallel && parts.len() >= 8 && rayon::current_thread_index().is_some() {
        parts.par_iter().enumerate().map(transform_view).collect()
    } else {
        parts.iter().enumerate().map(transform_view).collect()
    }
}

/// Writes the views back: `code` becomes their code in order, `heap` takes their changed cells and
/// the cells they added, `relocations` their return points, and `labels` counts the labels they
/// added.
pub fn close(
    views: Vec<View>,
    code: &mut Vec<Instruction>,
    heap: &mut Vec<HeapSlot>,
    relocations: &mut Vec<LabelAddress>,
    labels: &mut usize,
) {
    let covered: HashSet<LabelId> = code
        .iter()
        .filter_map(|instruction| match instruction {
            Instruction::Label(label) => Some(*label),
            _ => None,
        })
        .collect();
    relocations.retain(|relocation| !covered.contains(&relocation.label));
    code.clear();
    for (index, mut view) in views.into_iter().enumerate() {
        let mut cells = Vec::<SlotId>::new();
        for (local, cell) in view.heap.drain(..).enumerate() {
            if local < view.named {
                heap[view.global[local].0] = cell;
            } else if local < view.global.len() {
                // A cell of another segment that a summary names: not this view's to change.
            } else if local >= view.created_cell {
                // Why the segment in the name: a pass names a cell by the length of the heap it
                // sees, so two segments would give two cells one name.
                let symbol = format!("{}_s{index}", cell.symbol);
                cells.push(SlotId(heap.len()));
                heap.push(HeapSlot { symbol, ..cell });
            }
        }
        let cell = |slot: SlotId| match slot.0 {
            local if local < view.global.len() => view.global[local],
            local => {
                cells[local.checked_sub(view.created_cell).expect(
                    "a cell between the program's and the passes' is only in an exit block",
                )]
            }
        };
        let mut fresh = HashMap::<LabelId, LabelId>::default();
        let mut label = |id: LabelId| {
            if id.0 < view.label_global.len() {
                return view.label_global[id.0];
            }
            *fresh.entry(id).or_insert_with(|| {
                *labels += 1;
                LabelId(*labels - 1)
            })
        };
        // Exit ids are contiguous, before any ids the passes create.
        let target_of = |block: LabelId| {
            block
                .0
                .checked_sub(view.label_global.len())
                .and_then(|index| view.exits.get(index))
                .map(|(_, _, target)| *target)
        };
        let exit_target = |slot: SlotId| {
            slot.0
                .checked_sub(view.global.len())
                .and_then(|index| view.exits.get(index))
                .map(|(_, _, target)| *target)
        };
        let mut body = std::mem::take(&mut view.code).into_iter().peekable();
        while let Some(instruction) = body.next() {
            match instruction {
                Instruction::Label(id) if target_of(id).is_some() => {
                    // The block that leaves the segment goes with the jumps that were aimed at it,
                    // and with what stood in for the callee.
                    let mut found = false;
                    while let Some(next) = body.peek() {
                        match next {
                            Instruction::Label(_) => break,
                            Instruction::JumpIndirect(slot) if exit_target(*slot).is_some() => {
                                body.next();
                                found = true;
                                break;
                            }
                            _ => {
                                body.next();
                            }
                        }
                    }
                    debug_assert!(found, "an exit block lost its jump");
                }
                Instruction::Label(id) => code.push(Instruction::Label(label(id))),
                Instruction::Jump(id) => code.push(Instruction::Jump(
                    target_of(id).unwrap_or_else(|| label(id)),
                )),
                Instruction::JumpIfFalse(id) => code.push(Instruction::JumpIfFalse(
                    target_of(id).unwrap_or_else(|| label(id)),
                )),
                Instruction::JumpIndirect(slot) => code.push(match exit_target(slot) {
                    Some(target) => Instruction::Jump(target),
                    None => Instruction::JumpIndirect(cell(slot)),
                }),
                Instruction::Push(slot) => code.push(Instruction::Push(cell(slot))),
                other => code.push(other),
            }
        }
        for relocation in &view.relocations {
            // The address an exit holds only tells the passes where its call returns.
            if exit_target(relocation.slot).is_some() || Some(relocation.label) == view.dummy {
                continue;
            }
            relocations.push(LabelAddress {
                slot: cell(relocation.slot),
                label: label(relocation.label),
            });
        }
    }
}
