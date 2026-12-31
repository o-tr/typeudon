//! Runs the instruction passes over a program before it is cut into slices.
//!
//! After the cut every loop holds a guard whose slow path leaves through the scheduler, which is
//! control the passes cannot follow, so they are run on the code as it is before. That is sound
//! where a yield is invisible to the code a guard interrupts, and it is, for the cells the guard's
//! snapshot keeps and for the objects the admission of a budget proves no other turn reaches. The
//! other cells are the scheduler's own and those of other functions: what a pass learns of one
//! must not outlive a point where a guard may come. So every mention of such a cell, outside the
//! regions that take no guard, is followed by a label the passes treat as entered from outside,
//! where they know nothing; and the result is checked before it is used.
//!
//! Why not a list of the scheduler's cells that the passes are told to leave alone: the list
//! would be kept by hand, and a cell missing from it would fail silently. "Not kept by the
//! snapshot" is read off the plan the cut itself uses.
use super::*;
use instruction::slicing::{AsyncBudget, AsyncRegion};

/// What the passes are given about a program that is still to be cut.
pub(crate) struct Uncut {
    /// Labels the cut reads positions from, and the labels behind the cells a snapshot does not
    /// keep. Each has an address cell of its own, so every pass keeps it and starts afresh at it.
    pub(crate) pinned: HashSet<LabelId>,
    /// The first and last label of each sliced function.
    pub(crate) regions: Vec<(LabelId, LabelId)>,
    /// The symbols of the cells the cut's own code reads and writes, which no pass may take as
    /// unread or as written only where it sees a write.
    pub(crate) symbols: Vec<String>,
    /// The symbols of the cells no pass may give one cell with another. Those a yield does not
    /// keep: the value of a slot the snapshots hold would then lie where they do not look, and
    /// the barriers stand behind the mentions there were, not behind new ones. Those more than
    /// one body names: a parameter given the caller's cell would have the callee read a cell
    /// the call is not known to read. And those a sliced function returns with or through: its
    /// plan names them, as live at its end and as the cell its return is known by.
    pub(crate) unshared: Vec<String>,
}

impl Uncut {
    /// For each instruction, the sliced function it lies in, counted from one; zero outside.
    pub(crate) fn zones(&self, code: &[Instruction]) -> Vec<u32> {
        let at = positions(code);
        let mut zones = vec![0; code.len()];
        for (number, (start, end)) in self.regions.iter().enumerate() {
            if let (Some(&start), Some(&end)) = (at.get(start), at.get(end)) {
                // The return that follows the last label belongs to the function.
                let end = (end + 2).min(code.len());
                if start < end {
                    zones[start..end].fill(number as u32 + 1);
                }
            }
        }
        zones
    }
}

fn positions(code: &[Instruction]) -> HashMap<LabelId, usize> {
    code.iter()
        .enumerate()
        .filter_map(|(at, op)| match op {
            Instruction::Label(label) => Some((*label, at)),
            _ => None,
        })
        .collect()
}

/// Where a sliced function and the stretches of it that take no guard lie in the code.
struct Extent {
    range: std::ops::Range<usize>,
    atomic: Vec<std::ops::Range<usize>>,
}

impl Extent {
    fn guarded(&self, at: usize) -> bool {
        !self.atomic.iter().any(|range| range.contains(&at))
    }
}

fn extents(code: &[Instruction], regions: &[AsyncRegion]) -> Option<Vec<Extent>> {
    let at = positions(code);
    regions
        .iter()
        .map(|region| {
            let (start, end) = (*at.get(&region.start)?, *at.get(&region.end)? + 2);
            let atomic = region
                .atomic
                .iter()
                .map(|(from, to)| {
                    let range = *at.get(from)?..*at.get(to)?;
                    (start <= range.start && range.start <= range.end && range.end < end)
                        .then_some(range)
                })
                .collect::<Option<Vec<_>>>()?;
            (start + 2 <= end && end <= code.len()).then_some(Extent {
                range: start..end,
                atomic,
            })
        })
        .collect()
}

/// The labels the jumps of `range` go to outside it: the unconditional ones, then the others.
fn leaving(
    code: &[Instruction],
    range: &std::ops::Range<usize>,
    at: &HashMap<LabelId, usize>,
) -> [HashSet<LabelId>; 2] {
    let mut sets = [HashSet::default(), HashSet::default()];
    for op in &code[range.clone()] {
        let (label, set) = match op {
            Instruction::Jump(label) => (label, 0),
            Instruction::JumpIfFalse(label) => (label, 1),
            _ => continue,
        };
        if at.get(label).is_none_or(|at| !range.contains(at)) {
            sets[set].insert(*label);
        }
    }
    sets
}

/// The cells a yield does not keep: those some code writes or the host names, less the slots
/// the snapshots hold.
///
/// Why the frame slots of every function and not the plan of the region asked about: the passes
/// share cells between functions, so a region can come to hold its value in a slot of another
/// function's frame. It is a temporary like the region's own, and `extend_plans` lists it in the
/// region's plan.
struct Kept<'a> {
    written: HashSet<SlotId>,
    exported: &'a HashSet<&'a str>,
    /// Cells the passes made. They hold what the code of the region computed, so the snapshot
    /// takes them like the frame's own.
    made_from: usize,
}

impl Kept<'_> {
    fn lost(&self, slot: SlotId, slots: &HashSet<SlotId>, heap: &[HeapSlot]) -> bool {
        !slots.contains(&slot)
            && slot.0 < self.made_from
            && (self.written.contains(&slot)
                || self.exported.contains(heap[slot.0].symbol.as_str()))
    }
}

/// The operand groups of `range` that push a cell for which `lost` holds: the index of the
/// instruction that consumes the operands.
fn mentions(
    code: &[Instruction],
    range: std::ops::Range<usize>,
    lost: impl Fn(SlotId) -> bool,
) -> Vec<usize> {
    let mut found = Vec::new();
    let mut pending = false;
    for at in range {
        match &code[at] {
            Instruction::Push(slot) => pending |= lost(*slot),
            _ => {
                if pending {
                    found.push(at);
                }
                pending = false;
            }
        }
    }
    found
}

fn candidates(region: &AsyncRegion) -> impl Iterator<Item = SlotId> + '_ {
    let plan = &region.snapshot;
    plan.slots.iter().chain(&plan.always).copied()
}

/// Whether a pinned label is among the labels that follow `at` directly.
fn pinned_after(code: &[Instruction], at: usize, pinned: &HashSet<LabelId>) -> bool {
    code[at + 1..]
        .iter()
        .take_while(|op| matches!(op, Instruction::Label(_)))
        .any(|op| matches!(op, Instruction::Label(label) if pinned.contains(label)))
}

/// What `run` puts back when the optimized code cannot be cut.
struct Saved {
    code: Vec<Instruction>,
    heap: Vec<HeapSlot>,
    relocations: Vec<instruction::LabelAddress>,
    labels: usize,
}

/// Optimizes the code of `e` for the cut that follows and extends the regions' snapshot plans by
/// the cells the passes made. Leaves everything as it was when the result fails a check.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run(
    e: &mut Listing,
    program: &Program,
    heap: &mut Vec<HeapSlot>,
    regions: &mut [AsyncRegion],
    slots: &AsyncBudget,
    entry_labels: &[(LabelId, &str)],
    shared_returns: &HashSet<SlotId>,
    roots: &HashSet<LabelId>,
) {
    // Why not skipped above `segment_passes::MINIMUM`: the segment phases would hold the passes that
    // place blocks, which must wait for the cut, so a large program runs the unsegmented ones here
    // (`optimize_instructions` never segments before the cut). Skipping it cost 16% of the
    // instructions of a generated program of 300 sliced callees (1.31M against 1.10M).
    let Some(before) = extents(&e.buffer.code, regions) else {
        return;
    };
    // Without the cells the code writes nothing says which of them a yield loses.
    let Some(written) = frame_liveness::written_slots(&e.buffer.code, &e.buffer.extern_inputs)
    else {
        return;
    };
    // The barriers stop what a pass knows at a label entered from outside. A pass that followed
    // a call to its return point would carry it past the callee's guards, and it follows none
    // while the scheduler's jump through a cell leaves every return point open.
    let entries: Vec<LabelId> = entry_labels.iter().map(|(label, _)| *label).collect();
    if instruction::resolves_calls(&e.buffer.code, &e.buffer.relocations, &entries) {
        return;
    }
    let saved = Saved {
        code: e.buffer.code.clone(),
        heap: heap.clone(),
        relocations: e.buffer.relocations.clone(),
        labels: e.buffer.labels,
    };
    let exported = serialized_names(program);
    let made_from = heap.len();
    let held: HashSet<SlotId> = regions
        .iter()
        .flat_map(candidates)
        .chain(e.call.frame_slots.values().flatten().copied())
        .collect();
    let at = positions(&e.buffer.code);
    let allowed: Vec<[HashSet<LabelId>; 2]> = before
        .iter()
        .map(|extent| leaving(&e.buffer.code, &extent.range, &at))
        .collect();
    let mut pinned: HashSet<LabelId> = regions
        .iter()
        .flat_map(|region| {
            [region.start, region.end]
                .into_iter()
                .chain(region.atomic.iter().flat_map(|(from, to)| [*from, *to]))
        })
        .collect();
    // No pass carries what it knows of the caller's cells into a callee, which the jump of a call
    // would let it: with every body entered from
    // outside, a callee keeps reading its parameters and the caller keeps writing them.
    pinned.extend(roots.iter().copied().filter(|root| at.contains_key(root)));
    // The end every save shares is reached from the suspensions now and from every guard after
    // the cut, so what holds at a suspension is not what holds there.
    pinned.extend(regions.iter().map(|region| region.snapshot.tail));
    // A jump out of a stretch without guards arrives where a guard may stand.
    for extent in &before {
        for range in &extent.atomic {
            for op in &e.buffer.code[range.clone()] {
                if let Instruction::Jump(label) | Instruction::JumpIfFalse(label) = op
                    && at.get(label).is_some_and(|at| {
                        extent.range.contains(at) && !(range.start..=range.end).contains(at)
                    })
                {
                    pinned.insert(*label);
                }
            }
        }
    }
    let kept = Kept {
        written,
        exported: &exported,
        made_from,
    };
    let unshared = (0..made_from)
        .map(SlotId)
        .filter(|slot| kept.lost(*slot, &held, heap))
        .chain(shared_cells(&e.buffer.code, roots))
        .chain(regions.iter().flat_map(|region| {
            let plan = &region.snapshot;
            plan.exit.iter().copied().chain([plan.return_address])
        }))
        .map(|slot| heap[slot.0].symbol.clone())
        .collect();
    let mut barriers = Vec::new();
    for extent in &before {
        let lost = |slot| kept.lost(slot, &held, heap);
        for at in mentions(&e.buffer.code, extent.range.clone(), lost) {
            if !extent.guarded(at) {
                continue;
            }
            match &e.buffer.code[at] {
                Instruction::JumpIfFalse(label) => {
                    pinned.insert(*label);
                    barriers.push(at);
                }
                Instruction::Copy | Instruction::Extern(..) => barriers.push(at),
                _ => {}
            }
        }
    }
    barriers.sort_unstable();
    for at in barriers.into_iter().rev() {
        let label = LabelId(e.buffer.labels);
        e.buffer.labels += 1;
        pinned.insert(label);
        e.buffer.code.insert(at + 1, Instruction::Label(label));
    }
    let mut pins = HashSet::default();
    for label in &pinned {
        let slot = SlotId(heap.len());
        heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__pin_{}", slot.0),
            ty: "SystemUInt32".into(),
            initializer: Some("0".into()),
        });
        pins.insert(slot);
        e.buffer.relocations.push(instruction::LabelAddress {
            slot,
            label: *label,
        });
    }
    let uncut = Uncut {
        pinned,
        regions: regions
            .iter()
            .map(|region| (region.start, region.end))
            .collect(),
        symbols: instruction::slicing::cut_cells(regions, slots)
            .into_iter()
            .map(|slot| heap[slot.0].symbol.clone())
            .collect(),
        unshared,
    };
    optimize_instructions(
        e,
        program,
        Stage::BeforeSlicing(&uncut),
        heap,
        entry_labels,
        shared_returns,
        roots,
    );
    let accepted = accept(
        e, heap, regions, &uncut, &held, &allowed, &exported, made_from,
    );
    e.buffer.relocations.retain(|r| !pins.contains(&r.slot));
    match accepted {
        Some(mut written) => {
            written.retain(|slot| slot.0 >= made_from || held.contains(slot));
            extend_plans(e, regions, written)
        }
        None => {
            e.buffer.code = saved.code;
            *heap = saved.heap;
            e.buffer.relocations = saved.relocations;
            e.buffer.labels = saved.labels;
        }
    }
}

/// Checks the optimized code against what the cut and the snapshots assume, and gives the cells
/// it writes.
#[allow(clippy::too_many_arguments)]
fn accept(
    e: &Listing,
    heap: &[HeapSlot],
    regions: &[AsyncRegion],
    uncut: &Uncut,
    slots: &HashSet<SlotId>,
    allowed: &[[HashSet<LabelId>; 2]],
    exported: &HashSet<&str>,
    made_from: usize,
) -> Option<HashSet<SlotId>> {
    let code = &e.buffer.code;
    let after = extents(code, regions)?;
    let at = positions(code);
    let kept = Kept {
        written: frame_liveness::written_slots(code, &e.buffer.extern_inputs)?,
        exported,
        made_from,
    };
    for (extent, allowed) in after.iter().zip(allowed) {
        // A jump that leaves the function is a call or a suspension to the cut, so the passes
        // may not have made one: a block they put elsewhere would run without guards.
        let leaving = leaving(code, &extent.range, &at);
        if !leaving[0].is_subset(&allowed[0]) || !leaving[1].is_subset(&allowed[1]) {
            return None;
        }
        let lost = |slot| kept.lost(slot, slots, heap);
        for at in mentions(code, extent.range.clone(), lost) {
            if !extent.guarded(at) {
                continue;
            }
            let closed = match &code[at] {
                Instruction::JumpIfFalse(label) => {
                    uncut.pinned.contains(label) && pinned_after(code, at, &uncut.pinned)
                }
                Instruction::Copy | Instruction::Extern(..) => {
                    pinned_after(code, at, &uncut.pinned)
                }
                _ => true,
            };
            if !closed {
                return None;
            }
        }
    }
    Some(kept.written)
}

/// The cells more than one body names, a body being the code from one root label to the next.
fn shared_cells(code: &[Instruction], roots: &HashSet<LabelId>) -> HashSet<SlotId> {
    let mut body = 0usize;
    let mut first = HashMap::<SlotId, usize>::default();
    let mut shared = HashSet::default();
    for op in code {
        match op {
            Instruction::Label(label) if roots.contains(label) => body += 1,
            Instruction::Push(slot) | Instruction::JumpIndirect(slot)
                if *first.entry(*slot).or_insert(body) != body =>
            {
                shared.insert(*slot);
            }
            _ => {}
        }
    }
    shared
}

/// Says in the plans of `regions` what each body of a frame or of `called` reads before writing
/// it and which cell it returns through. A call of a body the analysis cannot follow, or of one of
/// several bodies that call each other, may read every slot.
pub(crate) fn describe_calls(
    e: &Listing,
    called: &[frame_liveness::Routine],
    regions: &mut [AsyncRegion],
    roots: &HashSet<LabelId>,
    budget: &typeudon_hir::budget::CompilationBudget,
) {
    if regions.is_empty() {
        return;
    }
    // Why an allowance of its own: what this takes would otherwise be missing from the guard
    // analyses that follow, which then keep the whole plan.
    let budget = &budget.attempt();
    let mut returns: HashMap<LabelId, SlotId> = e
        .call
        .frames
        .values()
        .map(|frame| (frame.label, frame.return_address))
        .collect();
    returns.extend(
        called
            .iter()
            .map(|routine| (routine.label, routine.return_address)),
    );
    let code = &e.buffer.code;
    let at = positions(code);
    let mut ends: Vec<usize> = roots
        .iter()
        .chain(returns.keys())
        .filter_map(|label| at.get(label).copied())
        .collect();
    ends.sort_unstable();
    ends.dedup();
    let body = |label: LabelId| -> &[Instruction] {
        let Some(&start) = at.get(&label) else {
            return &[];
        };
        let next = ends.partition_point(|end| *end <= start);
        &code[start..ends.get(next).copied().unwrap_or(code.len())]
    };
    let targets = |label: LabelId| -> Vec<LabelId> {
        body(label)
            .iter()
            .filter_map(|op| match op {
                Instruction::Jump(target) | Instruction::JumpIfFalse(target) => Some(*target),
                Instruction::Push(_)
                | Instruction::Copy
                | Instruction::Extern(..)
                | Instruction::JumpIndirect(_)
                | Instruction::Label(_)
                | Instruction::Return
                | Instruction::SaveFrame(_)
                | Instruction::RestoreFrame(_) => None,
            })
            .filter(|target| *target != label && returns.contains_key(target))
            .collect()
    };
    let mut relocations = instruction::slicing::RelocationIndex::default();
    relocations.sync(&e.buffer.relocations);
    let mut roots: Vec<LabelId> = returns.keys().copied().collect();
    roots.sort_unstable_by_key(|label| label.0);
    // Without the cells the code writes no cell is known to keep its address.
    let addresses = frame_liveness::written_slots(code, &e.buffer.extern_inputs)
        .map(|written| {
            e.buffer
                .relocations
                .iter()
                .filter(|relocation| !written.contains(&relocation.slot))
                .map(|relocation| (relocation.slot, relocation.label))
                .collect()
        })
        .unwrap_or_default();
    let mut calls = std::sync::Arc::new(instruction::slicing::Calls {
        effects: HashMap::default(),
        addresses,
    });
    let suspending: HashMap<LabelId, &AsyncRegion> = regions
        .iter()
        .map(|region| (region.start, region))
        .collect();
    let mut seen = HashSet::default();
    // Callees first; a body is taken up again once what it calls has been.
    let mut pending: Vec<(LabelId, bool)> = roots.into_iter().map(|label| (label, false)).collect();
    while let Some((label, ready)) = pending.pop() {
        if !ready {
            if seen.insert(label) {
                pending.push((label, true));
                pending.extend(targets(label).into_iter().map(|target| (target, false)));
            }
            continue;
        }
        let body = body(label);
        // A body that does not end in a transfer runs on into code this slice leaves out.
        if !matches!(
            body.last(),
            Some(Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return)
        ) {
            continue;
        }
        let return_address = returns[&label];
        let mut universe: Vec<SlotId> = body
            .iter()
            .filter_map(|op| match op {
                Instruction::Push(slot) => Some(*slot),
                _ => None,
            })
            .collect();
        for target in targets(label) {
            if let Some(callee) = calls.effects.get(&target) {
                universe.extend_from_slice(&callee.uses);
            }
        }
        universe.push(return_address);
        // What every snapshot keeps, a save reads whether or not the body names it.
        let region = suspending.get(&label);
        let always = region.map_or(&[][..], |region| &region.snapshot.always);
        universe.extend_from_slice(always);
        universe.sort_unstable_by_key(|slot| slot.0);
        universe.dedup();
        if let Some(mut uses) = instruction::slicing::entry_reads(
            body,
            label,
            return_address,
            region.map(|region| region.save),
            &universe,
            &calls,
            &relocations,
            &e.buffer.extern_inputs,
            budget,
        ) {
            for slot in always.iter().chain(region.map(|_| &return_address)) {
                if !uses.contains(slot) {
                    uses.push(*slot);
                }
            }
            std::sync::Arc::get_mut(&mut calls)
                .expect("entry_reads keeps no plan")
                .effects
                .insert(
                    label,
                    instruction::slicing::CallEffect {
                        uses,
                        return_address,
                    },
                );
        }
    }
    for region in regions.iter_mut() {
        region.snapshot.calls = calls.clone();
    }
}

/// Lists in each region's snapshot plan the `kept` cells its code mentions and the plan lacks:
/// cells the passes made, and slots they brought over from another function, where the code
/// writes them (a cell nothing writes holds its initial value whoever runs).
fn extend_plans(e: &Listing, regions: &mut [AsyncRegion], kept: HashSet<SlotId>) {
    let code = &e.buffer.code;
    let at = positions(code);
    for region in regions.iter_mut() {
        let listed: HashSet<SlotId> = candidates(region).collect();
        let mut cells: Vec<SlotId> = code[at[&region.start]..at[&region.end]]
            .iter()
            .filter_map(|op| match op {
                Instruction::Push(slot) if kept.contains(slot) && !listed.contains(slot) => {
                    Some(*slot)
                }
                _ => None,
            })
            .collect();
        cells.sort_unstable_by_key(|slot| slot.0);
        cells.dedup();
        region.snapshot.slots.extend(cells);
    }
}
