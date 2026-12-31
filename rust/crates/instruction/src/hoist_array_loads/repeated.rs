//! Drops a hoisted load that an earlier one still answers.
//!
//! Code inlined several times has a guarded load before each of its loops, often of the same cell
//! of the same array, and each pays for its own loads and tests. Loops are placed one at a time
//! and in rounds, so only the finished code shows which loads repeat.
//!
//! A load is dropped when an earlier one is available where it stands: on every path to it the
//! earlier guard was passed through, and since then nothing wrote the array, index or result cell,
//! and no extern that can store into an object array or call back into the program ran. Its readers
//! read the earlier result, so the same must hold at each of them. A guard left with no load goes.
//!
//! Why the earlier guard may have failed: then its load did not run, and neither does the later
//! one, whose test asks for at least as long an array; the loop reads the result only after a test
//! of its own that the failed one already answers.
use super::super::common_subexpressions::{Bits, available, clear, get, set};
use super::super::facts::{Parts, Unit};
use super::super::flow::Group;
use super::super::*;
use super::guard_shape::{self, Guard, Index, LENGTH_TEST, LOAD_WIDTH};
use crate::facts::cells::int_literal;
use crate::object_sites::{ArrayWrite, array_write, store_may_change};

struct Load {
    guard: usize,
    /// The position of the first of its four instructions.
    at: usize,
    array: SlotId,
    index: SlotId,
    result: SlotId,
    /// The index the length had to exceed for the load to run; none where presence is enough.
    tested: Option<SlotId>,
}

/// Where a guard is now: a later round may have taken loads out of it.
struct Placed {
    /// The reference test and the branch on it, up to the closing label.
    code: std::ops::Range<usize>,
    loads: std::ops::Range<usize>,
}

/// Reads a complete still-private guard. A changed or externally entered
/// candidate publishes no loads.
fn placed(
    code: &[Instruction],
    guard: &Guard,
    number: usize,
    index: &Index,
    outside: &HashSet<LabelId>,
    loads: &mut Vec<Load>,
) -> Option<Placed> {
    let region = index.region(code, *guard)?;
    if region.head.array != guard.array {
        return None;
    }
    let first = loads.len();
    let placement = (|| {
        let mut tested = None;
        let mut at = region.present + 1;
        let mut tests = 0;
        while at < region.skip {
            let tail = &code[at..region.skip];
            if let Some(index) = guard_shape::length_index(tail, region.head) {
                tested = Some(index);
                tests += 1;
                at += LENGTH_TEST;
            } else if let Some((index, result)) =
                guard_shape::load_operands(tail, region.head.array)
            {
                loads.push(Load {
                    guard: number,
                    at,
                    array: guard.array,
                    index,
                    result,
                    tested,
                });
                at += LOAD_WIDTH;
            } else {
                return None;
            }
        }
        if !index.closed_guard(*guard, tests, outside) {
            return None;
        }
        Some(Placed {
            code: region.start..region.skip + 1,
            loads: first..loads.len(),
        })
    })();
    if placement.is_none() {
        loads.truncate(first);
    }
    placement
}

pub(super) fn drop_loads(unit: &mut Unit, guards: &[Guard]) {
    if guards.is_empty() {
        return;
    }
    let code = unit.code();
    let index = Index::new(code);
    let outside = crate::flow::outside_labels(unit.relocations(), unit.entries());
    let mut order: Vec<_> = guards
        .iter()
        .filter_map(|guard| index.present(*guard).map(|present| (present, guard)))
        .collect();
    order.sort_unstable_by_key(|(present, _)| *present);
    let mut loads = Vec::new();
    let mut sites = Vec::new();
    for (_, guard) in order {
        sites.extend(placed(
            code,
            guard,
            sites.len(),
            &index,
            &outside,
            &mut loads,
        ));
    }
    if sites.is_empty() {
        return;
    }
    // Why no frame operation is looked for: `hoist` places no guard in code that has one.
    let graph = unit.graph(true);
    let blocks = graph.bounds.len() - 2;
    let per_block = unit.block_groups();
    let flags = unit.constants();
    let Parts {
        code,
        heap,
        exported,
        ..
    } = unit.edit();
    let block_of = |position: usize| graph.bounds.partition_point(|bound| *bound <= position) - 1;
    // The loads each guard makes available, by the block its closing label starts.
    let mut established = HashMap::<usize, Vec<usize>>::default();
    for site in &sites {
        established
            .entry(block_of(site.code.end - 1))
            .or_default()
            .extend(site.loads.clone());
    }
    let mut readers = HashMap::<SlotId, Vec<usize>>::default();
    for (number, load) in loads.iter().enumerate() {
        for cell in [load.array, load.index, load.result] {
            readers.entry(cell).or_default().push(number);
        }
    }
    let step = |state: &mut Bits, group: &Group| {
        match &code[group.end] {
            Instruction::Extern(signature, _) => {
                let pushed: Vec<SlotId> = code[group.start..group.end]
                    .iter()
                    .filter_map(|instruction| match instruction {
                        Instruction::Push(slot) => Some(*slot),
                        _ => None,
                    })
                    .collect();
                match array_write(signature.as_str(), &pushed, |slot| {
                    heap[slot.0].ty.is_plain()
                }) {
                    ArrayWrite::Nothing => {}
                    ArrayWrite::Element { array, index } => {
                        let stored = (array, int_literal(heap, &flags, index));
                        for (number, load) in loads.iter().enumerate() {
                            let loaded = (load.array, int_literal(heap, &flags, load.index));
                            if store_may_change(None, stored, loaded) {
                                clear(state, number);
                            }
                        }
                    }
                    ArrayWrite::Anything => state.fill(0),
                }
            }
            Instruction::JumpIndirect(_) | Instruction::Return => state.fill(0),
            _ => {}
        }
        for cell in &group.writes {
            for load in readers.get(cell).into_iter().flatten() {
                clear(state, *load);
            }
        }
    };
    let enter = |block: usize, state: &mut Bits| {
        for load in established.get(&block).into_iter().flatten() {
            set(state, *load);
        }
    };
    let entry = available(&graph, blocks, loads.len().div_ceil(64), |block, state| {
        enter(block, state);
        for group in &per_block[block] {
            step(state, group);
        }
    });
    // The loads available before the instruction at `position`.
    let at = |position: usize| -> Option<Bits> {
        let block = block_of(position);
        let mut state = entry[block].clone()?;
        enter(block, &mut state);
        for group in per_block[block]
            .iter()
            .take_while(|group| group.end < position)
        {
            step(&mut state, group);
        }
        Some(state)
    };
    let mut writers = vec![0usize; heap.len()];
    let mut read_at = HashMap::<SlotId, Vec<usize>>::default();
    for load in &loads {
        read_at.entry(load.result).or_default();
    }
    for group in per_block.iter().flatten() {
        for cell in &group.writes {
            writers[cell.0] += 1;
        }
        for cell in &group.reads {
            if let Some(places) = read_at.get_mut(cell) {
                places.push(group.start);
            }
        }
    }
    let value = |slot: SlotId| int_literal(heap, &flags, slot);
    // Why equal values are one index: the cells that hold one constant are not merged yet.
    let same_index = |left: SlotId, right: SlotId| {
        left == right || value(left).is_some() && value(left) == value(right)
    };
    // Whether the later load running implies that the earlier one ran.
    let covers = |earlier: Option<SlotId>, later: Option<SlotId>| match (earlier, later) {
        (None, _) => true,
        (Some(earlier), Some(later)) => {
            earlier == later
                || value(earlier)
                    .zip(value(later))
                    .is_some_and(|(earlier, later)| earlier <= later)
        }
        (Some(_), None) => false,
    };
    // A result that may stand for another: only its load writes it and the host does not see it.
    let own =
        |cell: SlotId| writers[cell.0] == 1 && !exported.contains(heap[cell.0].symbol.as_str());
    let mut dropped = vec![false; loads.len()];
    let mut renames = HashMap::<SlotId, SlotId>::default();
    for number in 0..loads.len() {
        let load = &loads[number];
        if !own(load.result) {
            continue;
        }
        let Some(here) = at(sites[load.guard].code.start) else {
            continue;
        };
        let earlier = (0..number).find(|id| {
            let earlier = &loads[*id];
            get(&here, *id)
                && !dropped[*id]
                && earlier.array == load.array
                && same_index(earlier.index, load.index)
                && earlier.result != load.result
                && heap[earlier.result.0].ty == heap[load.result.0].ty
                && own(earlier.result)
                && covers(earlier.tested, load.tested)
                // Every read of the dropped result sees the earlier load unchanged.
                && read_at[&load.result]
                    .iter()
                    .all(|read| at(*read).is_some_and(|state| get(&state, *id)))
        });
        if let Some(earlier) = earlier {
            dropped[number] = true;
            renames.insert(load.result, loads[earlier].result);
        }
    }
    let mut removed = vec![false; code.len()];
    for site in &sites {
        if site.loads.clone().all(|load| dropped[load]) {
            removed[site.code.clone()].fill(true);
        } else {
            for number in site.loads.clone().filter(|number| dropped[*number]) {
                removed[loads[number].at..loads[number].at + LOAD_WIDTH].fill(true);
            }
        }
    }
    if !removed.contains(&true) {
        return;
    }
    // Why the vector is consumed: cloning every kept instruction copies each call's signature
    // and proof state.
    let mut rewritten = Vec::with_capacity(code.len());
    for (position, instruction) in std::mem::take(code).into_iter().enumerate() {
        if removed[position] {
            continue;
        }
        rewritten.push(match instruction {
            Instruction::Push(slot) => Instruction::Push(*renames.get(&slot).unwrap_or(&slot)),
            other => other,
        });
    }
    *code = rewritten;
}
