use super::facts::{Parts, Unit};
use super::flow::Group;
use super::liveness::{Live, Prefer, set_bit};
use super::*;

/// Whether the call may go when nothing reads its result.
pub(crate) fn removable(signature: &Signature) -> bool {
    signature.is_infallible() || super::facts::effect(signature).discardable
}

/// Removes COPYs and pure externs into private cells that nothing else touches. Exported cells are
/// visible to the host; every other occurrence of a cell (extern operand, jump
/// condition, copy source, indirect jump) may read it.
pub fn eliminate(code: &mut Vec<Instruction>, heap: &[HeapSlot], exported: &HashSet<&str>) {
    remove(code, heap, exported, false);
}

/// Removes only the widenings into cells nothing else touches. Why not every store: before the
/// async jobs and frame saves are generated, a copy that nothing here reads can still be read by
/// code that is not emitted yet, but the Double that an Int32 is widened to never is.
pub fn eliminate_widenings(
    code: &mut Vec<Instruction>,
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
) {
    remove(code, heap, exported, true);
}

fn remove(
    code: &mut Vec<Instruction>,
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    widenings_only: bool,
) {
    // Why the whole census repeats while a round removes something: a store removed from between
    // the operands of another can leave those operands adjacent, a store the census did not see.
    loop {
        // A presence test whose tag nothing read leaves an empty branch, whose condition is then
        // unread in turn.
        if !widenings_only {
            super::jumps::eliminate_empty_branches(code);
        }
        // Why dense counters and not maps: a cell number is an index into the heap, and the scan runs
        // over the whole program.
        let mut writes = vec![0usize; heap.len()];
        let mut occurrences = vec![0usize; heap.len()];
        let mut stores = Vec::<Store>::new();
        for (index, instruction) in code.iter().enumerate() {
            match instruction {
                Instruction::Push(slot) | Instruction::JumpIndirect(slot) => {
                    occurrences[slot.0] += 1;
                }
                _ => {}
            }
            if let Some(store) = removable_store(code, index, widenings_only) {
                writes[store.destination.0] += 1;
                stores.push(store);
            }
        }
        let unread = |slot: SlotId, writes: &[usize], occurrences: &[usize]| {
            writes[slot.0] > 0
                && occurrences[slot.0] == writes[slot.0]
                && !exported.contains(heap[slot.0].symbol.as_str())
        };
        let mut first = vec![0usize; heap.len() + 1];
        for store in &stores {
            first[store.destination.0 + 1] += 1;
        }
        for slot in 0..heap.len() {
            first[slot + 1] += first[slot];
        }
        let mut next = first.clone();
        let mut by_destination = vec![0usize; stores.len()];
        for (index, store) in stores.iter().enumerate() {
            by_destination[next[store.destination.0]] = index;
            next[store.destination.0] += 1;
        }
        // Why a worklist and not a rescan per round: removing a store drops the reads of its source,
        // which can leave that cell unread in turn, and a chain is as long as the program is deep. The
        // set removed is the same: a cell once unread stays unread as stores go.
        let mut pending: Vec<SlotId> = (0..heap.len())
            .map(SlotId)
            .filter(|slot| unread(*slot, &writes, &occurrences))
            .collect();
        if pending.is_empty() {
            return;
        }
        // The length of the sequence removed from each index, zero where nothing is.
        let mut removed = vec![0; code.len()];
        while let Some(cell) = pending.pop() {
            for store in &by_destination[first[cell.0]..first[cell.0 + 1]] {
                let Store {
                    index,
                    sources,
                    destination,
                } = stores[*store];
                if removed[index] != 0 {
                    continue;
                }
                removed[index] = 2 + sources.iter().flatten().count();
                writes[destination.0] -= 1;
                occurrences[destination.0] -= 1;
                for source in sources.into_iter().flatten() {
                    occurrences[source.0] -= 1;
                    if unread(source, &writes, &occurrences) {
                        pending.push(source);
                    }
                }
            }
        }
        // Why a swap-compaction and not a rebuilt vector: copying every kept instruction would
        // copy each call's signature and proof state.
        let mut index = 0;
        let mut kept = 0;
        while index < code.len() {
            if removed[index] != 0 {
                index += removed[index];
                continue;
            }
            code.swap(kept, index);
            kept += 1;
            index += 1;
        }
        code.truncate(kept);
    }
}

#[derive(Clone, Copy)]
struct Store {
    index: usize,
    sources: [Option<SlotId>; 2],
    destination: SlotId,
}

/// The most cells one solve tracks, which bounds its memory to 512 bytes a block.
const OVERWRITTEN_BATCH: usize = 4096;

/// Removes the COPYs and pure externs whose cell is written again on every path before anything
/// reads it. `eliminate` keeps them because the cell is read somewhere else in the program.
pub fn eliminate_overwritten(unit: &mut Unit) {
    // Why not look inside a frame operation: it reads and writes cells without naming them.
    if unit.code().iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    }) {
        return;
    }
    // Why repeated: a removed store no longer reads its source.
    while remove_overwritten(unit) {}
}

fn remove_overwritten(unit: &mut Unit) -> bool {
    let graph = unit.graph(false);
    let per_block = unit.block_groups();
    let Parts {
        code,
        heap,
        exported,
        ..
    } = unit.edit();
    let blocks = graph.successors.len();
    // Control that leaves the code held here (a return, the end of an event, a call to another
    // segment) goes to one added block that reads every cell.
    let exit = blocks;
    let mut successors = graph.successors.clone();
    let mut predecessors = graph.predecessors.clone();
    successors.push(Vec::new());
    predecessors.push(Vec::new());
    for &block in &graph.leaves {
        successors[block].push(exit);
        predecessors[exit].push(block);
    }
    // A call that can run project code reads cells it does not name.
    let reads_all: Vec<Vec<bool>> = per_block
        .iter()
        .map(|groups| {
            groups
                .iter()
                .map(|group| group.runs_project_code(code))
                .collect()
        })
        .collect();
    let mut wanted = vec![false; heap.len()];
    let mut candidates = Vec::new();
    for group in per_block.iter().flatten() {
        if let Some(cell) = stored(code, group)
            && !wanted[cell.0]
            && !exported.contains(heap[cell.0].symbol.as_str())
        {
            wanted[cell.0] = true;
            candidates.push(cell);
        }
    }
    let mut bit_of = vec![usize::MAX; heap.len()];
    // The length of the sequence removed from each index, zero where nothing is.
    let mut removed = vec![0; code.len()];
    let mut any = false;
    for batch in candidates.chunks(OVERWRITTEN_BATCH) {
        for (bit, cell) in batch.iter().enumerate() {
            bit_of[cell.0] = bit;
        }
        let words = batch.len().div_ceil(64);
        let mut reads = vec![0u64; (blocks + 1) * words];
        let mut kill = vec![0u64; (blocks + 1) * words];
        reads[exit * words..].fill(!0);
        // One block backwards from the cells live at its end.
        let step = |block: usize, live: &mut [u64], mut dead: Option<&mut dyn FnMut(&Group)>| {
            let Some(groups) = per_block.get(block) else {
                return;
            };
            for (number, group) in groups.iter().enumerate().rev() {
                if let Some(dead) = dead.as_mut()
                    && let Some(cell) = stored(code, group)
                    && bit_of[cell.0] != usize::MAX
                    && live[bit_of[cell.0] / 64] >> (bit_of[cell.0] % 64) & 1 == 0
                {
                    dead(group);
                }
                for cell in &group.kills {
                    if let Some(&bit) = bit_of.get(cell.0).filter(|bit| **bit != usize::MAX) {
                        live[bit / 64] &= !(1 << (bit % 64));
                    }
                }
                if reads_all[block][number] {
                    live.fill(!0);
                }
                for cell in &group.reads {
                    if let Some(&bit) = bit_of.get(cell.0).filter(|bit| **bit != usize::MAX) {
                        set_bit(live, bit);
                    }
                }
            }
        };
        for block in 0..blocks {
            let range = block * words..(block + 1) * words;
            // The cells read before being written: the block run backwards from nothing live.
            step(block, &mut reads[range.clone()], None);
            // The cells written before being read: those a block run from everything live loses.
            let mut all = vec![!0u64; words];
            step(block, &mut all, None);
            for (kill, all) in kill[range].iter_mut().zip(all) {
                *kill = !all;
            }
        }
        let live = Live::solve(
            &successors,
            &predecessors,
            words,
            &reads,
            &kill,
            Prefer::Highest,
            |_| true,
        )
        .expect("an uncharged solve finishes");
        let mut end = vec![0u64; words];
        for block in 0..blocks {
            live.end_into(&successors, block, &mut end);
            step(
                block,
                &mut end,
                Some(&mut |group| {
                    removed[group.start] = group.end + 1 - group.start;
                    any = true;
                }),
            );
        }
        for cell in batch {
            bit_of[cell.0] = usize::MAX;
        }
    }
    if any {
        let mut index = 0;
        let mut kept = 0;
        while index < code.len() {
            if removed[index] != 0 {
                index += removed[index];
                continue;
            }
            code.swap(kept, index);
            kept += 1;
            index += 1;
        }
        code.truncate(kept);
    }
    any
}

/// The cell the group writes when it is a removable store. Why the length test: a call without
/// operands has no start of its own.
fn stored(code: &[Instruction], group: &Group) -> Option<SlotId> {
    let store = removable_store(code, group.start, false)?;
    (group.end == group.start + 1 + store.sources.iter().flatten().count())
        .then_some(store.destination)
}

/// The COPY or pure extern starting at `index`, when it is one this pass may remove.
fn removable_store(code: &[Instruction], index: usize, widenings_only: bool) -> Option<Store> {
    let store = |source: SlotId, second: Option<SlotId>, destination: SlotId| Store {
        index,
        sources: [Some(source), second],
        destination,
    };
    if !widenings_only
        && let Some(
            [
                Instruction::Push(left),
                Instruction::Push(right),
                Instruction::Push(destination),
                Instruction::Extern(signature, 3),
            ],
        ) = code.get(index..index.saturating_add(4))
        && removable(signature)
    {
        return Some(store(*left, Some(*right), *destination));
    }
    let (source, destination) = match code.get(index..index.saturating_add(3))? {
        [
            Instruction::Push(source),
            Instruction::Push(destination),
            Instruction::Copy,
        ] if source != destination && !widenings_only => (source, destination),
        [
            Instruction::Push(source),
            Instruction::Push(destination),
            Instruction::Extern(signature, 2),
        ] if widenings_only && super::facts::effect(signature).widening.is_some() => {
            (source, destination)
        }
        _ if widenings_only => return None,
        [
            Instruction::Push(source),
            Instruction::Push(destination),
            Instruction::Extern(signature, 2),
        ] if removable(signature) => (source, destination),
        _ => return None,
    };
    Some(store(*source, None, *destination))
}
