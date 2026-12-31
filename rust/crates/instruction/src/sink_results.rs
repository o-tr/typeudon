//! Moves a computation into the one block that reads its result.
//!
//! A value is often computed where its operands are at hand although only a branch off the hot
//! path reads it, such as the Double of an index that is also a property key. Every execution then
//! pays the extern that only that branch needs.
//!
//! The move is made only when it cannot change what is read, what faults or how often the extern
//! runs: the catalog says the extern cannot fault, writes only its result and runs no project code,
//! the result cell has exactly two occurrences (the write and the one read), the computation's
//! block dominates the reading block, the reading block is not on a cycle, and nothing between
//! writes an operand cell or leaves the function.
use super::facts::Unit;
use super::facts::{Faults, Reads, effect, inputs};
use super::flow::{Graph, accesses};
use super::*;

pub fn sink(unit: &mut Unit) {
    let (heap, exported, extern_inputs) = (unit.heap(), unit.exported(), unit.extern_inputs());
    let code = unit.code();
    // Why dense arrays and not maps: a cell number indexes the heap, and the scan covers the
    // whole program. Only two pushes per cell are kept, because only a cell with exactly two
    // occurrences is a candidate.
    let mut occurrences = vec![0u32; heap.len()];
    let mut pushes = vec![[usize::MAX; 2]; heap.len()];
    for (at, instruction) in code.iter().enumerate() {
        if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction {
            if matches!(instruction, Instruction::Push(_)) && occurrences[slot.0] < 2 {
                let seen = pushes[slot.0].iter().filter(|p| **p != usize::MAX).count();
                pushes[slot.0][seen] = at;
            }
            occurrences[slot.0] = occurrences[slot.0].saturating_add(1);
        }
    }
    // (first push, the extern, where its read's run of pushes starts)
    let mut candidates = Vec::<(usize, usize, usize)>::new();
    for (index, instruction) in code.iter().enumerate() {
        let Instruction::Extern(signature, count) = instruction else {
            continue;
        };
        let Some(first) = index.checked_sub(*count) else {
            continue;
        };
        let row = effect(signature);
        if row.faults != Faults::Never
            || row.reads != Reads::ResultOnly
            || !row.cannot_run_project_code()
            || inputs(extern_inputs, signature, *count) + 1 != *count
        {
            continue;
        }
        let Some(Instruction::Push(to)) = code.get(index - 1) else {
            continue;
        };
        if occurrences[to.0] != 2 || exported.contains(heap[to.0].symbol.as_str()) {
            continue;
        }
        if !code[first..index]
            .iter()
            .all(|instruction| matches!(instruction, Instruction::Push(_)))
        {
            continue;
        }
        // The one read: a push of the result outside this extern, and the first instruction of the
        // run of pushes it belongs to, where the computation is put back.
        let Some(read) = pushes[to.0]
            .iter()
            .copied()
            .find(|at| *at != usize::MAX && *at != index - 1)
        else {
            continue;
        };
        let mut start = read;
        while start > 0 && matches!(code[start - 1], Instruction::Push(_)) {
            start -= 1;
        }
        candidates.push((first, index, start));
    }
    if candidates.is_empty() {
        return;
    }
    let graph = unit.graph(false);
    let blocks = graph.bounds.len() - 1;
    let block_of = |position: usize| graph.bounds[..blocks].partition_point(|b| *b <= position) - 1;
    // Why the checks run for every candidate before the greedy choice: each is a pure function of
    // the code and the graph, so they run on every core, and only the choice of which moves
    // may share blocks needs the candidates in order.
    let evaluate = |(first, index, start): (usize, usize, usize)| -> Option<Move> {
        let (from_block, to_block) = (block_of(first), block_of(start));
        if from_block == to_block || graph.entered[to_block] {
            return None;
        }
        let operands: Vec<SlotId> = code[first..index - 1]
            .iter()
            .filter_map(|instruction| match instruction {
                Instruction::Push(slot) => Some(*slot),
                _ => None,
            })
            .collect();
        let region = region(&graph, from_block, to_block)?;
        // Why every extern on the way must be non-reentrant: one that can call back into the
        // behavior may run it again, and the nested run can overwrite a cell the moved extern
        // reads.
        let clean = |slice: &[Instruction]| {
            slice.iter().all(|instruction| match instruction {
                Instruction::Extern(signature, _) => effect(signature).cannot_run_project_code(),
                _ => true,
            }) && accesses(slice, 0..slice.len(), extern_inputs)
                .all(|access| access.writes().all(|cell| !operands.contains(&cell)))
        };
        let ends = graph.bounds[from_block + 1];
        if !clean(&code[index + 1..ends])
            || !clean(&code[graph.bounds[to_block]..start])
            || region.iter().any(|block| {
                let slice = &code[graph.bounds[*block]..graph.bounds[*block + 1]];
                slice.iter().any(|instruction| {
                    matches!(
                        instruction,
                        Instruction::JumpIndirect(_)
                            | Instruction::Return
                            | Instruction::SaveFrame(_)
                            | Instruction::RestoreFrame(_)
                    )
                }) || !clean(slice)
            })
        {
            return None;
        }
        Some(Move {
            first,
            end: index + 1,
            start,
            from_block,
            region,
        })
    };
    use rayon::prelude::*;
    let evaluated: Vec<_> = if crate::may_fork() {
        candidates.par_iter().map(|c| evaluate(*c)).collect()
    } else {
        candidates.iter().map(|c| evaluate(*c)).collect()
    };
    let mut touched = HashSet::<usize>::default();
    let mut moves = Vec::<(usize, usize, usize)>::new();
    for Move {
        first,
        end,
        start,
        from_block,
        region,
    } in evaluated.into_iter().flatten()
    {
        if region.iter().any(|block| touched.contains(block)) || touched.contains(&from_block) {
            continue;
        }
        touched.extend(region);
        touched.insert(from_block);
        moves.push((first, end, start));
    }
    if moves.is_empty() {
        return;
    }
    let mut inserts = HashMap::<usize, Vec<Instruction>>::default();
    let mut removed = vec![false; code.len()];
    for (first, end, start) in moves {
        inserts
            .entry(start)
            .or_default()
            .extend(code[first..end].iter().cloned());
        removed[first..end].fill(true);
    }
    // Why the vector is consumed: cloning every kept instruction copies each call's signature
    // and proof state.
    let code = unit.edit().code;
    let mut rewritten = Vec::with_capacity(code.len());
    for (position, instruction) in std::mem::take(code).into_iter().enumerate() {
        if let Some(moved) = inserts.remove(&position) {
            rewritten.extend(moved);
        }
        if !removed[position] {
            rewritten.push(instruction);
        }
    }
    *code = rewritten;
}

/// A computation at `first..end` that moves to `start`.
struct Move {
    first: usize,
    end: usize,
    start: usize,
    from_block: usize,
    region: Vec<usize>,
}

/// The blocks that can run between `from` and `to` (including `to`), when `from` dominates `to`
/// and `to` is not on a cycle that avoids `from`; `None` otherwise.
fn region(graph: &Graph, from: usize, to: usize) -> Option<Vec<usize>> {
    let blocks = graph.successors.len();
    let mut reached = vec![false; blocks];
    let mut stack: Vec<usize> = (0..blocks).filter(|block| graph.entered[*block]).collect();
    while let Some(block) = stack.pop() {
        if block == from || std::mem::replace(&mut reached[block], true) {
            continue;
        }
        stack.extend(graph.successors[block].iter().copied());
    }
    if reached[to] {
        return None;
    }
    let mut forward = vec![false; blocks];
    let mut stack: Vec<usize> = graph.successors[from].clone();
    while let Some(block) = stack.pop() {
        if block == from || std::mem::replace(&mut forward[block], true) {
            continue;
        }
        if block != to {
            stack.extend(graph.successors[block].iter().copied());
        }
    }
    if !forward[to] {
        return None;
    }
    // A cycle through `to` would run it again for one run of the widening.
    let mut seen = vec![false; blocks];
    let mut stack: Vec<usize> = graph.successors[to].clone();
    while let Some(block) = stack.pop() {
        if block == from || std::mem::replace(&mut seen[block], true) {
            continue;
        }
        stack.extend(graph.successors[block].iter().copied());
    }
    if seen[to] {
        return None;
    }
    let mut backward = vec![false; blocks];
    let mut stack = vec![to];
    while let Some(block) = stack.pop() {
        if block == from || std::mem::replace(&mut backward[block], true) {
            continue;
        }
        stack.extend(graph.predecessors[block].iter().copied());
    }
    Some(
        (0..blocks)
            .filter(|block| forward[*block] && backward[*block] && *block != to)
            .collect(),
    )
}
