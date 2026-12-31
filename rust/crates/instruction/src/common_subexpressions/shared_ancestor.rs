//! Where to compute, ahead of the branches, an operation that sibling branches repeat.
//!
//! The computations of an operation are grouped by the nearest block above them that writes one of
//! its operands, and each group gets a candidate place: the last block that every path to any of
//! them passes through, or one above it that is in no loop without all of them and in no loop that
//! leaves the operands alone. The candidate is kept
//! when some run passes four computations that it makes redundant. A run that takes none of the
//! branches does the operation once more than before. All the pass knows of a branch is that it
//! may be skipped as likely as taken, so four branches are the fewest that save a whole operation
//! on average. That extra run is also why only an operation that cannot fault there is moved, and
//! why branches that exclude each other are left alone.

use super::super::flow::Dominators;
use super::*;
use crate::flow::{back_edges, loop_body};
use std::collections::BTreeMap;

/// The fewest computations of one run that make computing ahead pay: see the module's note.
const FEWEST: usize = 4;

/// One computation to add: before the group of this number in the block, at this instruction.
pub(super) struct Insertion {
    pub(super) key: usize,
    pub(super) block: usize,
    pub(super) group: usize,
    pub(super) at: usize,
    pub(super) signature: Signature,
}

/// A candidate and the computations it was made for.
struct Candidate {
    insertion: Insertion,
    members: Vec<usize>,
}

/// Whether the operation of this number can run at this instruction of this block, whatever the
/// program would do from there, without faulting.
pub(super) type CannotFault<'a> = dyn FnMut(usize, usize, usize) -> bool + 'a;

/// The computations to add, given which computations are `redundant` without them.
pub(super) fn choose(
    run: &Run<'_>,
    operands: &[Vec<SlotId>],
    redundant: &[bool],
    cannot_fault: &mut CannotFault<'_>,
) -> Vec<Insertion> {
    let candidates = candidates(run, operands, cannot_fault);
    if candidates.is_empty() {
        return Vec::new();
    }
    let (all, members): (Vec<_>, Vec<_>) = candidates
        .into_iter()
        .map(|candidate| (candidate.insertion, candidate.members))
        .unzip();
    let with = run.redundant(&all);
    let blocks = block_of(run);
    let block = |number: usize| blocks[&run.effects.computations[number].end];
    all.into_iter()
        .zip(members)
        .filter(|(insertion, members)| {
            let saved: HashSet<usize> = members
                .iter()
                .filter(|number| with[**number] && !redundant[**number])
                .map(|number| block(*number))
                .collect();
            saved.len() >= FEWEST && one_run_passes(run.graph, &saved, insertion.block, FEWEST)
        })
        .map(|(insertion, _)| insertion)
        .collect()
}

/// The block of each computation, by the position of its last instruction.
fn block_of(run: &Run<'_>) -> HashMap<usize, usize> {
    run.per_block
        .iter()
        .enumerate()
        .flat_map(|(block, groups)| {
            groups
                .iter()
                .filter(|group| run.effects.computed.contains_key(&group.end))
                .map(move |group| (group.end, block))
        })
        .collect()
}

/// Whether some run passes `count` of the blocks, or one of them `count` times, without `avoided`
/// running between.
fn one_run_passes(graph: &Graph, blocks: &HashSet<usize>, avoided: usize, count: usize) -> bool {
    let total = graph.bounds.len() - 2;
    // How many of the blocks, up to `count`, a run starting at each block can pass.
    let mut passed = HashMap::<usize, usize>::default();
    let mut pending: Vec<usize> = blocks.iter().copied().collect();
    while let Some(block) = pending.pop() {
        let after = graph.successors[block]
            .iter()
            .filter(|next| **next < total && **next != avoided)
            .filter_map(|next| passed.get(next))
            .max();
        let now = (after.copied().unwrap_or(0) + usize::from(blocks.contains(&block))).min(count);
        if now == count {
            return true;
        }
        if now > passed.get(&block).copied().unwrap_or(0) {
            passed.insert(block, now);
            pending.extend(
                graph.predecessors[block]
                    .iter()
                    .filter(|p| **p < total && **p != avoided),
            );
        }
    }
    false
}

/// The natural loops: each header with the blocks its back edges come from.
fn loops(graph: &Graph, dominators: &Dominators, blocks: usize) -> Vec<(usize, HashSet<usize>)> {
    back_edges(graph, dominators, blocks)
        .into_iter()
        .map(|(header, latches)| (header, loop_body(graph, header, &latches, blocks)))
        .collect()
}

fn candidates(
    run: &Run<'_>,
    operands: &[Vec<SlotId>],
    cannot_fault: &mut CannotFault<'_>,
) -> Vec<Candidate> {
    let code = run.effects.code;
    let computations = run.effects.computations;
    let blocks = run.per_block.len();
    let block_of = block_of(run);
    let mut by_key = vec![Vec::<usize>::new(); operands.len()];
    for (number, computation) in computations.iter().enumerate() {
        by_key[computation.key].push(number);
    }
    let written: Vec<HashSet<SlotId>> = run
        .per_block
        .iter()
        .map(|groups| {
            groups
                .iter()
                .flat_map(|g| g.writes.iter().copied())
                .collect()
        })
        .collect();
    let dominators = Dominators::new(run.graph, blocks);
    let loops = loops(run.graph, &dominators, blocks);
    let changed: HashSet<SlotId> = written.iter().flatten().copied().collect();
    let mut candidates = Vec::new();
    for (key, numbers) in by_key.iter().enumerate() {
        // Why not an operation on constants: the fold removes it where it can, and ahead of the
        // branches it is paid by the runs that take none.
        if numbers.len() < FEWEST || !operands[key].iter().any(|cell| changed.contains(cell)) {
            continue;
        }
        let mut groups = BTreeMap::<usize, Vec<usize>>::new();
        for &number in numbers {
            let mut above = dominators.parent(block_of[&computations[number].end]);
            while let Some(block) = above
                && !operands[key]
                    .iter()
                    .any(|cell| written[block].contains(cell))
            {
                above = dominators.parent(block);
            }
            groups
                .entry(above.unwrap_or(blocks))
                .or_default()
                .push(number);
        }
        for members in groups
            .into_values()
            .filter(|members| members.len() >= FEWEST)
        {
            let held: Vec<usize> = members
                .iter()
                .map(|number| block_of[&computations[*number].end])
                .collect();
            let Some(block) = held
                .iter()
                .skip(1)
                .try_fold(held[0], |a, b| dominators.common(a, *b))
                .and_then(|block| {
                    let kept = |body: &HashSet<usize>| {
                        held.iter().all(|h| body.contains(h))
                            && body.iter().any(|block| {
                                operands[key]
                                    .iter()
                                    .any(|cell| written[*block].contains(cell))
                            })
                    };
                    outside_loops(block, kept, &loops, &dominators)
                })
            else {
                continue;
            };
            let Some((group, at)) = end_of(code, run.per_block[block].as_slice()) else {
                continue;
            };
            let signatures: Vec<&Signature> = members
                .iter()
                .filter_map(|number| match &code[computations[*number].end] {
                    Instruction::Extern(signature, _) => Some(signature),
                    _ => None,
                })
                .collect();
            let Some(first) = signatures.first() else {
                continue;
            };
            let signature = first.ahead_of(&signatures);
            if !cannot_fault(key, block, at) {
                continue;
            }
            candidates.push(Candidate {
                insertion: Insertion {
                    key,
                    block,
                    group,
                    at,
                    signature,
                },
                members,
            });
        }
    }
    candidates
}

/// The block itself, or the nearest one above it that is in no loop but the `kept` ones: those
/// that hold every computation and change an operand. A computation inside any other loop would
/// run in every iteration, for branches after the loop or for a value that stays the same.
fn outside_loops(
    mut block: usize,
    kept: impl Fn(&HashSet<usize>) -> bool,
    loops: &[(usize, HashSet<usize>)],
    dominators: &Dominators,
) -> Option<usize> {
    while let Some((header, _)) = loops
        .iter()
        .find(|(_, body)| body.contains(&block) && !kept(body))
    {
        block = dominators.parent(*header)?;
    }
    Some(block)
}

/// Where a computation goes at the end of a block: before the transfer that leaves it, if any.
fn end_of(code: &[Instruction], groups: &[Group]) -> Option<(usize, usize)> {
    let last = groups.last()?;
    Some(match code[last.end] {
        Instruction::Jump(_)
        | Instruction::JumpIfFalse(_)
        | Instruction::JumpIndirect(_)
        | Instruction::Return => (groups.len() - 1, last.start),
        _ => (groups.len(), last.end + 1),
    })
}
