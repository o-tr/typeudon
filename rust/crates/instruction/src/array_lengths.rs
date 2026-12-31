//! A native array has the same length for its entire lifetime. A cell can hold
//! different arrays, so either all its allocation sites agree on a constant or
//! every assignment must publish the new length before the next read.
use super::facts::{Parts, Unit};
use super::flow::{Dominators, Graph, back_edges, loop_body};
use super::object_sites::Sites;
use super::present_arrays::{Env, Presence};
use super::*;
use std::collections::BTreeMap;
use typeudon_externs::{Ty, entry};

pub fn reuse(unit: &mut Unit) -> bool {
    // A frame restore can replace a reference without naming the cell.
    if result_coalesce::has_frame_operations(unit.code()) {
        return false;
    }
    let groups = unit.block_groups();
    let mut reads = BTreeMap::<SlotId, Vec<_>>::new();
    for (block, body) in groups.iter().enumerate() {
        for group in body {
            let Some(signature) = unit.code()[group.end].called() else {
                continue;
            };
            let ([array], [result]) = (&group.reads[..], &group.kills[..]) else {
                continue;
            };
            if let Some(row) = entry(signature.as_str())
                && let Some(element) = row.effect.array_length
                && unit.heap()[array.0].ty.ty() == Some(Ty::Array(element))
                && unit.heap()[result.0].ty == SlotType::INT32
            {
                reads.entry(*array).or_default().push((block, group));
            }
        }
    }
    if reads.is_empty() {
        return false;
    }
    // A return point reached only by calls inherits the caller's initialization.
    // Bypassing the callee for this query can only lose a first write: presence
    // and the length updates cover every write in the callee as well.
    let mut flow = Graph::clone(&unit.graph(false));
    flow.link_calls(unit.code(), unit.relocations(), unit.entries());
    flow.connect_call_sites();
    let blocks = groups.len();
    let dom = Dominators::new(&flow, blocks);
    let loops = back_edges(&flow, &dom, blocks);
    if loops.is_empty() {
        return false;
    }
    let mut stable = HashSet::default();
    let mut loop_reads = HashSet::default();
    for (header, latches) in loops {
        let body = loop_body(&flow, header, &latches, blocks);
        let writes: HashSet<_> = body
            .iter()
            .flat_map(|block| &groups[*block])
            .flat_map(|group| group.writes.iter().copied())
            .collect();
        for (array, uses) in &reads {
            if uses.iter().any(|(block, _)| body.contains(block)) {
                loop_reads.insert(*array);
                if !writes.contains(array) {
                    stable.insert(*array);
                }
            }
        }
    }
    if loop_reads.is_empty() {
        return false;
    }
    let constants = unit.constants();
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        ..
    } = unit.edit();
    let Some(sites) = Sites::analyze(code, heap, exported, extern_inputs) else {
        return false;
    };
    let presence = Presence::new(code, heap, exported, &groups, &constants);
    let env = Env {
        flow: &flow,
        sites: &sites,
    };
    let mut after = BTreeMap::<usize, Vec<Instruction>>::new();
    let mut changed = false;
    for (array, uses) in reads {
        if !loop_reads.contains(&array) || sites.holds_outside_array(array) {
            continue;
        }
        let mut allocations = sites.named_allocations(array).peekable();
        if allocations.peek().is_none()
            || !allocations.all(|at| {
                code[at]
                    .called()
                    .and_then(|sig| entry(sig.as_str()))
                    .is_some_and(|row| {
                        row.id.is_array_constructor()
                            && row.id.value_result() == heap[array.0].ty.ty()
                    })
            })
        {
            continue;
        }
        // A possible read before assignment must still fault at its original position.
        if !uses
            .iter()
            .all(|(block, g)| presence.holds_reference(&env, array, *block, g.end))
        {
            continue;
        }
        let read = uses[0].1;
        let holder = if let Some(length) = presence.common_length(&sites, array) {
            length
        } else {
            if !stable.contains(&array) {
                continue;
            }
            let holder = SlotId(heap.len());
            heap.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol: format!("__array_length_{}", holder.0),
                ty: SlotType::INT32,
                initializer: None,
            });
            for group in groups
                .iter()
                .flatten()
                .filter(|g| g.writes.contains(&array))
            {
                let update = after.entry(group.end).or_default();
                if let [length] = &group.reads[..]
                    && heap[length.0].ty == SlotType::INT32
                    && let Some(signature) = code[group.end].called()
                    && entry(signature.as_str()).is_some_and(|row| row.id.is_array_constructor())
                {
                    update.extend([
                        Instruction::Push(*length),
                        Instruction::Push(holder),
                        Instruction::Copy,
                    ]);
                } else {
                    update.extend([
                        Instruction::Push(array),
                        Instruction::Push(holder),
                        claims::unclaimed(&code[read.end]),
                    ]);
                }
            }
            holder
        };
        for (_, group) in uses {
            code[group.start] = Instruction::Push(holder);
            code[group.end] = Instruction::Copy;
        }
        changed = true;
    }
    if !after.is_empty() {
        let old = std::mem::take(code);
        let added: usize = after.values().map(Vec::len).sum();
        code.reserve_exact(old.len() + added);
        for (at, op) in old.into_iter().enumerate() {
            code.push(op);
            if let Some(update) = after.remove(&at) {
                code.extend(update);
            }
        }
    }
    changed
}
