//! Takes the tests off a guard that the forwarded code shows cannot fail: `mark` decides and marks
//! the guard's reference test, and `delete` takes the tests out of the finished code.
//!
//! Two proofs, either of which is enough.
//!
//! The array has been read already: on every path to the guard an element of the same cell was
//! read, the cell was not written since, and nothing that can run project code ran. That read
//! completed, so the array was there with that element, and an array cannot change its length.
//! This trusts no type. An event or a return from a call starts with nothing known.
//!
//! The guard only asks for presence (its loads are of a descriptor's fixed cells), the cell is
//! written on every path to it, and every value it can hold is a reference: an allocation, or a
//! field whose every store in the program stores one (`Presence::holds_reference`).
//!
//! Why decided after the passes that forward values and not after the rounds: a later round can
//! move a read behind a guard of its own, and those passes leave copies behind where a removed
//! guard lets them share more loads, which made generated code longer.
//! Why deleted only after cells are shared: sharing takes the copies in the order of their blocks,
//! so blocks joined before it changed which cells it merged, and code grew. Why not decide then
//! as well: a shared cell has the writes of several values.
//! Why a guard is read from its tests and not its loads: those passes turn loads into copies.
//! Why repeated: what a guard held runs on every path once it goes, which the guard after it
//! may need.
use super::super::common_subexpressions::{Bits, available, clear, get, set};
use super::super::facts::effect;
use super::super::facts::{Parts, Unit};
use super::super::flow::Group;
use super::super::object_sites::Sites;
use super::super::present_arrays::{Env, Presence};
use super::super::*;
use super::guard_shape::{self, Guard, HEAD, Index, REFERENCE_EXTERN_OFFSET};
use crate::facts::cells::int_literal;
use typeudon_externs::KnownExtern;

pub(super) fn mark(unit: &mut Unit, guards: &[Guard]) {
    if guards.is_empty() {
        return;
    }
    // The analysis takes guards out as it proves them, and the code is put back afterwards.
    let original = unit.code().to_vec();
    let mut passed = HashSet::<LabelId>::default();
    // Why a bound: each pass analyses the program, and only a chain of arrays each read out of
    // the last needs more than a few.
    for _ in 0..16 {
        let proven = drop_once(unit, guards);
        if proven.is_empty() {
            break;
        }
        passed.extend(proven);
    }
    let code = unit.edit().code;
    *code = original;
    for at in HEAD..code.len() {
        if matches!(code[at], Instruction::Label(label) if passed.contains(&label))
            && guard_shape::head_at(code, at - HEAD).is_some()
            && let Instruction::Extern(signature, _) =
                &mut code[at - HEAD + REFERENCE_EXTERN_OFFSET]
        {
            *signature = std::mem::take(signature).proven_false();
        }
    }
}

/// Removes the tests of every marked guard. The labels stay: they are no instructions, and
/// another jump may have been given one since.
pub(super) fn delete(code: &mut Vec<Instruction>) {
    let index = Index::new(code);
    let mut removed = vec![false; code.len()];
    for at in REFERENCE_EXTERN_OFFSET..code.len() {
        let Instruction::Extern(signature, _) = &code[at] else {
            continue;
        };
        if !signature.is_false() {
            continue;
        }
        let Some(guard) = guard_shape::head_at(code, at - REFERENCE_EXTERN_OFFSET) else {
            continue;
        };
        let Some(region) = index.region(code, guard) else {
            continue;
        };
        if region.start != at - REFERENCE_EXTERN_OFFSET {
            continue;
        }
        let Some(tests) = guard_shape::length_tests(code, &region) else {
            continue;
        };
        if !index.only_guard_jumps(guard, tests.len()) {
            continue;
        }
        // Labels stay for the final code. Only a whole still-recognized test goes.
        removed[region.start..region.present].fill(true);
        for test in tests {
            removed[test.range].fill(true);
        }
    }
    let mut removed = removed.into_iter();
    code.retain(|_| !removed.next().unwrap_or(false));
}

/// A guard still in the code.
struct Standing {
    array: SlotId,
    /// The largest index whose element the length has to hold; none where presence is enough.
    need: Option<i32>,
    /// The position of its reference test, and the positions its removal takes out.
    start: usize,
    present: LabelId,
    tests: Vec<std::ops::Range<usize>>,
}

fn standing(
    code: &[Instruction],
    heap: &[HeapSlot],
    guards: &[Guard],
    constants: &[bool],
    outside: &HashSet<LabelId>,
) -> Vec<Standing> {
    if guards.is_empty() {
        return Vec::new();
    }
    let index = Index::new(code);
    let mut found = Vec::new();
    for guard in guards {
        let Some(region) = index.region(code, *guard) else {
            continue;
        };
        let Some(lengths) = guard_shape::length_tests(code, &region) else {
            continue;
        };
        if !index.closed_guard(*guard, lengths.len(), outside) {
            continue;
        }
        let mut tests = Vec::with_capacity(lengths.len() + 2);
        tests.push(region.start..region.present + 1);
        let mut need = None;
        let mut known = true;
        for length in lengths {
            let read = int_literal(heap, constants, length.index);
            known &= read.is_some();
            need = need.max(read);
            tests.push(length.range);
        }
        if !known {
            continue;
        }
        tests.push(region.skip..region.skip + 1);
        found.push(Standing {
            array: region.head.array,
            need,
            start: region.start,
            present: guard.present,
            tests,
        });
    }
    found
}

/// Takes out the guards proven now and returns their labels of presence.
fn drop_once(unit: &mut Unit, guards: &[Guard]) -> Vec<LabelId> {
    let graph = unit.graph(true);
    let blocks = graph.bounds.len() - 2;
    let per_block = unit.block_groups();
    let constants = unit.constants();
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        relocations,
        entries,
        ..
    } = unit.edit();
    let outside = crate::flow::outside_labels(relocations, entries);
    let standing = standing(code, heap, guards, &constants, &outside);
    if standing.is_empty() {
        return Vec::new();
    }
    let mut of_array = HashMap::<SlotId, Vec<usize>>::default();
    for (number, guard) in standing.iter().enumerate() {
        // Why not an exported cell: the host writes it where no instruction shows it.
        if !exported.contains(heap[guard.array.0].symbol.as_str()) {
            of_array.entry(guard.array).or_default().push(number);
        }
    }
    let step = |state: &mut Bits, group: &Group| {
        let clears = match &code[group.end] {
            Instruction::Extern(signature, _) => {
                !effect(signature.as_str()).cannot_run_project_code()
            }
            Instruction::JumpIndirect(_) | Instruction::Return => true,
            _ => false,
        };
        if clears {
            state.fill(0);
        }
        for cell in &group.writes {
            for number in of_array.get(cell).into_iter().flatten() {
                clear(state, *number);
            }
        }
        let Instruction::Extern(signature, 3) = &code[group.end] else {
            return;
        };
        if signature.as_str() != KnownExtern::ObjectGet.signature() || group.end - group.start != 3
        {
            return;
        }
        let (Instruction::Push(array), Instruction::Push(index), Instruction::Push(result)) = (
            &code[group.start],
            &code[group.start + 1],
            &code[group.start + 2],
        ) else {
            return;
        };
        if array == result {
            return;
        }
        let index = int_literal(heap, &constants, *index);
        for number in of_array.get(array).into_iter().flatten() {
            if standing[*number]
                .need
                .is_none_or(|need| index.is_some_and(|index| index >= need))
            {
                set(state, *number);
            }
        }
    };
    let entry = available(
        &graph,
        blocks,
        standing.len().div_ceil(64),
        |block, state| {
            for group in &per_block[block] {
                step(state, group);
            }
        },
    );
    let block_of = |position: usize| graph.bounds.partition_point(|bound| *bound <= position) - 1;
    let mut sites = None;
    let mut presence = None;
    let mut removed = vec![false; code.len()];
    let mut passed = Vec::new();
    for (number, guard) in standing.iter().enumerate() {
        let block = block_of(guard.start);
        let read = entry[block].clone().is_some_and(|mut state| {
            for group in per_block[block]
                .iter()
                .take_while(|group| group.end < guard.start)
            {
                step(&mut state, group);
            }
            get(&state, number)
        });
        let proven = read
            || guard.need.is_none()
                && sites
                    .get_or_insert_with(|| Sites::analyze(code, heap, exported, extern_inputs))
                    .as_ref()
                    .is_some_and(|sites| {
                        presence
                            .get_or_insert_with(|| {
                                Presence::new(code, heap, exported, &per_block, &constants)
                            })
                            .holds_reference(
                                &Env {
                                    flow: &graph,
                                    sites,
                                },
                                guard.array,
                                block,
                                guard.start,
                            )
                    });
        if proven {
            passed.push(guard.present);
            for range in &guard.tests {
                removed[range.clone()].fill(true);
            }
        }
    }
    let mut at = removed.into_iter();
    code.retain(|_| !at.next().unwrap_or(false));
    passed
}
