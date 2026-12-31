//! The rule that reads the solved states of `states`: it decides a comparison the state decides,
//! cancels `a - (a - b)`, narrows a Double back to the integer it was widened from, turns the
//! `Truncate` of a whole Double into a copy and a Double comparison of two widened Int32 cells
//! into the Int32 comparison.
use super::states::{Context, find, solve};
use super::{Parts, Unit};
use crate::{HashMap, Instruction, SlotId};
use typeudon_externs::KnownExtern;

/// A test that an earlier test on every path to it already decides, when its result is read only
/// by its own branch, becomes a jump to the side it takes, or nothing when it falls through.
/// A subtraction `a - x` of a known `x = a - b` becomes a copy of `b`: the difference of an Int32
/// and its own difference from another wraps back to that other value. A narrowing of a Double
/// that was widened from an integer cell, with neither written since, becomes a copy of that
/// integer (a byte narrowed to Int32 becomes the conversion of the byte). Returns whether the code
/// changed.
pub fn implied(unit: &mut Unit) -> bool {
    let code = unit.code();
    let mut pushes = HashMap::<SlotId, usize>::default();
    for instruction in code {
        if let Instruction::Push(slot) = instruction {
            *pushes.entry(*slot).or_default() += 1;
        }
    }
    let heap = unit.heap();
    let exported = unit.exported();
    let tested_once = |slot: SlotId| {
        pushes.get(&slot) == Some(&2) && !exported.contains(heap[slot.0].symbol.as_str())
    };
    let context = Context {
        extern_inputs: unit.extern_inputs(),
        tested_once: &tested_once,
        invariants: None,
        heap,
    };
    let graph = unit.graph(false);
    let solved = solve(code, &graph, &context);
    let found = find(code, &graph, solved, &context);
    if found.decided.is_empty()
        && found.folded.is_empty()
        && found.narrowed.is_empty()
        && found.truncated.is_empty()
        && found.retyped.is_empty()
    {
        return false;
    }
    // Each edit: (index of the first replaced instruction, how many, what replaces them).
    let mut edits: Vec<(usize, usize, Vec<Instruction>)> = found
        .decided
        .into_iter()
        .map(|decided| {
            (
                decided.start,
                6,
                decided.jump.map(Instruction::Jump).into_iter().collect(),
            )
        })
        .collect();
    edits.extend(found.folded.into_iter().map(|folded| {
        (
            folded.start,
            4,
            vec![
                Instruction::Push(folded.source),
                Instruction::Push(folded.result),
                Instruction::Copy,
            ],
        )
    }));
    edits.sort_by_key(|edit| edit.0);
    let Parts { code, .. } = unit.edit();
    // Why first and in place: a narrowing becomes a copy or a conversion of the integer cell, which
    // keeps the length of the code, so no index of another edit moves.
    for narrowed in &found.narrowed {
        code[narrowed.at - 2] = Instruction::Push(narrowed.source);
        code[narrowed.at] = if narrowed.from_byte {
            Instruction::Extern(KnownExtern::ByteToInt.signature().into(), 2)
        } else {
            Instruction::Copy
        };
    }
    for truncated in &found.truncated {
        code[truncated.at] = Instruction::Copy;
    }
    for retyped in found.retyped {
        code[retyped.at - 3] = Instruction::Push(retyped.left);
        code[retyped.at - 2] = Instruction::Push(retyped.right);
        code[retyped.at] = Instruction::Extern(retyped.signature.into(), 3);
    }
    if edits.is_empty() {
        return true;
    }
    let mut result = Vec::with_capacity(code.len());
    let mut edits = edits.into_iter().peekable();
    for (index, instruction) in code.drain(..).enumerate() {
        match edits.peek() {
            Some((start, length, replacement)) if (*start..*start + *length).contains(&index) => {
                if index == *start + *length - 1 {
                    result.extend(replacement.iter().cloned());
                    edits.next();
                }
            }
            _ => result.push(instruction),
        }
    }
    *code = result;
    true
}
