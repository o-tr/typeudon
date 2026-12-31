//! Rewrites that read the facts of `cells` and `Unit`, one function per rule.
use super::cells::{Const, constant};
use super::{Parts, Unit};
use crate::{HashMap, Instruction, SlotId};
use typeudon_externs::KnownExtern;

/// `1.0` and `+0.0`: the Double identities. `x + 0` is not one (`-0 + 0` is `+0`), nor is
/// `x - (-0)`, so the table has no row for them.
const ONE: u64 = 0x3FF0_0000_0000_0000;
const POSITIVE_ZERO: u64 = 0;

/// Which operand an operation with a neutral operand leaves unchanged.
enum Kept {
    Left,
    Right,
}

/// The operand of `signature` that its result equals, given the constants of both operands.
fn neutral(signature: &str, left: Option<Const>, right: Option<Const>) -> Option<Kept> {
    use Const::{Double, Int32};
    // A neutral value on the right keeps the left, and on the left (for commutative
    // operations) keeps the right.
    let (right_neutral, left_neutral) = match KnownExtern::of(signature) {
        Some(KnownExtern::IntAdd) | Some(KnownExtern::IntOr) | Some(KnownExtern::IntXor) => {
            (Int32(0), Some(Int32(0)))
        }
        Some(KnownExtern::IntSub)
        | Some(KnownExtern::IntShiftLeft)
        | Some(KnownExtern::IntShiftRight) => (Int32(0), None),
        Some(KnownExtern::IntMul) => (Int32(1), Some(Int32(1))),
        Some(KnownExtern::IntAnd) => (Int32(-1), Some(Int32(-1))),
        Some(KnownExtern::DoubleMul) => (Double(ONE), Some(Double(ONE))),
        Some(KnownExtern::DoubleSub) => (Double(POSITIVE_ZERO), None),
        _ => return None,
    };
    if right == Some(right_neutral) {
        Some(Kept::Left)
    } else if left_neutral.is_some() && left == left_neutral {
        Some(Kept::Right)
    } else {
        None
    }
}

/// `x + 0`, `x * 1` and the like become a copy of `x`, and a copy of a cell onto itself is
/// dropped. Returns whether any operation was replaced.
pub fn identity(unit: &mut Unit) -> bool {
    let flags = unit.constants();
    let code = unit.code();
    let heap = unit.heap();
    let value = |cell: SlotId| constant(heap, &flags, cell);
    // The operand that remains, by the position of the first push.
    let mut replaced = HashMap::<usize, (SlotId, SlotId)>::default();
    for (index, window) in code.windows(4).enumerate() {
        let [
            Instruction::Push(left),
            Instruction::Push(right),
            Instruction::Push(result),
            Instruction::Extern(signature, 3),
        ] = window
        else {
            continue;
        };
        let kept = match neutral(signature, value(*left), value(*right)) {
            Some(Kept::Left) => *left,
            Some(Kept::Right) => *right,
            None => continue,
        };
        replaced.insert(index, (kept, *result));
    }
    if replaced.is_empty() {
        return false;
    }
    let Parts { code, .. } = unit.edit();
    let mut rewritten = Vec::with_capacity(code.len());
    let mut index = 0;
    let mut old = std::mem::take(code);
    while index < old.len() {
        match replaced.get(&index) {
            Some((kept, result)) => {
                if kept != result {
                    rewritten.extend([
                        Instruction::Push(*kept),
                        Instruction::Push(*result),
                        Instruction::Copy,
                    ]);
                }
                index += 4;
            }
            None => {
                rewritten.push(std::mem::replace(&mut old[index], Instruction::Copy));
                index += 1;
            }
        }
    }
    *code = rewritten;
    true
}

/// `push flag; jump-if-false L` on a boolean constant: a `true` cell never branches, so the pair
/// is dropped; a `false` cell always does, so the pair becomes the jump. The code the jump
/// leaves unreachable is removed by the jump passes. Returns whether any branch was resolved.
pub fn branch_on_constant(unit: &mut Unit) -> bool {
    let flags = unit.constants();
    let code = unit.code();
    let heap = unit.heap();
    // The position of each resolved pair, and whether its flag is true.
    let mut resolved = HashMap::<usize, bool>::default();
    for (position, window) in code.windows(2).enumerate() {
        if let [Instruction::Push(slot), Instruction::JumpIfFalse(_)] = window
            && let Some(Const::Boolean(value)) = constant(heap, &flags, *slot)
        {
            resolved.insert(position, value);
        }
    }
    if resolved.is_empty() {
        return false;
    }
    let Parts { code, .. } = unit.edit();
    let old = std::mem::take(code);
    let mut rewritten = Vec::with_capacity(old.len());
    let mut position = 0;
    while position < old.len() {
        if let Some(value) = resolved.get(&position) {
            if !value && let Instruction::JumpIfFalse(target) = &old[position + 1] {
                rewritten.push(Instruction::Jump(*target));
            }
            position += 2;
        } else {
            rewritten.push(old[position].clone());
            position += 1;
        }
    }
    *code = rewritten;
    true
}
