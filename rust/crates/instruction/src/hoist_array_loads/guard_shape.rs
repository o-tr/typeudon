//! The emitted hoisted-array guard layout and its later recognition.
//! A guard may have been changed by another round or by forwarding. Only a
//! complete recognized test can be treated as part of the guard.
use super::super::*;
use std::ops::Range;
use typeudon_externs::KnownExtern;

/// The reference test and its two jumps, excluding the label of presence.
pub(super) const HEAD: usize = 7;
pub(super) const REFERENCE_EXTERN_OFFSET: usize = 3;
pub(super) const LOAD_WIDTH: usize = 4;
pub(super) const LENGTH_TEST: usize = 9;

#[derive(Clone, Copy)]
pub(super) struct Guard {
    pub(super) array: SlotId,
    pub(super) null: SlotId,
    pub(super) present: LabelId,
    pub(super) skip: LabelId,
}

impl Guard {
    pub(super) fn emit_head(self, code: &mut Vec<Instruction>, flag: SlotId) {
        code.extend([
            Instruction::Push(self.array),
            Instruction::Push(self.null),
            Instruction::Push(flag),
            Instruction::Extern(KnownExtern::ReferenceEquals.signature().into(), 3),
            Instruction::Push(flag),
            Instruction::JumpIfFalse(self.present),
            Instruction::Jump(self.skip),
            Instruction::Label(self.present),
        ]);
    }

    pub(super) fn emit_length(
        self,
        code: &mut Vec<Instruction>,
        index: SlotId,
        length: SlotId,
        flag: SlotId,
    ) {
        code.extend([
            Instruction::Push(self.array),
            Instruction::Push(length),
            Instruction::Extern(KnownExtern::ObjectLength.signature().into(), 2),
            Instruction::Push(index),
            Instruction::Push(length),
            Instruction::Push(flag),
            Instruction::Extern(KnownExtern::IntLess.signature().into(), 3),
            Instruction::Push(flag),
            Instruction::JumpIfFalse(self.skip),
        ]);
    }
}

/// Recognize every operand, the result's use, both jumps, and the present label.
pub(super) fn head_at(code: &[Instruction], start: usize) -> Option<Guard> {
    use Instruction::*;
    let [
        Push(array),
        Push(null),
        Push(flag),
        Extern(signature, 3),
        Push(tested),
        JumpIfFalse(present),
        Jump(skip),
        Label(label),
    ] = code.get(start..start.checked_add(HEAD + 1)?)?
    else {
        return None;
    };
    if flag != tested
        || present != label
        || present == skip
        || signature.as_str() != KnownExtern::ReferenceEquals.signature()
    {
        return None;
    }
    Some(Guard {
        array: *array,
        null: *null,
        present: *present,
        skip: *skip,
    })
}

/// A length comparison must read the very length just written, compare the
/// index against it, and branch using the comparison result, to this guard's skip.
pub(super) fn length_index(tail: &[Instruction], guard: Guard) -> Option<SlotId> {
    use Instruction::*;
    let [
        Push(array),
        Push(length),
        Extern(measure, 2),
        Push(index),
        Push(tested_length),
        Push(flag),
        Extern(compare, 3),
        Push(tested_flag),
        JumpIfFalse(skip),
    ] = tail.get(..LENGTH_TEST)?
    else {
        return None;
    };
    (array == &guard.array
        && length == tested_length
        && flag == tested_flag
        && skip == &guard.skip
        && measure.as_str() == KnownExtern::ObjectLength.signature()
        && compare.as_str() == KnownExtern::IntLess.signature())
    .then_some(*index)
}

pub(super) fn load_operands(tail: &[Instruction], array: SlotId) -> Option<(SlotId, SlotId)> {
    use Instruction::*;
    let [
        Push(receiver),
        Push(index),
        Push(result),
        Extern(signature, 3),
    ] = tail.get(..LOAD_WIDTH)?
    else {
        return None;
    };
    (*receiver == array && signature.as_str() == KnownExtern::ObjectGet.signature())
        .then_some((*index, *result))
}

/// One currently recognized head and the bounded region of its body. The array
/// is the actual forwarded receiver, not necessarily the one it was emitted for.
pub(super) struct Region {
    pub(super) head: Guard,
    pub(super) start: usize,
    pub(super) present: usize,
    pub(super) skip: usize,
}

pub(super) struct Index {
    positions: HashMap<LabelId, usize>,
    jumps: HashMap<LabelId, usize>,
}

impl Index {
    pub(super) fn new(code: &[Instruction]) -> Self {
        let mut positions = HashMap::default();
        let mut jumps = HashMap::default();
        for (at, instruction) in code.iter().enumerate() {
            match instruction {
                Instruction::Label(label) => {
                    positions.insert(*label, at);
                }
                Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                    *jumps.entry(*label).or_default() += 1;
                }
                Instruction::Push(_)
                | Instruction::Copy
                | Instruction::Extern(..)
                | Instruction::JumpIndirect(_)
                | Instruction::Return
                | Instruction::SaveFrame(_)
                | Instruction::RestoreFrame(_) => {}
            }
        }
        Self { positions, jumps }
    }

    pub(super) fn present(&self, guard: Guard) -> Option<usize> {
        self.positions.get(&guard.present).copied()
    }

    pub(super) fn region(&self, code: &[Instruction], guard: Guard) -> Option<Region> {
        let present = self.present(guard)?;
        let skip = *self.positions.get(&guard.skip)?;
        let start = present.checked_sub(HEAD)?;
        let head = head_at(code, start)?;
        // Before cell sharing, the newly emitted never-written null cell is
        // still the same operand even when forwarding renamed the receiver.
        // Final deletion instead recognizes the already marked head as it stands.
        if head.present != guard.present
            || head.skip != guard.skip
            || head.null != guard.null
            || skip <= present
        {
            return None;
        }
        Some(Region {
            head,
            start,
            present,
            skip,
        })
    }

    /// Every direct entry into the labels must be the guard's own head or a
    /// recognized length test. Callers deleting labels also check outside_labels.
    pub(super) fn closed_guard(
        &self,
        guard: Guard,
        length_tests: usize,
        outside: &HashSet<LabelId>,
    ) -> bool {
        !outside.contains(&guard.present)
            && !outside.contains(&guard.skip)
            && self.only_guard_jumps(guard, length_tests)
    }

    pub(super) fn only_guard_jumps(&self, guard: Guard, length_tests: usize) -> bool {
        self.jumps.get(&guard.present) == Some(&1)
            && length_tests
                .checked_add(1)
                .is_some_and(|count| self.jumps.get(&guard.skip) == Some(&count))
    }
}

pub(super) struct Length {
    pub(super) range: Range<usize>,
    pub(super) index: SlotId,
}

/// Later passes may replace the loads with other code. Every branch to the
/// skip still has to be a complete length test inside the body. This does not
/// infer a length from the shape of arbitrary other instructions.
pub(super) fn length_tests(code: &[Instruction], region: &Region) -> Option<Vec<Length>> {
    let body = code.get(region.present + 1..region.skip)?;
    let mut tests = Vec::new();
    for (offset, instruction) in body.iter().enumerate() {
        match instruction {
            Instruction::JumpIfFalse(skip) if *skip == region.head.skip => {
                let start = offset.checked_sub(LENGTH_TEST - 1)?;
                let index = length_index(&body[start..=offset], region.head)?;
                let begin = region.present + 1 + start;
                tests.push(Length {
                    range: begin..begin + LENGTH_TEST,
                    index,
                });
            }
            Instruction::Jump(skip) if *skip == region.head.skip => return None,
            Instruction::Label(_)
            | Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::JumpIndirect(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => {}
        }
    }
    Some(tests)
}
