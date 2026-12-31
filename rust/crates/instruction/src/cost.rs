//! Counts the instructions of a straight-line sequence, to choose between two run-time shapes.
//!
//! Every instruction counts as one and a label as none; an extern call is the one `EXTERN`
//! instruction plus the PUSHes that feed it. Why not weights per kind of instruction: the shapes a
//! run-time choice compares are close enough that the choice would only follow whatever weights
//! were picked, and no weight can be justified without timing data this project does not keep.
use super::*;

/// The number of instructions in one pass through `code`, which must be straight-line: a
/// `JumpIfFalse` counts once whichever way it goes. `None` for an instruction that is not counted
/// (a frame operation or a return, which the lowering has not expanded yet).
pub fn sequence_cost(code: &[Instruction]) -> Option<u32> {
    let mut total = 0;
    for instruction in code {
        total += match instruction {
            Instruction::Label(_) => 0,
            Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::JumpIndirect(_) => 1,
            Instruction::Return | Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => {
                return None;
            }
        };
    }
    Some(total)
}
