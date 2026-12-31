//! Writes an extern's result straight into the slot a copy would move it to.
//!
//! `EXTERN … T` followed by `PUSH T; PUSH D; COPY`, where nothing else reads `T`, becomes
//! `EXTERN … D`. The optimization is limited to signatures checked through public APIs and
//! requires the same observable result and fault behaviour as the unoptimized sequence.
//! The destination and temporary must have equal declared types.
use super::*;

/// Whether `code` saves or restores a frame, which reads and writes the frame's cells without
/// naming them.
pub fn has_frame_operations(code: &[Instruction]) -> bool {
    code.iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    })
}

pub fn coalesce(code: &mut Vec<Instruction>, heap: &[HeapSlot], relocations: &[LabelAddress]) {
    coalesce_in(code, heap, relocations, &HashSet::default(), false);
}

/// `coalesce` on one segment of a program: `exported` are the symbols other code also names, and
/// `frame_operations` says the program, not only this segment, has a frame operation.
pub fn coalesce_in(
    code: &mut Vec<Instruction>,
    heap: &[HeapSlot],
    relocations: &[LabelAddress],
    exported: &HashSet<&str>,
    frame_operations: bool,
) {
    // Why not look through a frame operation: it reads and writes the frame's cells without naming
    // them, so a read of the temporary that the scan cannot see could remain.
    if frame_operations || has_frame_operations(code) {
        return;
    }
    let mut uses = HashMap::<SlotId, usize>::default();
    for instruction in code.iter() {
        if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction {
            *uses.entry(*slot).or_default() += 1;
        }
    }
    let addresses: HashSet<SlotId> = relocations
        .iter()
        .map(|relocation| relocation.slot)
        .collect();
    let mut removed = vec![false; code.len()];
    for index in 1..code.len().saturating_sub(3) {
        let [
            Instruction::Push(result),
            Instruction::Extern(signature, _),
            Instruction::Push(source),
            Instruction::Push(destination),
            Instruction::Copy,
        ] = &code[index - 1..index + 4]
        else {
            continue;
        };
        if source != result
            || destination == result
            || !typeudon_externs::effect(signature).result_coalescible
            || uses[result] != 2
            || addresses.contains(result)
            || exported.contains(heap[result.0].symbol.as_str())
            || heap[result.0].ty != heap[destination.0].ty
        {
            continue;
        }
        code[index - 1] = Instruction::Push(*destination);
        removed[index + 1..index + 4].fill(true);
    }
    let mut index = 0;
    code.retain(|_| {
        let keep = !removed[index];
        index += 1;
        keep
    });
}
