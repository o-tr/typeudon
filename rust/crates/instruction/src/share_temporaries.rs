use super::facts::effect;
use super::*;
use crate::flow::accesses;
use std::{cmp::Reverse, collections::BinaryHeap};
use typeudon_externs::{Ty, entry};

struct Lifetime {
    block: usize,
    first: usize,
    last: usize,
    /// Set when the first access reads the slot or the slot is used outside one straight run.
    shared: bool,
}

/// A slot that is written before it is read inside a single straight-line run of code holds no
/// value outside it. Such slots of one type whose runs of instructions do not overlap can use
/// the same cell, except for addresses already pushed across a call into project code.
/// Returns the cells no instruction refers to any more.
pub fn share_temporaries(
    code: &mut [Instruction],
    heap: &[HeapSlot],
    relocations: &[LabelAddress],
    extern_inputs: &HashMap<String, usize>,
) -> HashSet<SlotId> {
    share(
        code,
        heap,
        relocations,
        extern_inputs,
        &HashSet::default(),
        false,
    )
    .into_keys()
    .collect()
}

pub fn share_before_frames(
    code: &mut [Instruction],
    heap: &[HeapSlot],
    relocations: &[LabelAddress],
    extern_inputs: &HashMap<String, usize>,
    protected: &HashSet<SlotId>,
) -> HashMap<SlotId, SlotId> {
    share(code, heap, relocations, extern_inputs, protected, true)
}

fn share(
    code: &mut [Instruction],
    heap: &[HeapSlot],
    relocations: &[LabelAddress],
    extern_inputs: &HashMap<String, usize>,
    protected: &HashSet<SlotId>,
    frames: bool,
) -> HashMap<SlotId, SlotId> {
    // How many of the instructions end a basic block for a lifetime, and whether any saves or
    // restores a frame.
    let boundaries = |part: &[Instruction]| {
        let (mut blocks, mut framed) = (0, false);
        for instruction in part {
            match instruction {
                Instruction::Label(_) | Instruction::Jump(_) | Instruction::Return => blocks += 1,
                Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => {
                    blocks += 1;
                    framed = true;
                }
                Instruction::Push(_)
                | Instruction::Copy
                | Instruction::Extern(..)
                | Instruction::JumpIfFalse(_)
                | Instruction::JumpIndirect(_) => {}
            }
        }
        (blocks, framed)
    };
    if !frames && boundaries(code).1 {
        return HashMap::default();
    }
    let mut lifetimes = HashMap::<SlotId, Lifetime>::default();
    let mut opaque: HashSet<SlotId> = relocations.iter().map(|r| r.slot).collect();
    let mut block = 0;
    let mut time = 0;
    let mut seen = 0;
    let mut access = |slot: SlotId, write: bool, block: usize, time: usize| {
        let entry = lifetimes.entry(slot).or_insert(Lifetime {
            block,
            first: time,
            last: time,
            shared: !write,
        });
        entry.shared |= entry.block != block;
        entry.last = time;
    };
    for group in accesses(code, 0..code.len(), extern_inputs) {
        block += boundaries(&code[seen..group.end]).0;
        seen = group.end + 1;
        let instruction = &code[group.end];
        time += 1;
        if !group.known {
            opaque.extend(group.cells());
        }
        for slot in group.reads() {
            access(slot, false, block, time);
        }
        if matches!(instruction, Instruction::Extern(signature, _) if !effect(signature).cannot_run_project_code())
        {
            // Inputs are taken before the call and results become available after it.
            // A value accessed on both sides must not participate in sharing.
            block += 1;
        }
        // Recorded operand counts remain authoritative for liveness. The ABI's
        // result describes only the final result operand, not a Ref output.
        let result = match instruction {
            Instruction::Extern(signature, _) => {
                entry(signature).and_then(|row| row.id.value_result())
            }
            _ => None,
        };
        let outputs = group.writes();
        let count = group.writes().count();
        for (index, slot) in outputs.enumerate() {
            access(slot, true, block, time);
            // A boxed result may retype a non-Object cell. Neither an unregistered
            // result nor a Ref write has a result identity that rules out retyping.
            if matches!(instruction, Instruction::Extern(..))
                && (index + 1 != count
                    || result
                        .is_none_or(|ty| ty == Ty::Object && heap[slot.0].ty != SlotType::OBJECT))
            {
                opaque.insert(slot);
            }
        }
        match instruction {
            Instruction::JumpIfFalse(_) | Instruction::JumpIndirect(_) => block += 1,
            Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Jump(_)
            | Instruction::Label(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => {}
        }
    }
    let mut candidates: Vec<(SlotId, usize, usize)> = lifetimes
        .iter()
        .filter(|(slot, life)| {
            let cell = &heap[slot.0];
            !life.shared
                && !opaque.contains(slot)
                && !protected.contains(slot)
                && cell.kind == SlotKind::Internal
        })
        .map(|(slot, life)| (*slot, life.first, life.last))
        .collect();
    candidates.sort_unstable_by_key(|(slot, first, _)| (*first, slot.0));
    let mut redirect = HashMap::<SlotId, SlotId>::default();
    let mut busy = HashMap::<&SlotType, BinaryHeap<Reverse<(usize, usize)>>>::default();
    for (slot, first, last) in candidates {
        let pool = busy.entry(&heap[slot.0].ty).or_default();
        let cell = match pool.peek() {
            Some(Reverse((until, cell))) if *until < first => {
                let cell = SlotId(*cell);
                pool.pop();
                redirect.insert(slot, cell);
                cell
            }
            _ => slot,
        };
        pool.push(Reverse((last, cell.0)));
    }
    for instruction in code.iter_mut() {
        if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction
            && let Some(cell) = redirect.get(slot)
        {
            *slot = *cell;
        }
    }
    redirect
}
