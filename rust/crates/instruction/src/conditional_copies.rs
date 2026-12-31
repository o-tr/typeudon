use super::*;
use crate::flow::outside_labels;

pub fn coalesce(
    code: &mut Vec<Instruction>,
    heap: &[HeapSlot],
    results: &HashSet<SlotId>,
    relocations: &[LabelAddress],
    entries: &[LabelId],
) {
    let mut uses = HashMap::<SlotId, usize>::default();
    let mut targets = HashMap::<LabelId, usize>::default();
    for instruction in code.iter() {
        match instruction {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => {
                *uses.entry(*slot).or_default() += 1;
            }
            Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                *targets.entry(*label).or_default() += 1;
            }
            _ => {}
        }
    }
    let addresses = outside_labels(relocations, entries);
    let mut removed = HashSet::default();
    for start in 0..code.len().saturating_sub(12) {
        let [
            Instruction::Label(yes),
            Instruction::Push(_),
            Instruction::Push(first),
            Instruction::Copy,
            Instruction::Jump(end),
            Instruction::Label(no),
            Instruction::Push(_),
            Instruction::Push(second),
            Instruction::Copy,
            Instruction::Label(join),
            Instruction::Push(source),
            Instruction::Push(destination),
            Instruction::Copy,
        ] = &code[start..start + 13]
        else {
            continue;
        };
        if first != second
            || first != source
            || end != join
            || source == destination
            || !results.contains(source)
            || uses.get(source) != Some(&3)
            || heap[source.0].ty != heap[destination.0].ty
            || targets.get(join) != Some(&1)
            || [yes, no, join]
                .iter()
                .any(|label| addresses.contains(*label))
        {
            continue;
        }
        // Only terminal literal branches qualify: no evaluation or fault may
        // occur between the redirected write and the original assignment.
        let destination = *destination;
        code[start + 2] = Instruction::Push(destination);
        code[start + 7] = Instruction::Push(destination);
        removed.extend(start + 10..start + 13);
    }
    let mut index = 0;
    code.retain(|_| {
        let keep = !removed.contains(&index);
        index += 1;
        keep
    });
}
