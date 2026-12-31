use super::*;
use crate::flow::accesses;

/// COPY transfers a value, not its heap-cell address. A private cell used only
/// this way cannot be overwritten by an extern or an emitted reentrant body.
pub fn copy_sources(code: &[Instruction], protected: &HashSet<SlotId>) -> HashSet<SlotId> {
    let mut occurrences = HashMap::<SlotId, usize>::default();
    let mut sources = HashMap::<SlotId, usize>::default();
    for instruction in code {
        if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction {
            *occurrences.entry(*slot).or_default() += 1;
        }
    }
    for access in accesses(code, 0..code.len(), &HashMap::default()) {
        if code[access.end] == Instruction::Copy {
            for (source, destination) in access.reads().zip(access.writes()) {
                if source != destination {
                    *sources.entry(source).or_default() += 1;
                }
            }
        }
    }
    sources
        .into_iter()
        .filter_map(|(slot, count)| {
            (occurrences.get(&slot) == Some(&count) && !protected.contains(&slot)).then_some(slot)
        })
        .collect()
}
