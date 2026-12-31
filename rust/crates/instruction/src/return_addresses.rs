use super::*;
use crate::flow::{accesses, written_cells};

pub fn initialize_single_call(
    code: &mut Vec<Instruction>,
    relocations: &mut Vec<LabelAddress>,
    candidates: &HashSet<SlotId>,
) {
    // Frame save/restore must already expose its operand uses before a component
    // can be closed. Keeping these operations opaque cannot establish closure.
    if code
        .iter()
        .any(|i| matches!(i, Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)))
    {
        return;
    }
    let mut labels = HashMap::<SlotId, HashSet<LabelId>>::default();
    for relocation in relocations.iter() {
        labels
            .entry(relocation.slot)
            .or_default()
            .insert(relocation.label);
    }
    let mut copies = Vec::new();
    let mut recognized = HashSet::default();
    for access in accesses(code, 0..code.len(), &HashMap::default()) {
        if code[access.end] == Instruction::Copy {
            recognized.extend(access.start..access.end);
            copies.extend(
                access
                    .reads()
                    .zip(access.writes())
                    .map(|(source, destination)| (access.start, source, destination)),
            );
        }
    }
    let mut unsafe_slots = HashSet::default();
    for (position, instruction) in code.iter().enumerate() {
        if let Instruction::Push(slot) = instruction
            && !recognized.contains(&position)
        {
            unsafe_slots.insert(*slot);
        }
    }
    // A relocation seed is usable only while its heap value is immutable.
    let written: HashSet<_> = copies
        .iter()
        .map(|(_, _, destination)| *destination)
        .collect();
    let mut edges = HashMap::<SlotId, Vec<SlotId>>::default();
    let mut incoming = HashMap::<SlotId, Vec<(usize, SlotId)>>::default();
    for (start, source, destination) in &copies {
        if candidates.contains(destination) {
            incoming
                .entry(*destination)
                .or_default()
                .push((*start, *source));
        }
        match (
            candidates.contains(source),
            candidates.contains(destination),
        ) {
            (true, true) => {
                edges.entry(*source).or_default().push(*destination);
                edges.entry(*destination).or_default().push(*source);
            }
            (true, false) => {
                unsafe_slots.insert(*source);
            }
            (false, true)
                if !labels.contains_key(source)
                    || written.contains(source)
                    || unsafe_slots.contains(source) =>
            {
                unsafe_slots.insert(*destination);
            }
            _ => {}
        }
    }
    let mut visited = HashSet::default();
    let mut removed = HashSet::default();
    let mut roots: Vec<_> = candidates.iter().copied().collect();
    roots.sort_by_key(|slot| slot.0);
    for root in roots {
        if visited.contains(&root) {
            continue;
        }
        let mut pending = vec![root];
        let mut component = HashSet::default();
        while let Some(slot) = pending.pop() {
            if !visited.insert(slot) {
                continue;
            }
            component.insert(slot);
            pending.extend(edges.get(&slot).into_iter().flatten().copied());
        }
        if component.iter().any(|slot| unsafe_slots.contains(slot)) {
            continue;
        }
        let mut seeds = HashSet::default();
        for slot in &component {
            seeds.extend(labels.get(slot).into_iter().flatten().copied());
        }
        for slot in &component {
            for (_, source) in incoming.get(slot).into_iter().flatten() {
                if !component.contains(source) {
                    seeds.extend(labels.get(source).into_iter().flatten().copied());
                }
            }
        }
        if seeds.len() != 1 {
            continue;
        }
        let label = *seeds.iter().next().unwrap();
        let mut slots: Vec<_> = component.iter().copied().collect();
        slots.sort_by_key(|slot| slot.0);
        for slot in slots {
            if !labels.contains_key(&slot) {
                relocations.push(LabelAddress { slot, label });
            }
        }
        for slot in &component {
            for (start, _) in incoming.get(slot).into_iter().flatten() {
                removed.extend(*start..*start + 3);
            }
        }
    }
    let mut index = 0;
    code.retain(|_| {
        let keep = !removed.contains(&index);
        index += 1;
        keep
    });
}

/// Replaces an indirect jump through a cell that only ever holds one return point with a jump to
/// it. The cells of a function with one caller are such constants once the call's copy is gone.
pub fn direct_single_returns(
    code: &mut [Instruction],
    relocations: &mut Vec<LabelAddress>,
    extern_inputs: &HashMap<String, usize>,
) {
    let mut labels = HashMap::<SlotId, Option<LabelId>>::default();
    for relocation in relocations.iter() {
        labels
            .entry(relocation.slot)
            .and_modify(|label| {
                if *label != Some(relocation.label) {
                    *label = None;
                }
            })
            .or_insert(Some(relocation.label));
    }
    if code.iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    }) {
        return;
    }
    let written = written_cells(code, &[], extern_inputs);
    let mut converted = HashSet::<SlotId>::default();
    for instruction in code.iter_mut() {
        if let Instruction::JumpIndirect(slot) = instruction
            && !written.contains(slot)
            && let Some(Some(label)) = labels.get(slot)
        {
            converted.insert(*slot);
            *instruction = Instruction::Jump(*label);
        }
    }
    // Why drop the relocations of a cell that nothing reads now: each names its label as a point
    // the program can be entered at, which splits the loop around a return point that is only
    // ever reached by a jump. Why only the cells converted here: the host can read the address
    // from any other.
    let mut read = HashSet::<SlotId>::default();
    for instruction in code.iter() {
        match instruction {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => {
                read.insert(*slot);
            }
            _ => {}
        }
    }
    relocations.retain(|relocation| {
        !converted.contains(&relocation.slot) || read.contains(&relocation.slot)
    });
}
