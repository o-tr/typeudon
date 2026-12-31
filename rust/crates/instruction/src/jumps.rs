use super::*;
use crate::flow::outside_labels;

pub fn thread(code: &mut [Instruction]) {
    thread_within(code, &[], &HashSet::default());
}

/// `thread` for code that is still to be cut into slices: `zone` gives, for each instruction, the
/// sliced function it lies in (zero outside them all), and a jump is only aimed at a point of
/// its own zone, and never past a `pinned` label.
///
/// Why the zones: the cut reads a jump that leaves a sliced function as a call or as a
/// suspension, by where the jump is and where it goes, so a jump from another place that
/// skipped ahead to the same target would be one more call or suspension it does not know.
/// Why the pinned labels: they are where the passes drop what they know, and a jump that skipped
/// one would carry it past.
pub fn thread_within(code: &mut [Instruction], zone: &[u32], pinned: &HashSet<LabelId>) {
    let zone_of = |index: usize| zone.get(index).copied().unwrap_or(0);
    let mut targets = HashMap::default();
    // The instructions a pinned label stands in front of, alone or among other labels.
    let mut behind_pin = HashSet::default();
    let mut next = code.len();
    for (index, instruction) in code.iter().enumerate().rev() {
        if let Instruction::Label(label) = instruction {
            targets.insert(*label, next);
            if pinned.contains(label) {
                behind_pin.insert(next);
            }
        } else {
            next = index;
        }
    }
    let mut replacements = Vec::new();
    for (index, instruction) in code.iter().enumerate() {
        let (mut label, conditional) = match instruction {
            Instruction::Jump(label) => (*label, false),
            Instruction::JumpIfFalse(label) => (*label, true),
            _ => continue,
        };
        let mut visited = HashSet::default();
        while visited.insert(label) {
            let at = targets[&label];
            let near = zone_of(at) == zone_of(index) && !behind_pin.contains(&at);
            let replacement = match code.get(at) {
                Some(Instruction::Jump(target))
                    if near && zone_of(targets[target]) == zone_of(index) =>
                {
                    label = *target;
                    continue;
                }
                Some(Instruction::Return) if !conditional && near => Instruction::Return,
                Some(Instruction::JumpIndirect(slot)) if !conditional && near => {
                    Instruction::JumpIndirect(*slot)
                }
                _ if conditional => Instruction::JumpIfFalse(label),
                _ => Instruction::Jump(label),
            };
            replacements.push((index, replacement));
            break;
        }
    }
    // Labels remain addressable by relocations and indirect calls. Removing them
    // here would require updating more than the direct branches we inspect.
    for (index, replacement) in replacements {
        code[index] = replacement;
    }
}

/// Removes conditional branches on a reference comparison that decide nothing: one to the
/// instruction that follows it, or one followed by a jump there. The result is then not read by
/// the branch, so the comparison can go (`unread_stores`). Why only comparisons: other empty
/// branches free nothing, and removing them moves blocks.
pub fn eliminate_empty_branches(code: &mut Vec<Instruction>) {
    // The instruction each label stands for: several labels may name one.
    let mut targets = HashMap::default();
    let mut next = code.len();
    for (index, instruction) in code.iter().enumerate().rev() {
        if let Instruction::Label(label) = instruction {
            targets.insert(*label, next);
        } else {
            next = index;
        }
    }
    let mut removed = vec![false; code.len()];
    let mut following = code.len();
    for index in (1..code.len()).rev() {
        if index >= 3
            && let (
                Instruction::Push(result),
                Instruction::Extern(signature, 3),
                Instruction::Push(condition),
                Instruction::JumpIfFalse(target),
            ) = (
                &code[index - 3],
                &code[index - 2],
                &code[index - 1],
                &code[index],
            )
            && result == condition
            && crate::unread_stores::removable(signature)
            && let Some(&target) = targets.get(target)
        {
            let empty = target == following
                || matches!(
                    code.get(following),
                    Some(Instruction::Jump(label)) if targets.get(label) == Some(&target)
                );
            if empty {
                removed[index - 1] = true;
                removed[index] = true;
            }
        }
        if !matches!(code[index], Instruction::Label(_)) {
            following = index;
        }
    }
    let mut removed = removed.into_iter();
    code.retain(|_| !removed.next().unwrap_or(false));
}

/// Places a block that one jump alone enters where that jump is, so the code before the jump and
/// the block form one straight line for the passes that only look along one.
///
/// A block is the code from a run of labels to the next label. It moves when its labels are named
/// by exactly one unconditional jump and by no relocation or entry, and nothing falls into it. A
/// moved block that falls off its end jumps to the block it fell into, which keeps its labels since
/// it is entered by that fall. Each block is placed once, in one pass.
pub fn straighten(
    code: &mut Vec<Instruction>,
    relocations: &[LabelAddress],
    entries: &[LabelId],
    boundaries: &HashSet<LabelId>,
) {
    // Block starts: index 0 and each label that does not follow another label.
    let mut starts = vec![0];
    for index in 1..code.len() {
        if matches!(code[index], Instruction::Label(_))
            && !matches!(code[index - 1], Instruction::Label(_))
        {
            starts.push(index);
        }
    }
    let ends: Vec<usize> = starts.iter().skip(1).copied().chain([code.len()]).collect();
    let mut block_of = HashMap::<LabelId, usize>::default();
    for (block, &start) in starts.iter().enumerate() {
        for instruction in &code[start..ends[block]] {
            match instruction {
                Instruction::Label(label) => {
                    block_of.insert(*label, block);
                }
                _ => break,
            }
        }
    }
    // The stretch of code between two boundary labels each block lies in.
    let mut stretch = Vec::with_capacity(starts.len());
    let mut current = 0usize;
    for (block, &start) in starts.iter().enumerate() {
        let bounded = code[start..ends[block]]
            .iter()
            .take_while(|instruction| matches!(instruction, Instruction::Label(_)))
            .any(|instruction| matches!(instruction, Instruction::Label(label) if boundaries.contains(label)));
        current += usize::from(bounded);
        stretch.push(current);
    }
    let mut references = HashMap::<usize, usize>::default();
    for label in outside_labels(relocations, entries) {
        if let Some(block) = block_of.get(&label) {
            *references.entry(*block).or_default() += 2;
        }
    }
    // Only a jump that ends its block can be replaced by its target: one followed by code that
    // never runs leaves that code behind it, and placement follows only the last instruction.
    let mut ending = vec![false; code.len()];
    for &end in &ends {
        if end > 0 {
            ending[end - 1] = true;
        }
    }
    for (index, instruction) in code.iter().enumerate() {
        match instruction {
            Instruction::Jump(label) if ending[index] => {
                let from = starts.partition_point(|&start| start <= index) - 1;
                // A block stays on its side of every boundary, so only a jump of its own stretch
                // can take it.
                let weight = if stretch[from] == stretch[block_of[label]] {
                    1
                } else {
                    2
                };
                *references.entry(block_of[label]).or_default() += weight;
            }
            Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                *references.entry(block_of[label]).or_default() += 2;
            }
            _ => {}
        }
    }
    let terminal = |instruction: Option<&Instruction>| {
        matches!(
            instruction,
            Some(Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return)
        )
    };
    let movable: Vec<bool> = (0..starts.len())
        .map(|block| {
            block > 0
                && references.get(&block) == Some(&1)
                && terminal(code[..starts[block]].last())
        })
        .collect();
    let mut placed = vec![false; starts.len()];
    let mut result = Vec::with_capacity(code.len());
    for first in 0..starts.len() {
        if placed[first] || movable[first] {
            continue;
        }
        let mut block = first;
        let mut keep_labels = true;
        loop {
            placed[block] = true;
            let body = &code[starts[block]..ends[block]];
            let body = if keep_labels {
                body
            } else {
                let labels = body
                    .iter()
                    .take_while(|instruction| matches!(instruction, Instruction::Label(_)))
                    .count();
                &body[labels..]
            };
            if let Some((Instruction::Jump(label), rest)) = body.split_last()
                && movable[block_of[label]]
                && !placed[block_of[label]]
            {
                result.extend_from_slice(rest);
                block = block_of[label];
                keep_labels = false;
                continue;
            }
            result.extend_from_slice(body);
            if !keep_labels
                && !terminal(body.last())
                && let Some(Instruction::Label(next)) = code.get(ends[block])
            {
                result.push(Instruction::Jump(*next));
            }
            break;
        }
    }
    *code = result;
}

/// Frame return cells are allocated privately by the emitter; arbitrary indirect PCs
/// cannot be accounted for by label references and leave this optional pass disabled.
pub fn eliminate_unaddressed_tails(
    code: &mut Vec<Instruction>,
    relocations: &mut Vec<LabelAddress>,
    entries: &[LabelId],
    frame_returns: &HashSet<SlotId>,
) {
    if code.iter().any(|instruction| match instruction {
        Instruction::JumpIndirect(slot) => !frame_returns.contains(slot),
        Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => true,
        _ => false,
    }) {
        return;
    }
    // Not label and tail removal repeated until nothing changes: a chain of dead blocks, each
    // named only by the next, would take one rescan of the whole program per block.
    let mut starts: HashMap<LabelId, usize> = HashMap::default();
    for (index, instruction) in code.iter().enumerate() {
        if let Instruction::Label(label) = instruction {
            starts.insert(*label, index);
        }
    }
    let mut reachable = vec![false; code.len()];
    // Why a return constant names its label only once reachable code reads it: a return point
    // whose address is copied only by dead code (an out-of-line copy of an inlined function)
    // would otherwise keep that code alive through its own call sites. A constant is a cell that
    // the code only copies into frame return cells; why not any cell: the host can read the
    // address from the others, and a pass elsewhere can read it by a means this does not follow.
    let mut private = HashSet::<SlotId>::default();
    let mut shared = HashSet::<SlotId>::default();
    let mut operands = Vec::<SlotId>::new();
    for instruction in code.iter() {
        match instruction {
            Instruction::Push(slot) => {
                operands.push(*slot);
                continue;
            }
            Instruction::Copy => {
                if let [from, to] = operands[..] {
                    if frame_returns.contains(&to) {
                        private.insert(from);
                    } else {
                        shared.insert(from);
                    }
                    shared.insert(to);
                } else {
                    shared.extend(operands.iter().copied());
                }
            }
            _ => shared.extend(operands.iter().copied()),
        }
        operands.clear();
    }
    shared.extend(operands.iter().copied());
    let mut labels_of = HashMap::<SlotId, Vec<usize>>::default();
    let mut pending = Vec::<usize>::new();
    for relocation in relocations.iter() {
        if let Some(start) = starts.get(&relocation.label) {
            if private.contains(&relocation.slot) && !shared.contains(&relocation.slot)
                || frame_returns.contains(&relocation.slot)
            {
                labels_of.entry(relocation.slot).or_default().push(*start);
            } else {
                pending.push(*start);
            }
        }
    }
    pending.extend(
        entries
            .iter()
            .filter_map(|label| starts.get(label).copied()),
    );
    pending.push(0);
    while let Some(mut index) = pending.pop() {
        while index < code.len() && !reachable[index] {
            reachable[index] = true;
            match &code[index] {
                Instruction::Push(slot) => {
                    if let Some(labels) = labels_of.remove(slot) {
                        pending.extend(labels);
                    }
                }
                Instruction::Jump(label) => {
                    pending.push(starts[label]);
                    break;
                }
                Instruction::JumpIfFalse(label) => pending.push(starts[label]),
                Instruction::JumpIndirect(slot) => {
                    if let Some(labels) = labels_of.remove(slot) {
                        pending.extend(labels);
                    }
                    break;
                }
                Instruction::Return => break,
                _ => {}
            }
            index += 1;
        }
    }
    let mut kept = reachable.iter();
    code.retain(|_| *kept.next().unwrap_or(&false));
    let kept_labels: HashSet<LabelId> = code
        .iter()
        .filter_map(|instruction| match instruction {
            Instruction::Label(label) => Some(*label),
            _ => None,
        })
        .collect();
    relocations.retain(|r| kept_labels.contains(&r.label));
    let mut referenced = outside_labels(relocations, entries);
    for instruction in code.iter() {
        if let Instruction::Jump(label) | Instruction::JumpIfFalse(label) = instruction {
            referenced.insert(*label);
        }
    }
    code.retain(|instruction| {
        !matches!(instruction, Instruction::Label(label) if !referenced.contains(label))
    });
}
