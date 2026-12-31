use super::*;
use crate::flow::{StackEffect, outside_labels, stack_effect};

/// Moves blocks the emitter marked as out-of-range handling to the end of the code. Unlike a
/// terminal failure block, such a block can rejoin the main path: when it does, the jump back to
/// that path moves with it. Blocks entered from outside the code, address-taken labels and a
/// marked block a main-path block falls through into stay in place.
pub fn place_out_of_range_blocks(
    code: &mut Vec<Instruction>,
    relocations: &[LabelAddress],
    entries: &[LabelId],
    out_of_range: &HashSet<LabelId>,
) {
    if out_of_range.is_empty()
        || code.is_empty()
        || !closed_stack_boundaries(code)
        || !code.last().is_some_and(terminal)
    {
        return;
    }
    let protected = outside_labels(relocations, entries);
    // Blocks start at the first instruction and at every label run. A run of labels stays one
    // block so moving a label never separates it from the code it names.
    let mut starts = vec![0usize];
    for index in 1..code.len() {
        let label = match &code[index] {
            Instruction::Label(_) => true,
            Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::JumpIndirect(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => false,
        };
        let previous = match &code[index - 1] {
            Instruction::Label(_) => true,
            Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::JumpIndirect(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => false,
        };
        if label && !previous {
            starts.push(index);
        }
    }
    let blocks = starts.len();
    let mut ends = Vec::with_capacity(blocks);
    for block in 0..blocks {
        ends.push(if block + 1 < blocks {
            starts[block + 1]
        } else {
            code.len()
        });
    }
    let mut label_block = HashMap::default();
    let mut first_label = vec![None; blocks];
    for block in 0..blocks {
        for instruction in &code[starts[block]..ends[block]] {
            match instruction {
                Instruction::Label(label) => {
                    label_block.insert(*label, block);
                    if first_label[block].is_none() {
                        first_label[block] = Some(*label);
                    }
                }
                Instruction::Push(_)
                | Instruction::Copy
                | Instruction::Extern(..)
                | Instruction::Jump(_)
                | Instruction::JumpIfFalse(_)
                | Instruction::JumpIndirect(_)
                | Instruction::Return
                | Instruction::SaveFrame(_)
                | Instruction::RestoreFrame(_) => break,
            }
        }
    }
    let mut protected_block = vec![false; blocks];
    protected_block[0] = true;
    for label in &protected {
        if let Some(&block) = label_block.get(label) {
            protected_block[block] = true;
        }
    }
    let mut fallthrough_predecessor = vec![false; blocks];
    for block in 1..blocks {
        let last = &code[ends[block - 1] - 1];
        fallthrough_predecessor[block] = !terminal(last);
    }
    let mut seeds = vec![false; blocks];
    for label in out_of_range {
        if let Some(&block) = label_block.get(label)
            && !protected_block[block]
            && !fallthrough_predecessor[block]
        {
            seeds[block] = true;
        }
    }
    if !seeds.iter().any(|seed| *seed) {
        return;
    }
    let mut successors = vec![Vec::new(); blocks];
    let mut predecessors = vec![Vec::new(); blocks];
    let mut edge = |from: usize, to: usize| {
        if from != to {
            successors[from].push(to);
            predecessors[to].push(from);
        }
    };
    for block in 0..blocks {
        for instruction in &code[starts[block]..ends[block]] {
            match instruction {
                Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                    if let Some(&target) = label_block.get(label) {
                        edge(block, target);
                    }
                }
                Instruction::Push(_)
                | Instruction::Label(_)
                | Instruction::Copy
                | Instruction::Extern(..)
                | Instruction::JumpIndirect(_)
                | Instruction::Return
                | Instruction::SaveFrame(_)
                | Instruction::RestoreFrame(_) => {}
            }
        }
        if block + 1 < blocks && !terminal(&code[ends[block] - 1]) {
            edge(block, block + 1);
        }
    }
    // The region reachable from the marked blocks without passing a protected block. A block
    // reached from a path outside the region is a join of the main path and stays in place.
    let mut cold = vec![false; blocks];
    let mut pending: Vec<usize> = (0..blocks).filter(|block| seeds[*block]).collect();
    while let Some(block) = pending.pop() {
        if cold[block] {
            continue;
        }
        cold[block] = true;
        for &target in &successors[block] {
            if !cold[target] {
                pending.push(target);
            }
        }
    }
    let mut outside = vec![0usize; blocks];
    for block in 0..blocks {
        if cold[block] && !seeds[block] {
            outside[block] = predecessors[block]
                .iter()
                .filter(|predecessor| !cold[**predecessor])
                .count();
        }
    }
    let mut pending: Vec<usize> = (0..blocks)
        .filter(|block| {
            cold[*block] && !seeds[*block] && (protected_block[*block] || outside[*block] != 0)
        })
        .collect();
    while let Some(block) = pending.pop() {
        if !cold[block] || seeds[block] {
            continue;
        }
        cold[block] = false;
        for &target in &successors[block] {
            if cold[target] && !seeds[target] {
                outside[target] += 1;
                if outside[target] == 1 {
                    pending.push(target);
                }
            }
        }
    }
    if !cold.iter().any(|block| *block) {
        return;
    }
    let joins = |block: usize| {
        !terminal(&code[ends[block] - 1])
            && block + 1 < blocks
            && !cold[block + 1]
            && first_label[block + 1].is_some()
    };
    let hot_len: usize = (0..blocks)
        .filter(|&block| !cold[block])
        .map(|block| ends[block] - starts[block])
        .sum();
    let moved_len: usize = (0..blocks)
        .filter(|&block| cold[block])
        .map(|block| ends[block] - starts[block] + usize::from(joins(block)))
        .sum();
    let mut hot = Vec::with_capacity(hot_len);
    let mut moved = Vec::with_capacity(moved_len);
    for block in 0..blocks {
        let body = &code[starts[block]..ends[block]];
        if !cold[block] {
            hot.extend_from_slice(body);
            continue;
        }
        moved.extend_from_slice(body);
        if joins(block) {
            moved.push(Instruction::Jump(
                first_label[block + 1].expect("checked join"),
            ));
        }
    }
    hot.extend(moved);
    *code = hot;
}

// Keep executable operations in their original path order. Only the address of
// a closed failure block changes; address-taken blocks remain in place.
pub fn place_terminal_blocks(
    code: &mut Vec<Instruction>,
    relocations: &[LabelAddress],
    entries: &[LabelId],
) {
    if !closed_stack_boundaries(code) || !code.last().is_some_and(terminal) {
        return;
    }
    let protected = outside_labels(relocations, entries);
    let mut placement = vec![0u8; code.len()];
    let mut moved = false;
    let mut index = 0;
    while index + 3 < code.len() {
        let success = match (&code[index], &code[index + 1], &code[index + 2]) {
            (Instruction::JumpIfFalse(f), Instruction::Jump(s), Instruction::Label(l))
                if f == l && f != s && !protected.contains(f) =>
            {
                *s
            }
            _ => {
                index += 1;
                continue;
            }
        };
        let mut end = index + 3;
        while matches!(
            code.get(end),
            Some(Instruction::Push(_) | Instruction::Copy)
        ) {
            end += 1;
        }
        if !code.get(end).is_some_and(terminal)
            || !matches!(code.get(end + 1), Some(Instruction::Label(l)) if *l == success)
        {
            index += 1;
            continue;
        }
        // The old final instruction cannot fall through into the relocated
        // block, even when it jumps backwards. Preserve the indirect slot too.
        placement[index + 1] = 1;
        placement[index + 2..=end].fill(2);
        moved = true;
        index = end + 1;
    }
    if !moved {
        return;
    }
    // Repeated Vec removals would shift the whole remaining function per block.
    let cold_len = placement
        .iter()
        .filter(|&&destination| destination == 2)
        .count();
    let hot_len = placement
        .iter()
        .filter(|&&destination| destination == 0)
        .count();
    let mut hot = Vec::with_capacity(hot_len);
    let mut cold = Vec::with_capacity(cold_len);
    for (instruction, destination) in code.drain(..).zip(placement) {
        match destination {
            0 => hot.push(instruction),
            2 => cold.push(instruction),
            _ => {}
        }
    }
    hot.extend(cold);
    *code = hot;
}

fn terminal(instruction: &Instruction) -> bool {
    matches!(
        instruction,
        Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return
    )
}

fn closed_stack_boundaries(code: &[Instruction]) -> bool {
    let mut depth = 0usize;
    for instruction in code {
        let (consumed, closes) = match stack_effect(instruction) {
            StackEffect::Push => {
                depth += 1;
                continue;
            }
            StackEffect::Consume(count) => (count, false),
            StackEffect::Transfer(count) => (count, true),
            StackEffect::Label => (0, true),
            StackEffect::UnloweredFrame => return false,
        };
        let Some(remaining) = depth.checked_sub(consumed) else {
            return false;
        };
        depth = remaining;
        if closes && depth != 0 {
            return false;
        }
    }
    depth == 0
}
