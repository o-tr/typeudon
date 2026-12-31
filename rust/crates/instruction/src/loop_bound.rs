use super::*;
use crate::flow::accesses;
use crate::flow::{follows, outside_labels};
use typeudon_externs::KnownExtern;
use typeudon_externs::{Element, Scalar, Ty};

/// Reuse a bound only after the original first evaluation succeeds.
pub fn reuse(
    code: &mut Vec<Instruction>,
    heap: &[HeapSlot],
    owned: &HashSet<SlotId>,
    exported: &HashSet<&str>,
    inputs: &HashMap<String, usize>,
    indirect: (&[LabelAddress], &[LabelId], &HashSet<SlotId>),
    next_label: &mut usize,
) {
    let (relocations, entries, return_slots) = indirect;
    let mut labels = HashMap::default();
    for (i, op) in code.iter().enumerate() {
        if let Instruction::Label(label) = op {
            labels.insert(*label, i);
        }
    }
    let mut sources: HashMap<LabelId, Vec<usize>> = HashMap::default();
    for (i, op) in code.iter().enumerate() {
        match op {
            Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                sources.entry(*label).or_default().push(i)
            }
            _ => {}
        }
    }
    if sources.keys().any(|label| !labels.contains_key(label))
        || relocations.iter().any(|r| !labels.contains_key(&r.label))
    {
        return;
    }
    let addressed = outside_labels(relocations, entries);
    let branches = super::copies::BranchRangeIndex::new(code, &sources, &addressed, &labels);
    // Indirect addresses may flow through compiler-owned return slots.
    if !closed_indirect(code, heap, exported, relocations, return_slots) {
        return;
    }
    let first_real = code
        .iter()
        .position(|op| !matches!(op, Instruction::Label(_)));
    let bounds: Vec<usize> = (0..code.len().saturating_sub(5))
        .filter(|&i| matches!(&code[i+2], Instruction::Extern(s, 2) if s == KnownExtern::ByteLength.signature()))
        .collect();
    let barriers: Vec<usize> = code
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match op {
            Instruction::Extern(signature, _)
                if !super::facts::effect(signature).cannot_run_project_code()
                    || !inputs.contains_key(signature.as_str()) =>
            {
                Some(i)
            }
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => Some(i),
            _ => None,
        })
        .collect();
    let writes = write_index(code, inputs);
    let mut candidates = Vec::new();
    for (end, op) in code.iter().enumerate() {
        let Instruction::JumpIfFalse(header) = op else {
            continue;
        };
        let Some(&start) = labels.get(header) else {
            continue;
        };
        if start >= end || first_real.is_none_or(|position| start <= position) {
            continue;
        }
        let internal = branches.query(start + 1, end);
        let all = branches.query(start, end);
        let before_end = branches.query(start, end - 1);
        if all.addressed
            || internal.incoming_min < start
            || internal.incoming_max > end + 1
            || before_end.back_target_max > start
        {
            continue;
        }
        let first_barrier = barriers.partition_point(|p| *p < start);
        if barriers.get(first_barrier).is_some_and(|p| *p <= end) {
            continue;
        }
        let first_bound = bounds.partition_point(|p| *p < start);
        let last_bound = bounds.partition_point(|p| *p < end.saturating_sub(5));
        if first_bound == last_bound {
            continue;
        }
        let Some(bypassed) = bypassed_bounds(code, start, end, &labels) else {
            continue;
        };
        for &bound in &bounds[first_bound..last_bound] {
            if bypassed[bound - start] {
                continue;
            }
            let [
                Instruction::Push(array),
                Instruction::Push(len),
                Instruction::Extern(l, 2),
                Instruction::Push(len2),
                Instruction::Push(wide),
                Instruction::Extern(w, 2),
            ] = &code[bound..bound + 6]
            else {
                continue;
            };
            if l != KnownExtern::ByteLength.signature()
                || w != KnownExtern::ToInt64.signature()
                || len != len2
            {
                continue;
            }
            let mut slots = vec![*array, *len, *wide];
            let mut owned_results = vec![*len, *wide];
            let mut permitted_writes = vec![
                (*array, None),
                (*len, Some(bound + 2)),
                (*wide, Some(bound + 5)),
            ];
            let mut types = vec![
                SlotType::Known(Ty::Array(Element::Scalar(Scalar::Byte))),
                SlotType::INT32,
                SlotType::INT64,
            ];
            let mut length = 6;
            if bound + 10 <= end
                && let [
                    Instruction::Push(wide2),
                    Instruction::Push(index),
                    Instruction::Push(result),
                    Instruction::Extern(s, 3),
                ] = &code[bound + 6..bound + 10]
                && wide == wide2
                && s == KnownExtern::Int64Sub.signature()
            {
                slots.extend([*index, *result]);
                types.extend([SlotType::INT64, SlotType::INT64]);
                owned_results.push(*result);
                permitted_writes.extend([(*index, None), (*result, Some(bound + 9))]);
                length = 10;
            }
            if slots.iter().copied().collect::<HashSet<_>>().len() != slots.len()
                || types
                    .iter()
                    .zip(&slots)
                    .any(|(ty, slot)| heap[slot.0].ty != *ty)
                || owned_results.iter().any(|slot| {
                    !owned.contains(slot) || exported.contains(heap[slot.0].symbol.as_str())
                })
                || permitted_writes
                    .into_iter()
                    .any(|(slot, allowed)| has_other_write(&writes, slot, start, end, allowed))
            {
                continue;
            }
            candidates.push((start, end, bound, length, *header));
            // Another candidate in this loop overlaps the selected one.
            break;
        }
    }
    // Adjacent or nested rewrites need a fresh control-flow proof after a rewrite.
    // Disjoint loops can be changed from the end without invalidating positions.
    candidates.sort_by_key(|x| x.0);
    let mut chosen = Vec::new();
    let mut last_end = 0;
    for c in candidates {
        if chosen.is_empty() || c.0 > last_end {
            last_end = c.1;
            chosen.push(c);
        }
    }
    let mut entries = HashMap::default();
    let mut bounds_after = HashMap::default();
    let mut redirects = HashMap::default();
    for (start, end, bound, length, header) in chosen {
        let mut mapped = HashMap::default();
        for op in &code[start..bound + length] {
            if let Instruction::Label(label) = op {
                mapped.insert(*label, LabelId(*next_label));
                *next_label += 1;
            }
        }
        let first = mapped[&header];
        let after = LabelId(*next_label);
        *next_label += 1;
        let mut first_pass = Vec::new();
        for op in &code[start..bound + length] {
            first_pass.push(match op {
                Instruction::Label(label) => Instruction::Label(mapped[label]),
                Instruction::Jump(label) => Instruction::Jump(*mapped.get(label).unwrap_or(label)),
                Instruction::JumpIfFalse(label) => {
                    Instruction::JumpIfFalse(*mapped.get(label).unwrap_or(label))
                }
                other => other.clone(),
            });
        }
        first_pass.push(Instruction::Jump(after));
        entries.insert(start, first_pass);
        bounds_after.insert(bound, (after, length));
        redirects.insert(header, (start, end, first));
    }
    for prefix in entries.values_mut() {
        for op in prefix {
            match op {
                Instruction::Jump(target) | Instruction::JumpIfFalse(target) => {
                    if let Some((_, _, first)) = redirects.get(target) {
                        *target = *first;
                    }
                }
                _ => {}
            }
        }
    }
    let mut rewritten = Vec::with_capacity(code.len());
    let mut i = 0;
    while i < code.len() {
        if let Some(prefix) = entries.remove(&i) {
            rewritten.extend(prefix);
        }
        if let Some((after, length)) = bounds_after.get(&i) {
            rewritten.push(Instruction::Label(*after));
            i += length;
            continue;
        }
        let op = match &code[i] {
            Instruction::Jump(target) => {
                let target = redirects
                    .get(target)
                    .filter(|(start, end, _)| i < *start || i > *end)
                    .map_or(*target, |(_, _, first)| *first);
                Instruction::Jump(target)
            }
            Instruction::JumpIfFalse(target) => {
                let target = redirects
                    .get(target)
                    .filter(|(start, end, _)| i < *start || i > *end)
                    .map_or(*target, |(_, _, first)| *first);
                Instruction::JumpIfFalse(target)
            }
            other => other.clone(),
        };
        rewritten.push(op);
        i += 1;
    }
    *code = rewritten;
}

fn has_other_write(
    writes: &HashMap<SlotId, Vec<usize>>,
    slot: SlotId,
    start: usize,
    end: usize,
    allowed: Option<usize>,
) -> bool {
    let Some(positions) = writes.get(&slot) else {
        return false;
    };
    let first = positions.partition_point(|p| *p < start);
    let last = positions.partition_point(|p| *p <= end);
    match allowed {
        Some(position) => positions[first..last] != [position],
        None => first != last,
    }
}

fn write_index(
    code: &[Instruction],
    inputs: &HashMap<String, usize>,
) -> HashMap<SlotId, Vec<usize>> {
    let mut writes: HashMap<SlotId, Vec<usize>> = HashMap::default();
    for access in accesses(code, 0..code.len(), inputs) {
        for slot in access.writes() {
            writes.entry(slot).or_default().push(access.end);
        }
    }
    writes
}

fn closed_indirect(
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    relocations: &[LabelAddress],
    return_slots: &HashSet<SlotId>,
) -> bool {
    let indirect: HashSet<_> = code
        .iter()
        .filter_map(|op| match op {
            Instruction::JumpIndirect(slot) => Some(*slot),
            _ => None,
        })
        .collect();
    if indirect.is_empty() {
        return true;
    }
    if indirect.iter().any(|slot| !return_slots.contains(slot)) {
        return false;
    }
    let seeds: HashSet<_> = relocations.iter().map(|r| r.slot).collect();
    let mut recognized = HashSet::default();
    let mut copies = Vec::new();
    for access in accesses(code, 0..code.len(), &HashMap::default()) {
        if code[access.end] == Instruction::Copy {
            recognized.extend(access.start..access.end);
            copies.extend(access.reads().zip(access.writes()));
        }
    }
    let unsafe_slots: HashSet<_> = code
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match op {
            Instruction::Push(slot) if !recognized.contains(&i) => Some(*slot),
            _ => None,
        })
        .collect();
    let written: HashSet<_> = copies.iter().map(|(_, dst)| *dst).collect();
    let mut incoming: HashMap<SlotId, Vec<SlotId>> = HashMap::default();
    for (src, dst) in copies {
        if return_slots.contains(&dst) {
            incoming.entry(dst).or_default().push(src);
        }
    }
    let mut pending: Vec<_> = indirect.into_iter().collect();
    let mut seen = HashSet::default();
    while let Some(slot) = pending.pop() {
        if !seen.insert(slot) {
            continue;
        }
        if !return_slots.contains(&slot)
            || unsafe_slots.contains(&slot)
            || heap[slot.0].ty != SlotType::UINT32
            || exported.contains(heap[slot.0].symbol.as_str())
            || (!seeds.contains(&slot) && heap[slot.0].initializer.as_deref() != Some("0"))
        {
            return false;
        }
        for source in incoming.get(&slot).into_iter().flatten() {
            if return_slots.contains(source) {
                pending.push(*source);
                continue;
            }
            if !seeds.contains(source)
                || written.contains(source)
                || unsafe_slots.contains(source)
                || heap[source.0].ty != SlotType::UINT32
                || exported.contains(heap[source.0].symbol.as_str())
            {
                return false;
            }
        }
    }
    true
}

// A forward-only region has a path bypassing a position exactly when a
// reachable edge crosses it and its destination can still reach the backedge.
fn bypassed_bounds(
    code: &[Instruction],
    start: usize,
    end: usize,
    labels: &HashMap<LabelId, usize>,
) -> Option<Vec<bool>> {
    let size = end - start + 1;
    let successors = |pos: usize| -> [Option<usize>; 2] {
        if pos == end {
            return [None, None];
        }
        let found = follows(Some(&code[pos]), Some(pos + 1), |label| Some(labels[label]));
        found.map(|target| target.filter(|target| *target >= start && *target <= end))
    };
    let mut reachable = vec![false; size];
    reachable[0] = true;
    for pos in start..end {
        if !reachable[pos - start] {
            continue;
        }
        for target in successors(pos).into_iter().flatten() {
            if target <= pos {
                return None;
            }
            reachable[target - start] = true;
        }
    }
    if !reachable[end - start] {
        return None;
    }
    let mut reaches_end = vec![false; size];
    reaches_end[end - start] = true;
    for pos in (start..end).rev() {
        reaches_end[pos - start] = successors(pos)
            .into_iter()
            .flatten()
            .any(|target| target > pos && reaches_end[target - start]);
    }
    let mut crossings = vec![0isize; size + 1];
    for pos in start..end {
        if !reachable[pos - start] {
            continue;
        }
        for target in successors(pos).into_iter().flatten() {
            if target <= pos {
                return None;
            }
            if target > pos + 1 && reaches_end[target - start] {
                crossings[pos + 1 - start] += 1;
                crossings[target - start] -= 1;
            }
        }
    }
    let mut active = 0isize;
    Some(
        crossings
            .into_iter()
            .take(size)
            .map(|delta| {
                active += delta;
                active != 0
            })
            .collect(),
    )
}
