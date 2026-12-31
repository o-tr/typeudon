use super::facts::effect;
use super::*;
use crate::flow::outside_labels;
use crate::flow::{Access, access_at, stack_effect};

/// One more than the largest cell the code names, so the counts of its cells fit a dense array.
fn slot_bound(code: &[Instruction]) -> usize {
    code.iter()
        .filter_map(|instruction| match instruction {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => Some(slot.0 + 1),
            _ => None,
        })
        .max()
        .unwrap_or(0)
}

/// Removes the marked instructions and tells whether there were any.
fn remove_marked(code: &mut Vec<Instruction>, removed: &[bool]) -> bool {
    if !removed.contains(&true) {
        return false;
    }
    let mut index = 0;
    code.retain(|_| {
        index += 1;
        !removed[index - 1]
    });
    true
}

/// Only emitter-created snapshots are disposable; field and frame storage are
/// observable across calls even when the local instruction stream reads once.
pub fn eliminate_snapshots(
    code: &mut Vec<Instruction>,
    snapshots: &HashSet<SlotId>,
    extern_inputs: &HashMap<String, usize>,
) {
    eliminate_snapshots_impl(code, snapshots, extern_inputs, None);
}

pub fn eliminate_frame_snapshots(
    code: &mut Vec<Instruction>,
    snapshots: &HashSet<SlotId>,
    extern_inputs: &HashMap<String, usize>,
    frame_slots: &HashSet<SlotId>,
) {
    eliminate_snapshots_impl(code, snapshots, extern_inputs, Some(frame_slots));
}

fn eliminate_snapshots_impl(
    code: &mut Vec<Instruction>,
    snapshots: &HashSet<SlotId>,
    extern_inputs: &HashMap<String, usize>,
    frame_slots: Option<&HashSet<SlotId>>,
) {
    loop {
        let mut uses = vec![0usize; slot_bound(code)];
        for instruction in code.iter() {
            if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction {
                uses[slot.0] += 1;
            }
        }
        let mut removed = vec![false; code.len()];
        let mut restart = false;
        let mut pending_removal = false;
        for index in 0..code.len().saturating_sub(2) {
            let (source, destination) = match &code[index..index + 3] {
                [
                    Instruction::Push(source),
                    Instruction::Push(destination),
                    Instruction::Copy,
                ] if snapshots.contains(destination) => (*source, *destination),
                _ => continue,
            };
            if frame_slots
                .is_some_and(|slots| !slots.contains(&source) || !slots.contains(&destination))
            {
                continue;
            }
            if uses[destination.0] == 1 {
                removed[index..index + 3].fill(true);
                pending_removal = true;
                continue;
            }
            // Why wait for the next round after a forwarding edit: its removed
            // copy is still in the code and the use counts describe the old code.
            if !pending_removal
                && matches!(uses[destination.0], 2 | 3)
                && defer_step(
                    code,
                    index,
                    source,
                    destination,
                    uses[destination.0],
                    extern_inputs,
                    frame_slots,
                )
            {
                restart = true;
                break;
            }
            if uses[destination.0] != 2 {
                continue;
            }
            let Some(position) =
                read_before_write(code, index + 3, source, destination, extern_inputs)
            else {
                continue;
            };
            code[position] = Instruction::Push(source);
            removed[index..index + 3].fill(true);
            pending_removal = true;
        }
        if restart {
            continue;
        }
        if !remove_marked(code, &removed) {
            break;
        }
    }
}

/// A candidate is committed only after every use belongs to the same linear
/// region. Update use counts after each rewrite: forwarding several reads can
/// increase another private slot's use count before its candidate is examined.
pub fn eliminate_multiple_reads(
    code: &mut Vec<Instruction>,
    heap: &[HeapSlot],
    snapshots: &HashSet<SlotId>,
    extern_inputs: &HashMap<String, usize>,
) {
    loop {
        let mut uses = vec![0usize; slot_bound(code)];
        for op in code.iter() {
            if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = op {
                uses[slot.0] += 1;
            }
        }
        let mut removed = vec![false; code.len()];
        for index in 0..code.len().saturating_sub(2) {
            let (source, snapshot) = match code[index..index + 3] {
                [
                    Instruction::Push(source),
                    Instruction::Push(snapshot),
                    Instruction::Copy,
                ] if snapshots.contains(&snapshot)
                    && source != snapshot
                    && heap[source.0].ty == heap[snapshot.0].ty =>
                {
                    (source, snapshot)
                }
                _ => continue,
            };
            let count = uses[snapshot.0];
            if count < 3 {
                continue;
            }
            if let Some(reads) =
                multiple_reads(code, index + 3, source, snapshot, count - 1, extern_inputs)
            {
                uses[source.0] += reads.len() - 1;
                uses[snapshot.0] = 0;
                for read in reads {
                    code[read] = Instruction::Push(source);
                }
                removed[index..index + 3].fill(true);
            }
        }
        if !remove_marked(code, &removed) {
            break;
        }
    }
}

/// The next instruction after the pushes from `start`, and its operands, when they are all of
/// those pushes.
fn next_access<'a>(
    code: &'a [Instruction],
    start: usize,
    extern_inputs: &HashMap<String, usize>,
) -> Option<Access<'a>> {
    let mut end = start;
    while matches!(code.get(end), Some(Instruction::Push(_))) {
        end += 1;
    }
    access_at(code, end, extern_inputs).filter(|access| access.known && access.start == start)
}

fn multiple_reads(
    code: &[Instruction],
    mut start: usize,
    source: SlotId,
    snapshot: SlotId,
    expected: usize,
    extern_inputs: &HashMap<String, usize>,
) -> Option<Vec<usize>> {
    let mut reads = Vec::new();
    loop {
        let access = next_access(code, start, extern_inputs)?;
        let crossable = match &code[access.end] {
            Instruction::Copy => true,
            Instruction::Extern(signature, _) => effect(signature).cannot_run_project_code(),
            _ => false,
        };
        if !crossable
            || access
                .writes()
                .any(|slot| slot == source || slot == snapshot)
        {
            return None;
        }
        reads.extend(
            access
                .reads()
                .enumerate()
                .filter_map(|(n, slot)| (slot == snapshot).then_some(start + n)),
        );
        if reads.len() == expected {
            return Some(reads);
        }
        start = access.end + 1;
    }
}

#[derive(Clone, Copy)]
pub(super) struct BranchRange {
    pub(super) incoming_min: usize,
    pub(super) incoming_max: usize,
    pub(super) addressed: bool,
    pub(super) back_target_max: usize,
}
impl BranchRange {
    fn empty() -> Self {
        Self {
            incoming_min: usize::MAX,
            incoming_max: 0,
            addressed: false,
            back_target_max: 0,
        }
    }
    fn merge(self, other: Self) -> Self {
        Self {
            incoming_min: self.incoming_min.min(other.incoming_min),
            incoming_max: self.incoming_max.max(other.incoming_max),
            addressed: self.addressed || other.addressed,
            back_target_max: self.back_target_max.max(other.back_target_max),
        }
    }
}
pub(super) struct BranchRangeIndex {
    base: usize,
    tree: Vec<BranchRange>,
}
impl BranchRangeIndex {
    pub(super) fn new(
        code: &[Instruction],
        incoming: &HashMap<LabelId, Vec<usize>>,
        addressed: &HashSet<LabelId>,
        labels: &HashMap<LabelId, usize>,
    ) -> Self {
        let base = code.len().next_power_of_two();
        let mut tree = vec![BranchRange::empty(); base * 2];
        for (index, op) in code.iter().enumerate() {
            if let Instruction::Label(label) = op {
                let edges = incoming.get(label);
                tree[base + index] = BranchRange {
                    incoming_min: edges
                        .and_then(|e| e.iter().copied().min())
                        .unwrap_or(usize::MAX),
                    incoming_max: edges
                        .and_then(|e| e.iter().copied().max())
                        .map_or(0, |v| v + 1),
                    addressed: addressed.contains(label),
                    back_target_max: 0,
                };
            } else if let Instruction::Jump(label) | Instruction::JumpIfFalse(label) = op
                && let Some(target) = labels.get(label).filter(|target| **target <= index)
            {
                tree[base + index].back_target_max = *target + 1;
            }
        }
        for i in (1..base).rev() {
            tree[i] = tree[2 * i].merge(tree[2 * i + 1]);
        }
        Self { base, tree }
    }
    pub(super) fn query(&self, start: usize, end: usize) -> BranchRange {
        let mut left = self.base + start;
        let mut right = self.base + end + 1;
        let mut result = BranchRange::empty();
        while left < right {
            if left & 1 == 1 {
                result = result.merge(self.tree[left]);
                left += 1;
            }
            if right & 1 == 1 {
                right -= 1;
                result = result.merge(self.tree[right]);
            }
            left /= 2;
            right /= 2;
        }
        result
    }
}

/// Forward private snapshots across bounded forward branches only when every
/// entry into the region goes through the defining COPY.
pub fn eliminate_branch_snapshots(
    code: &mut Vec<Instruction>,
    heap: &[HeapSlot],
    snapshots: &HashSet<SlotId>,
    extern_inputs: &HashMap<String, usize>,
    relocations: &[LabelAddress],
    entries: &[LabelId],
) {
    {
        let bound = slot_bound(code);
        let mut uses = vec![Vec::<usize>::new(); bound];
        let mut labels = HashMap::default();
        let mut incoming = HashMap::<LabelId, Vec<usize>>::default();
        let mut barriers = Vec::new();
        let mut branch_prefix = Vec::with_capacity(code.len() + 1);
        branch_prefix.push(0usize);
        let mut writes = vec![Vec::<usize>::new(); bound];
        for (index, op) in code.iter().enumerate() {
            branch_prefix.push(
                branch_prefix[index]
                    + usize::from(matches!(
                        op,
                        Instruction::Jump(_) | Instruction::JumpIfFalse(_)
                    )),
            );
            if matches!(op, Instruction::Extern(sig, _) if !effect(sig).cannot_run_project_code())
                || matches!(op, Instruction::SaveFrame(_) | Instruction::RestoreFrame(_))
            {
                barriers.push(index);
            }
            if let Some(access) = access_at(code, index, extern_inputs) {
                for (at, slot) in (access.start..).zip(access.cells()) {
                    if access.writes().any(|written| written == slot) {
                        writes[slot.0].push(at);
                    }
                }
            }
            match op {
                Instruction::Push(slot) => {
                    uses[slot.0].push(index);
                }
                Instruction::JumpIfFalse(label) => {
                    incoming.entry(*label).or_default().push(index);
                }
                Instruction::Jump(label) => {
                    incoming.entry(*label).or_default().push(index);
                }
                Instruction::JumpIndirect(slot) => {
                    uses[slot.0].push(index);
                }
                Instruction::Label(label) => {
                    labels.insert(*label, index);
                }
                _ => {}
            }
        }
        let addressed = outside_labels(relocations, entries);
        let incoming_index = BranchRangeIndex::new(code, &incoming, &addressed, &labels);
        let mut removed = vec![false; code.len()];
        let mut touched = HashSet::default();
        let mut covered_until = 0;
        for index in 0..code.len().saturating_sub(2) {
            if index < covered_until {
                continue;
            }
            let (source, snapshot) = match code[index..index + 3] {
                [
                    Instruction::Push(source),
                    Instruction::Push(snapshot),
                    Instruction::Copy,
                ] if snapshots.contains(&snapshot)
                    && source != snapshot
                    && heap[source.0].ty == heap[snapshot.0].ty =>
                {
                    (source, snapshot)
                }
                _ => continue,
            };
            if touched.contains(&source) || touched.contains(&snapshot) {
                continue;
            }
            let positions = &uses[snapshot.0];
            if positions.len() < 3 || positions[0] != index + 1 {
                continue;
            }
            let last = *positions.last().unwrap();
            let mut end = last;
            while matches!(code.get(end), Some(Instruction::Push(_))) {
                end += 1;
            }
            if end >= code.len() {
                continue;
            }
            let barrier = barriers.partition_point(|p| *p < index + 3);
            if barriers.get(barrier).is_some_and(|p| *p <= end) {
                continue;
            }
            let start = index + 3;
            if branch_prefix[end + 1] == branch_prefix[start] {
                continue;
            }
            let region = incoming_index.query(start, end);
            if region.addressed
                || region.incoming_min < start
                || region.incoming_max > end + 1
                || region.back_target_max > start
            {
                continue;
            }
            if [source, snapshot].iter().any(|slot| {
                let v = &writes[slot.0];
                let at = v.partition_point(|p| *p < start);
                v.get(at).is_some_and(|p| *p <= end)
            }) {
                continue;
            }
            let mut pos = start;
            let mut reads = Vec::new();
            let mut safe = true;
            let mut branched = false;
            while pos <= end {
                let group = pos;
                while matches!(code.get(pos), Some(Instruction::Push(_))) {
                    pos += 1;
                }
                if pos > end {
                    safe = false;
                    break;
                }
                match &code[pos] {
                    Instruction::Copy => {}
                    Instruction::Extern(sig, _) if effect(sig).cannot_run_project_code() => {}
                    Instruction::JumpIfFalse(label) => {
                        branched = true;
                        let Some(target) = labels.get(label) else {
                            safe = false;
                            break;
                        };
                        if *target >= index + 3 && *target <= end && *target <= pos {
                            safe = false;
                            break;
                        }
                    }
                    Instruction::Jump(label) => {
                        branched = true;
                        let Some(target) = labels.get(label) else {
                            safe = false;
                            break;
                        };
                        if *target >= index + 3 && *target <= end && *target <= pos {
                            safe = false;
                            break;
                        }
                    }
                    Instruction::Label(label) => {
                        if addressed.contains(label)
                            || incoming.get(label).is_some_and(|edges| {
                                edges.iter().any(|p| *p < index + 3 || *p > end)
                            })
                        {
                            safe = false;
                            break;
                        }
                    }
                    Instruction::JumpIndirect(slot) if *slot != source && *slot != snapshot => {}
                    Instruction::Return => {}
                    _ => {
                        safe = false;
                        break;
                    }
                }
                let Some(consumed) = stack_effect(&code[pos]).pushed_operands() else {
                    safe = false;
                    break;
                };
                if pos - group != consumed {
                    safe = false;
                    break;
                }
                if consumed != 0 {
                    let Some(access) = access_at(code, pos, extern_inputs).filter(|a| a.known)
                    else {
                        safe = false;
                        break;
                    };
                    if access
                        .writes()
                        .any(|slot| slot == source || slot == snapshot)
                    {
                        safe = false;
                        break;
                    }
                    reads.extend(
                        access
                            .reads()
                            .enumerate()
                            .filter_map(|(n, slot)| (slot == snapshot).then_some(group + n)),
                    );
                }
                pos += 1;
            }
            if !safe || !branched || reads.len() + 1 != positions.len() {
                continue;
            }
            for read in reads {
                code[read] = Instruction::Push(source);
            }
            removed[index..index + 3].fill(true);
            touched.insert(source);
            touched.insert(snapshot);
            covered_until = end + 1;
        }
        remove_marked(code, &removed);
    }
}

/// Remove the private snapshot by evaluating its reader before the cell update.
/// Why require a non-faulting reader: on failure the original cell update has
/// already happened, even though no result is produced.
fn defer_step(
    code: &mut Vec<Instruction>,
    copy: usize,
    cell: SlotId,
    snapshot: SlotId,
    uses: usize,
    extern_inputs: &HashMap<String, usize>,
    frame_slots: Option<&HashSet<SlotId>>,
) -> bool {
    use crate::flow::Group;
    use typeudon_externs::Purity;

    if cell == snapshot {
        return false;
    }
    let Some((step, step_memory)) = Group::movable_extern(code, copy + 3, extern_inputs) else {
        return false;
    };
    let Some((reader, reader_memory)) = Group::movable_extern(code, step.end + 1, extern_inputs)
    else {
        return false;
    };
    // Slicing may later insert a suspension between the groups. Private
    // frame cells survive it, but referenced memory and other cells may change.
    if frame_slots.is_some_and(|slots| {
        step_memory != Purity::Pure
            || reader_memory != Purity::Pure
            || [&step, &reader].iter().any(|group| {
                group
                    .reads
                    .iter()
                    .chain(&group.writes)
                    .any(|slot| !slots.contains(slot))
            })
    }) {
        return false;
    }
    if step.writes != [cell]
        || (!step.reads.contains(&cell) && !step.reads.contains(&snapshot))
        || !reader.reads.contains(&snapshot)
        || reader.writes.contains(&snapshot)
        || !step.independent_of(&reader)
        || 1 + step
            .reads
            .iter()
            .chain(&reader.reads)
            .filter(|&&slot| slot == snapshot)
            .count()
            != uses
    {
        return false;
    }
    // The original reader must not depend on the updated cell. After proving
    // independence, its snapshot reads deliberately become reads of that cell
    // before the update. Both groups see exactly their original input values.
    for group in [&step, &reader] {
        for (offset, slot) in group.reads.iter().enumerate() {
            if *slot == snapshot {
                code[group.start + offset] = Instruction::Push(cell);
            }
        }
    }
    code[step.start..=reader.end].rotate_left(reader.start - step.start);
    code.drain(copy..copy + 3);
    true
}

fn read_before_write(
    code: &[Instruction],
    mut start: usize,
    source: SlotId,
    destination: SlotId,
    extern_inputs: &HashMap<String, usize>,
) -> Option<usize> {
    let first = start;
    loop {
        let access = next_access(code, start, extern_inputs)?;
        let can_cross = match &code[access.end] {
            Instruction::Copy => true,
            Instruction::Extern(signature, _) => {
                let can_cross = effect(signature).cannot_run_project_code();
                if start != first && !can_cross {
                    return None;
                }
                can_cross
            }
            Instruction::JumpIfFalse(_) => false,
            _ => return None,
        };
        if access.writes().any(|slot| slot == source) {
            return None;
        }
        if let Some(position) = access.cells().position(|slot| slot == destination) {
            let inputs = access.cells().len() - access.writes().count();
            return (position < inputs).then_some(start + position);
        }
        if !can_cross {
            return None;
        }
        start = access.end + 1;
    }
}
