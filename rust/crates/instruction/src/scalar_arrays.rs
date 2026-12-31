//! Replaces the elements of an array that nothing else can reach by one cell each.
//!
//! Objects, array descriptors and completion records are `SystemObjectArray`s, and tuples and
//! small tables are arrays of one element type. Such an array is built with
//! `__ctor__`, filled by one `__Set__` per field and read back by `__Get__`, often in other blocks
//! than the ones that built them and through cells that the array was copied to. When the array
//! cells are only ever the array of those three calls, the source or the target of a copy between
//! such cells, no other cell, extern or array can hold the array, so its elements are only what
//! the calls store and read. Each element then lives in a cell of its own: a store copies the
//! value into the cell, a read copies the cell out, and the allocation and the copies of the array
//! go. Cells linked by copies form a group that stands for one array at a time.
//!
//! Why the cells that hold the current array are tracked: a group's cells may hold different
//! arrays at one point (one copied from, the source then allocated again), and an access through a
//! cell that holds an older array, or an array an earlier event built, is not an access to the
//! array the elements stand for. An allocation leaves only its own cell holding the array that is
//! current, a copy gives the target what the source holds, and an access needs its cell to hold it.
//! Why only constant indexes below every allocated length: an index that is not constant has no
//! element to name, and a store or a read outside the array faults, which the cells would not.
//! Why each read must follow a store on every path: an element nothing stored holds null, and the
//! cell would hold what an earlier array stored there. The allocation resets every element. An
//! extern that may run project code ends everything known, since it can allocate the array again,
//! and so does a label that can be entered from outside the code. Why equal heap types at every
//! store and read of an element: a copy does not convert, and an extern returns an `Object` that
//! the typed cell receives. Why a bound on the length: see `dead_arrays`.
use super::facts::cells::int_literal;
use super::facts::effect;
use super::facts::{Parts, Unit};
use super::flow::Graph;
use super::*;
use crate::summaries::{Callee, callee};
use rayon::prelude::*;
use std::sync::LazyLock;
use typeudon_externs::{Element, ExternId, KnownExtern, Scalar};

/// The largest array whose allocation is removed: it fits in memory on every target.
const MAX_LENGTH: i64 = 1 << 12;

/// The levels of arrays held by arrays that are replaced. Why bounded: each level reads the whole
/// code again, so as many rounds as the source nests would cost the square of its size. A tuple
/// held by its descriptor inside a record is three.
const LEVELS: usize = 4;

/// What an extern does to an array.
#[derive(Clone, Copy)]
enum ArrayOp {
    Allocate,
    Store,
    Load,
}

/// The externs that allocate, store into and read an array, with the type of the array's cell.
static ARRAY_EXTERNS: LazyLock<HashMap<String, (ArrayOp, SlotType)>> = LazyLock::new(|| {
    let mut externs = HashMap::default();
    for (op, known) in [
        (ArrayOp::Allocate, KnownExtern::ObjectCtor),
        (ArrayOp::Store, KnownExtern::ObjectSet),
        (ArrayOp::Load, KnownExtern::ObjectGet),
    ] {
        externs.insert(known.signature().to_owned(), (op, SlotType::OBJECT_ARRAY));
    }
    let typed = Scalar::ALL
        .into_iter()
        .map(Element::Scalar)
        .chain([Element::String]);
    for element in typed {
        let new = ExternId::array_new(element).signature();
        // The result's type names the array.
        let ty = SlotType::from(
            new.rsplit("__")
                .next()
                .expect("a signature ends in its result"),
        );
        externs.insert(new, (ArrayOp::Allocate, ty.clone()));
        let set = ExternId::array_set(element).signature();
        externs.insert(set, (ArrayOp::Store, ty.clone()));
        let get = ExternId::array_get(element).signature();
        externs.insert(get, (ArrayOp::Load, ty));
    }
    externs
});

/// The element that stands for "the cell holds the current array".
const HOLDS: i32 = -1;

enum Access {
    Allocate {
        array: SlotId,
    },
    Store {
        array: SlotId,
        at: i32,
        value: SlotId,
    },
    Load {
        array: SlotId,
        at: i32,
        output: SlotId,
    },
    Copy {
        from: SlotId,
        to: SlotId,
    },
}

impl Access {
    /// The cell that holds the array the access is about.
    fn array(&self) -> SlotId {
        match self {
            Access::Allocate { array }
            | Access::Store { array, .. }
            | Access::Load { array, .. } => *array,
            Access::Copy { to, .. } => *to,
        }
    }
}

/// The cells linked by copies.
#[derive(Default)]
struct Groups(HashMap<SlotId, SlotId>);

impl Groups {
    fn find(&mut self, slot: SlotId) -> SlotId {
        let parent = *self.0.entry(slot).or_insert(slot);
        if parent == slot {
            return slot;
        }
        let root = self.find(parent);
        self.0.insert(slot, root);
        root
    }

    fn union(&mut self, a: SlotId, b: SlotId) {
        let (a, b) = (self.find(a), self.find(b));
        self.0.insert(a, b);
    }
}

/// Returns how many instructions were removed.
///
/// Why repeated: an array held by another, as the elements of a tuple are by its descriptor, is
/// reached only through copies once the outer array is replaced.
pub fn replace(unit: &mut Unit) -> usize {
    let mut removed = 0;
    for _ in 0..LEVELS {
        let round = replace_outermost(unit);
        removed += round.removed;
        // Only an array that was an element can have become reachable through copies alone.
        if !round.held_arrays {
            break;
        }
    }
    removed
}

struct Round {
    removed: usize,
    /// An element that got a cell of its own holds an array.
    held_arrays: bool,
}

fn replace_outermost(unit: &mut Unit) -> Round {
    let nothing = Round {
        removed: 0,
        held_arrays: false,
    };
    let constants = unit.constants();
    let (code, heap, exported, relocations) = (
        unit.code(),
        unit.heap(),
        unit.exported(),
        unit.relocations(),
    );
    // Why not treat a frame operation as an ordinary barrier: it saves and restores cells without
    // naming them, so an array cell could be restored from another activation.
    if code.iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    }) {
        return nothing;
    }
    let constant = |slot: SlotId| -> Option<i64> {
        if heap[slot.0].ty != SlotType::INT32 {
            return None;
        }
        int_literal(heap, &constants, slot).map(i64::from)
    };
    let cell_type = |slot: SlotId| &heap[slot.0].ty;
    // Why the code is collected in parts: operands never span a label, so each part sees whole
    // groups, and joining the parts in order gives the accesses in code order.
    let parts = label_parts(code);
    let collected: Vec<_> = if crate::may_fork() {
        parts
            .par_iter()
            .map(|part| collect(code, part.clone(), &constant, &cell_type))
            .collect()
    } else {
        parts
            .iter()
            .map(|part| collect(code, part.clone(), &constant, &cell_type))
            .collect()
    };
    let mut accesses = Vec::new();
    let mut rejected_cells = HashSet::<SlotId>::default();
    for (part_accesses, part_rejected) in collected {
        accesses.extend(part_accesses);
        rejected_cells.extend(part_rejected);
    }
    rejected_cells.extend(relocations.iter().map(|r| r.slot));
    let mut groups = Groups::default();
    for (_, access) in &accesses {
        match access {
            Access::Copy { from, to } => groups.union(*from, *to),
            access => {
                groups.find(access.array());
            }
        }
    }
    // The groups that anything else uses a cell of, or that the host can reach.
    let mut rejected = HashSet::<SlotId>::default();
    for cell in rejected_cells {
        if groups.0.contains_key(&cell) {
            rejected.insert(groups.find(cell));
        }
    }
    let cells: Vec<SlotId> = groups.0.keys().copied().collect();
    for cell in cells {
        if exported.contains(heap[cell.0].symbol.as_str()) {
            rejected.insert(groups.find(cell));
        }
    }
    // The smallest length each group is allocated with.
    let mut length = HashMap::<SlotId, i64>::default();
    for (index, access) in &accesses {
        if let (Access::Allocate { array }, Instruction::Push(size)) = (access, &code[index - 2]) {
            let group = groups.find(*array);
            let smallest = length.entry(group).or_insert(i64::MAX);
            match constant(*size) {
                Some(size) if (0..=MAX_LENGTH).contains(&size) => *smallest = (*smallest).min(size),
                _ => {
                    rejected.insert(group);
                }
            }
        }
    }
    let mut types = HashMap::<(SlotId, i32), &SlotType>::default();
    for (_, access) in &accesses {
        let (array, at, cell) = match access {
            Access::Store { array, at, value } => (*array, *at, *value),
            Access::Load { array, at, output } => (*array, *at, *output),
            Access::Allocate { .. } | Access::Copy { .. } => continue,
        };
        let group = groups.find(array);
        let in_range = length
            .get(&group)
            .is_some_and(|length| (at as i64) < *length);
        let ty = &heap[cell.0].ty;
        if !in_range || *types.entry((group, at)).or_insert(ty) != ty {
            rejected.insert(group);
        }
    }
    let events: HashMap<usize, &Access> = accesses
        .iter()
        .filter(|(_, access)| !rejected.contains(&groups.find(access.array())))
        .map(|(index, access)| (*index, access))
        .collect();
    if events.is_empty() {
        return nothing;
    }
    prove_order(unit, &events, &mut groups, &mut rejected);

    // The extern of each access to rewrite, by the index of its first push.
    let rewrites: HashMap<usize, &Access> = events
        .iter()
        .filter(|(_, access)| !rejected.contains(&groups.find(access.array())))
        .map(|(index, access)| {
            let pushes = if matches!(access, Access::Allocate { .. } | Access::Copy { .. }) {
                2
            } else {
                3
            };
            (*index - pushes, *access)
        })
        .collect();
    let mut elements = HashMap::<(SlotId, i32), SlotId>::default();
    let Parts { code, heap, .. } = unit.edit();
    let before = code.len();
    let first_element = heap.len();
    // Why a flag per position and a consumed vector: a hash lookup and a clone for each of the
    // 460,000 instructions cost more than the rewrites themselves.
    let mut marked = vec![false; code.len()];
    for position in rewrites.keys() {
        marked[*position] = true;
    }
    let mut replaced = Vec::with_capacity(code.len());
    let mut skip = 0;
    for (position, instruction) in std::mem::take(code).into_iter().enumerate() {
        if skip > 0 {
            skip -= 1;
            continue;
        }
        if !marked[position] {
            replaced.push(instruction);
            continue;
        }
        let access = rewrites[&position];
        let (array, at, ty, cell, load) = match access {
            Access::Allocate { .. } | Access::Copy { .. } => {
                skip = 2;
                continue;
            }
            Access::Store { array, at, value } => {
                (*array, *at, heap[value.0].ty.clone(), *value, false)
            }
            Access::Load { array, at, output } => {
                (*array, *at, heap[output.0].ty.clone(), *output, true)
            }
        };
        let element = *elements.entry((groups.find(array), at)).or_insert_with(|| {
            let slot = SlotId(heap.len());
            heap.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol: format!("__element_{}", slot.0),
                ty,
                initializer: None,
            });
            slot
        });
        let (from, to) = if load {
            (element, cell)
        } else {
            (cell, element)
        };
        replaced.extend([
            Instruction::Push(from),
            Instruction::Push(to),
            Instruction::Copy,
        ]);
        skip = 3;
    }
    *code = replaced;
    Round {
        removed: before - code.len(),
        held_arrays: heap[first_element..].iter().any(|slot| is_array(&slot.ty)),
    }
}

fn is_array(ty: &SlotType) -> bool {
    ARRAY_EXTERNS.values().any(|(_, array)| array == ty)
}

/// The accesses of the code, by the index of their last instruction, and the cells that anything
/// else uses.
fn collect<'a>(
    code: &[Instruction],
    part: std::ops::Range<usize>,
    constant: &(impl Fn(SlotId) -> Option<i64> + Sync),
    cell_type: &(impl Fn(SlotId) -> &'a SlotType + Sync),
) -> (Vec<(usize, Access)>, HashSet<SlotId>) {
    let mut accesses = Vec::new();
    // The cells that an instruction other than an access names, or that are named at an operand
    // position that does not hold an array.
    let mut rejected = HashSet::<SlotId>::default();
    let mut operands = Vec::<SlotId>::new();
    for index in part {
        let instruction = &code[index];
        match instruction {
            Instruction::Push(slot) => {
                operands.push(*slot);
                continue;
            }
            Instruction::Copy if matches!(operands[..], [from, to] if cell_type(from) == cell_type(to) && is_array(cell_type(from))) =>
            {
                accesses.push((
                    index,
                    Access::Copy {
                        from: operands[0],
                        to: operands[1],
                    },
                ));
            }
            Instruction::Extern(signature, count) if operands.len() == *count => {
                let index_at = |slot: SlotId| {
                    constant(slot).and_then(|at| i32::try_from(at).ok().filter(|at| *at >= 0))
                };
                let access = ARRAY_EXTERNS.get(signature.as_str()).and_then(|(op, ty)| {
                    match (op, &operands[..]) {
                        (ArrayOp::Allocate, [size, array]) if cell_type(*array) == ty => {
                            rejected.insert(*size);
                            Some(Access::Allocate { array: *array })
                        }
                        (ArrayOp::Store, [array, at, value]) if cell_type(*array) == ty => {
                            index_at(*at).map(|index| {
                                rejected.insert(*at);
                                rejected.insert(*value);
                                Access::Store {
                                    array: *array,
                                    at: index,
                                    value: *value,
                                }
                            })
                        }
                        (ArrayOp::Load, [array, at, output]) if cell_type(*array) == ty => {
                            index_at(*at).map(|index| {
                                rejected.insert(*at);
                                rejected.insert(*output);
                                Access::Load {
                                    array: *array,
                                    at: index,
                                    output: *output,
                                }
                            })
                        }
                        _ => None,
                    }
                });
                match access {
                    Some(access) => accesses.push((index, access)),
                    None => rejected.extend(operands.iter().copied()),
                }
            }
            Instruction::JumpIndirect(slot) => {
                rejected.insert(*slot);
                rejected.extend(operands.iter().copied());
            }
            _ => rejected.extend(operands.iter().copied()),
        }
        operands.clear();
    }
    rejected.extend(operands);
    (accesses, rejected)
}

/// An extern that may run project code, which can allocate any array again.
fn runs_project_code(signature: &str) -> bool {
    !effect(signature).cannot_run_project_code() && !effect(signature).allocates
}

/// A set of facts, one bit each: a cell holds the current array of its group, or an element of
/// the current array of a group has been stored.
type Known = Vec<u64>;

fn test(known: &Known, bit: usize) -> bool {
    known[bit / 64] & (1 << (bit % 64)) != 0
}

fn set(known: &mut Known, bit: usize) {
    known[bit / 64] |= 1 << (bit % 64);
}

/// What an instruction does to what is known, with the facts it names as bit positions.
enum Step {
    /// An extern that may run project code ends everything known.
    Clear,
    Allocate {
        mask: usize,
        cell: usize,
    },
    Copy {
        from: usize,
        to: usize,
        mask: usize,
    },
    Store {
        group: SlotId,
        mask: usize,
        cell: usize,
        element: usize,
    },
    Load {
        group: SlotId,
        cell: usize,
        element: usize,
    },
}

/// The facts of the code: the bit of each, the bits that belong to each group, and the steps of
/// each block.
struct Facts {
    masks: Vec<Known>,
    steps: Vec<Vec<Step>>,
}

impl Facts {
    fn new(
        graph: &Graph,
        code: &[Instruction],
        events: &HashMap<usize, &Access>,
        groups: &mut Groups,
    ) -> Self {
        let mut bits = HashMap::<(SlotId, i32), usize>::default();
        let mut mask_of = HashMap::<SlotId, usize>::default();
        // The bits of each mask, until the number of facts is known.
        let mut members = Vec::<Vec<usize>>::new();
        let mut intern =
            |group: SlotId, key: (SlotId, i32), mask_of: &mut HashMap<SlotId, usize>| {
                let next = bits.len();
                let bit = *bits.entry(key).or_insert(next);
                let mask = *mask_of.entry(group).or_insert_with(|| {
                    members.push(Vec::new());
                    members.len() - 1
                });
                if bit == next {
                    members[mask].push(bit);
                }
                (bit, mask)
            };
        let mut steps = Vec::with_capacity(graph.bounds.len());
        for window in graph.bounds.windows(2) {
            let mut block = Vec::new();
            for (index, instruction) in code.iter().enumerate().take(window[1]).skip(window[0]) {
                let step = match (instruction, events.get(&index)) {
                    (_, Some(Access::Allocate { array })) => {
                        let group = groups.find(*array);
                        let (cell, mask) = intern(group, (*array, HOLDS), &mut mask_of);
                        Step::Allocate { mask, cell }
                    }
                    (_, Some(Access::Copy { from, to })) => {
                        let group = groups.find(*to);
                        let (from, _) = intern(group, (*from, HOLDS), &mut mask_of);
                        let (to, mask) = intern(group, (*to, HOLDS), &mut mask_of);
                        Step::Copy { from, to, mask }
                    }
                    (_, Some(Access::Store { array, at, .. })) => {
                        let group = groups.find(*array);
                        let (cell, _) = intern(group, (*array, HOLDS), &mut mask_of);
                        let (element, mask) = intern(group, (group, *at), &mut mask_of);
                        Step::Store {
                            group,
                            mask,
                            cell,
                            element,
                        }
                    }
                    (_, Some(Access::Load { array, at, .. })) => {
                        let group = groups.find(*array);
                        let (cell, _) = intern(group, (*array, HOLDS), &mut mask_of);
                        let (element, _) = intern(group, (group, *at), &mut mask_of);
                        Step::Load {
                            group,
                            cell,
                            element,
                        }
                    }
                    (Instruction::Extern(signature, _), None) if runs_project_code(signature) => {
                        Step::Clear
                    }
                    _ => continue,
                };
                block.push(step);
            }
            steps.push(block);
        }
        let words = bits.len().div_ceil(64);
        let masks = members
            .into_iter()
            .map(|members| {
                let mut mask = vec![0; words];
                for bit in members {
                    set(&mut mask, bit);
                }
                mask
            })
            .collect();
        Self { masks, steps }
    }

    fn words(&self) -> usize {
        self.masks.first().map_or(0, Vec::len)
    }

    /// Runs a block over `known`, reporting the groups that a step finds in an unproven state.
    fn walk(&self, block: usize, known: &mut Known, broken: &mut dyn FnMut(SlotId)) {
        for step in &self.steps[block] {
            match step {
                Step::Clear => known.fill(0),
                Step::Allocate { mask, cell, .. } => {
                    for (word, forgotten) in known.iter_mut().zip(&self.masks[*mask]) {
                        *word &= !forgotten;
                    }
                    set(known, *cell);
                }
                Step::Copy { from, to, .. } => {
                    known[to / 64] &= !(1 << (to % 64));
                    if test(known, *from) {
                        set(known, *to);
                    }
                }
                Step::Store {
                    group,
                    cell,
                    element,
                    ..
                } => {
                    if !test(known, *cell) {
                        broken(*group);
                    }
                    set(known, *element);
                }
                Step::Load {
                    group,
                    cell,
                    element,
                } => {
                    if !test(known, *cell) || !test(known, *element) {
                        broken(*group);
                    }
                }
            }
        }
    }

    /// What a call that runs `callee` can change of what is known: the facts of the groups whose
    /// arrays it allocates, copies or stores into, or everything when it may run project code or
    /// something not described. `None` is everything.
    fn changed_by(&self, callee: &Callee) -> Option<Known> {
        if callee.unknown {
            return None;
        }
        let mut changed = vec![0; self.words()];
        for &block in &callee.blocks {
            for step in &self.steps[block] {
                let mask = match step {
                    Step::Clear => return None,
                    Step::Allocate { mask, .. } => *mask,
                    Step::Copy { mask, .. } | Step::Store { mask, .. } => *mask,
                    Step::Load { .. } => continue,
                };
                for (word, bits) in changed.iter_mut().zip(&self.masks[mask]) {
                    *word |= bits;
                }
            }
        }
        Some(changed)
    }
}

/// Rejects the groups that a path can read an element of before a store, or access through a cell
/// that does not hold the current array.
fn prove_order(
    unit: &Unit,
    events: &HashMap<usize, &Access>,
    groups: &mut Groups,
    rejected: &mut HashSet<SlotId>,
) {
    let (code, relocations, extern_inputs) =
        (unit.code(), unit.relocations(), unit.extern_inputs());
    let mut graph = Graph::clone(&unit.graph(false));
    graph.link_calls(code, relocations, unit.entries());
    let facts = Facts::new(&graph, code, events, groups);
    let words = facts.words();
    let blocks = graph.entered.len();
    let mut changed_by = HashMap::<usize, Option<Known>>::default();
    let addresses: HashSet<SlotId> = relocations.iter().map(|r| r.slot).collect();
    let after = graph.returns();
    let mut per_block = HashMap::default();
    let mut starts: Vec<Option<Known>> = vec![None; blocks];
    let mut ends: Vec<Option<Known>> = vec![None; blocks];
    let mut queue: std::collections::VecDeque<usize> = (0..blocks).collect();
    let mut queued = vec![true; blocks];
    // The blocks that a call to be followed returns to, by the block that makes the call.
    let mut returns = vec![Vec::new(); blocks];
    for (point, calls) in graph.calls.iter().enumerate() {
        for (site, _) in calls {
            returns[*site].push(point);
        }
    }
    while let Some(block) = queue.pop_front() {
        queued[block] = false;
        let mut start: Option<Known> = graph.entered[block].then(|| vec![0; words]);
        let mut meet = |known: &Known, changed: Option<&Known>| {
            let kept = |index: usize| match changed {
                Some(changed) => known[index] & !changed[index],
                None => 0,
            };
            match &mut start {
                Some(start) => start
                    .iter_mut()
                    .enumerate()
                    .for_each(|(index, word)| *word &= kept(index)),
                None => start = Some((0..words).map(kept).collect()),
            }
        };
        let nothing = vec![0; words];
        for predecessor in &graph.predecessors[block] {
            if let Some(end) = &ends[*predecessor] {
                meet(end, Some(&nothing));
            }
        }
        for (site, entry) in &graph.calls[block] {
            if let Some(end) = &ends[*site] {
                let changed = changed_by.entry(*entry).or_insert_with(|| {
                    facts.changed_by(&callee(
                        &graph,
                        &after,
                        *entry,
                        code,
                        extern_inputs,
                        &addresses,
                        &mut per_block,
                    ))
                });
                meet(end, changed.as_ref());
            }
        }
        // Why meet with the previous start: a block is visited before all its predecessors have
        // an end, and only the meet makes the starts shrink until nothing changes.
        let start = match (start, &starts[block]) {
            (Some(mut start), Some(previous)) => {
                start
                    .iter_mut()
                    .zip(previous)
                    .for_each(|(word, old)| *word &= old);
                Some(start)
            }
            (Some(start), None) => Some(start),
            (None, previous) => previous.clone(),
        };
        let Some(start) = start else { continue };
        if starts[block].as_ref() == Some(&start) && ends[block].is_some() {
            continue;
        }
        let mut end = start.clone();
        starts[block] = Some(start);
        facts.walk(block, &mut end, &mut |_| {});
        ends[block] = Some(end);
        for successor in graph.successors[block].iter().chain(&returns[block]) {
            if !queued[*successor] {
                queued[*successor] = true;
                queue.push_back(*successor);
            }
        }
    }
    for (block, start) in starts.into_iter().enumerate() {
        let mut known = start.unwrap_or_else(|| vec![0; words]);
        facts.walk(block, &mut known, &mut |group| {
            rejected.insert(group);
        });
    }
}
