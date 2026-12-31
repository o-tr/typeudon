//! Computes a pure scalar operation once where an earlier computation of it is still valid.
//!
//! Code that was inlined several times can evaluate the same operation on the same cells in
//! every copy, even though nothing writes the operands between them. An operation
//! `op(a, b)` is available at a point when on every path to it the same operation ran on the same
//! operand cells and neither operand has been written since. The later computation then reads the
//! earlier result instead.
//!
//! The results of an operation that has a redundant computation are kept in a cell of their own:
//! the cell an earlier computation wrote is often a temporary that later code overwrites, so it
//! cannot be the one the later computation reads. Every computation of such an operation writes
//! that cell and copies it into its own result; the copy passes that run afterwards read the cell
//! directly and drop the copies that nothing reads.
//!
//! An element read of an object array (`SystemObjectArray.__Get__`) is such an operation too, as long
//! as no extern between the two reads can store into an object array or run project code: the
//! row of an array of rows, and the backing and length cells of an array descriptor, are read
//! again and again by the code that was inlined several times. Its availability ends at every
//! instruction that `leaves_object_arrays` does not vouch for, and at a write to the array or the
//! index cell. A store of one element at a constant index ends only the reads that may be of that
//! index, so a write to one field of an object keeps the reads of the other fields.
//!
//! Copies on sibling branches have no earlier computation on every path to them. For those, a
//! scalar operation that cannot fault, or an element read of an array proven to be there, is
//! computed where the branches part (`shared_ancestor`).
//!
//! Why availability and not dominance of the earlier computation: a join keeps an operation only
//! when every predecessor computed it, which also accounts for a loop's back edge, where a write
//! in the loop body ends an operation the code before the loop computed.
//!
//! Why the operations are limited to those the extern table calls pure and to scalar cells: the
//! result of a pure operation on references, such as a string concatenation, is a new object each
//! time, whose identity a program can observe.
use super::facts::cells::int_literal;
use super::facts::{Faults, effect};
use super::facts::{Parts, Unit};
use super::flow::{Graph, Group};
use super::liveness::{Live, Prefer, union_words};
use super::object_sites::{ArrayWrite, Sites, array_write, store_may_change};
use super::present_arrays::{Env, Presence};
use super::*;

mod shared_ancestor;
use typeudon_externs::KnownExtern;
use typeudon_externs::{Purity, purity};

/// The most bits of availability the pass keeps, which bounds its memory on a very large program.
const LARGEST_TABLE: usize = 1 << 31;

/// One computation: the operation's operand cells, the cell it writes and where it sits.
struct Computation {
    key: usize,
    start: usize,
    end: usize,
    result: SlotId,
}

pub(crate) type Bits = Vec<u64>;

pub(crate) fn get(bits: &[u64], key: usize) -> bool {
    bits[key / 64] >> (key % 64) & 1 == 1
}

pub(crate) fn set(bits: &mut [u64], key: usize) {
    bits[key / 64] |= 1 << (key % 64);
}

pub(crate) fn clear(bits: &mut [u64], key: usize) {
    bits[key / 64] &= !(1 << (key % 64));
}

/// The facts, one bit each, that hold at the start of each block on every path to it, reached by
/// iterating `step` over a block to a fixed point. A block no path has reached yet has no state,
/// which a join leaves out.
pub(crate) fn available(
    graph: &Graph,
    blocks: usize,
    words: usize,
    step: impl Fn(usize, &mut Bits),
) -> Vec<Option<Bits>> {
    let mut entry: Vec<Option<Bits>> = vec![None; blocks];
    let mut exit: Vec<Option<Bits>> = vec![None; blocks];
    let mut pending: Vec<usize> = (0..blocks).rev().collect();
    while let Some(block) = pending.pop() {
        let mut start: Option<Bits> = None;
        if graph.entered[block] {
            start = Some(vec![0; words]);
        } else {
            for predecessor in &graph.predecessors[block] {
                if *predecessor >= blocks {
                    start = Some(vec![0; words]);
                    break;
                }
                let Some(other) = &exit[*predecessor] else {
                    continue;
                };
                match &mut start {
                    None => start = Some(other.clone()),
                    Some(start) => start.iter_mut().zip(other).for_each(|(a, b)| *a &= *b),
                }
            }
        }
        let Some(start) = start else { continue };
        let mut state = start.clone();
        step(block, &mut state);
        entry[block] = Some(start);
        if exit[block].as_ref() != Some(&state) {
            exit[block] = Some(state);
            pending.extend(
                graph.successors[block]
                    .iter()
                    .copied()
                    .filter(|b| *b < blocks),
            );
        }
    }
    entry
}

/// What a group does to the available operations: the cells it writes end the operations that
/// read them, an extern that may run project code ends them all, and a computation then makes its
/// own operation available.
struct Effects<'a> {
    code: &'a [Instruction],
    /// The operations that read an object array's elements rather than only their operand cells,
    /// each with the array cell and the index where that is one constant.
    loads: Vec<(usize, SlotId, Option<i32>)>,
    /// Whether the cell of this number has a plain type. Why a copy: the heap grows while these
    /// effects are in use.
    plain: Vec<bool>,
    /// The cells that hold one integer literal wherever they are read.
    elements: &'a HashMap<SlotId, i32>,
    /// The operations that read a dictionary's entries.
    lookups: Vec<usize>,
    /// The operations that read each cell.
    readers: HashMap<SlotId, Vec<usize>>,
    /// The computation each group ends with, by the position of the group's last instruction.
    computed: HashMap<usize, usize>,
    computations: &'a [Computation],
}

impl Effects<'_> {
    fn step(&self, bits: &mut [u64], group: &Group) {
        let ends_all = match &self.code[group.end] {
            Instruction::Extern(signature, _) => {
                !effect(signature.as_str()).cannot_run_project_code()
            }
            Instruction::JumpIndirect(_) | Instruction::Return => true,
            _ => false,
        };
        if ends_all {
            bits.fill(0);
        } else if let Instruction::Extern(signature, _) = &self.code[group.end] {
            let pushed: Vec<SlotId> = self.code[group.start..group.end]
                .iter()
                .filter_map(|instruction| match instruction {
                    Instruction::Push(slot) => Some(*slot),
                    _ => None,
                })
                .collect();
            match array_write(signature.as_str(), &pushed, |slot| self.plain[slot.0]) {
                ArrayWrite::Nothing => {}
                ArrayWrite::Element { array, index } => {
                    let stored = (array, self.elements.get(&index).copied());
                    for (key, loaded, at) in &self.loads {
                        // Why no sites: the array cells are not told apart here.
                        if store_may_change(None, stored, (*loaded, *at)) {
                            clear(bits, *key);
                        }
                    }
                }
                ArrayWrite::Anything => {
                    for (key, ..) in &self.loads {
                        clear(bits, *key);
                    }
                }
            }
        }
        if !ends_all
            && matches!(&self.code[group.end], Instruction::Extern(signature, _)
                if !effect(signature.as_str()).leaves_dictionaries)
        {
            for key in &self.lookups {
                clear(bits, *key);
            }
        }
        for written in &group.writes {
            for key in self.readers.get(written).into_iter().flatten() {
                clear(bits, *key);
            }
        }
        if let Some(computation) = self.computed.get(&group.end) {
            set(bits, self.computations[*computation].key);
        }
    }
}

/// The availability of the operations over the whole code.
struct Run<'a> {
    graph: &'a Graph,
    per_block: &'a [Vec<Group>],
    effects: &'a Effects<'a>,
    words: usize,
}

impl Run<'_> {
    /// Which computations find their operation already done, with the `inserted` computations
    /// added to the code.
    fn redundant(&self, inserted: &[shared_ancestor::Insertion]) -> Vec<bool> {
        let mut added = HashMap::<(usize, usize), Vec<usize>>::default();
        for insertion in inserted {
            added
                .entry((insertion.block, insertion.group))
                .or_default()
                .push(insertion.key);
        }
        let step = |block: usize, state: &mut Bits, seen: &mut dyn FnMut(usize)| {
            let groups = &self.per_block[block];
            for number in 0..=groups.len() {
                for key in added.get(&(block, number)).into_iter().flatten() {
                    set(state, *key);
                }
                let Some(group) = groups.get(number) else {
                    break;
                };
                if let Some(computation) = self.effects.computed.get(&group.end)
                    && get(state, self.effects.computations[*computation].key)
                {
                    seen(*computation);
                }
                self.effects.step(state, group);
            }
        };
        let blocks = self.per_block.len();
        let entry = available(self.graph, blocks, self.words, |block, state| {
            step(block, state, &mut |_| {});
        });
        let mut redundant = vec![false; self.effects.computations.len()];
        for (block, start) in entry.iter().enumerate() {
            let Some(start) = start else { continue };
            step(block, &mut start.clone(), &mut |number| {
                redundant[number] = true;
            });
        }
        redundant
    }

    /// For each computation that is not redundant, whether a redundant one can copy the holder it
    /// writes before the holder is written again: liveness of the holders, one bit for each key.
    fn read_later(&self, redundant: &[bool], inserted: &[shared_ancestor::Insertion]) -> Vec<bool> {
        let words = self.words;
        let count = self.graph.successors.len();
        let mut added = HashMap::<(usize, usize), Vec<usize>>::default();
        for insertion in inserted {
            added
                .entry((insertion.block, insertion.group))
                .or_default()
                .push(insertion.key);
        }
        // A redundant computation reads its holder and any other one writes it.
        let step = |block: usize, live: &mut [u64], seen: &mut dyn FnMut(usize, bool)| {
            let Some(groups) = self.per_block.get(block) else {
                return;
            };
            for number in (0..=groups.len()).rev() {
                if let Some(computation) = groups
                    .get(number)
                    .and_then(|group| self.effects.computed.get(&group.end))
                {
                    let key = self.effects.computations[*computation].key;
                    if redundant[*computation] {
                        set(live, key);
                    } else {
                        seen(*computation, get(live, key));
                        clear(live, key);
                    }
                }
                for key in added.get(&(block, number)).into_iter().flatten() {
                    clear(live, *key);
                }
            }
        };
        let mut reads = vec![0u64; count * words];
        let mut kill = vec![0u64; count * words];
        for block in 0..count {
            let row = block * words..(block + 1) * words;
            step(block, &mut reads[row.clone()], &mut |_, _| {});
            // The writes of a block: every key that a full set loses in it.
            let mut kept = vec![u64::MAX; words];
            step(block, &mut kept, &mut |_, _| {});
            for (kill, kept) in kill[row].iter_mut().zip(&kept) {
                *kill = !kept;
            }
        }
        let live = Live::solve(
            &self.graph.successors,
            &self.graph.predecessors,
            words,
            &reads,
            &kill,
            Prefer::Highest,
            |_| true,
        )
        .expect("an unconditional charge never stops the solve");
        let mut later = vec![false; self.effects.computations.len()];
        let mut end = vec![0u64; words];
        for (block, successors) in self.graph.successors.iter().enumerate() {
            end.fill(0);
            for successor in successors {
                union_words(&mut end, live.start(*successor));
            }
            step(block, &mut end, &mut |computation, read| {
                later[computation] = read;
            });
        }
        later
    }
}

/// A constructor of a `DataToken` of a primitive. Why its results may be shared: a program never
/// holds a token, only the value read back from it, so two tokens of one value are one.
fn makes_token(signature: &str) -> bool {
    matches!(
        KnownExtern::of(signature),
        Some(
            KnownExtern::DataTokenCtorDouble
                | KnownExtern::DataTokenCtorBoolean
                | KnownExtern::DataTokenCtorInt32
                | KnownExtern::DataTokenCtorString
        )
    )
}

/// What the proof that an array is there reads about the cells.
struct Cells<'a> {
    heap: &'a [HeapSlot],
    exported: &'a HashSet<&'a str>,
    extern_inputs: &'a HashMap<String, usize>,
    /// Whether the cell of this number holds its initial value wherever it is read.
    constants: &'a [bool],
}

/// The element reads to add ahead of sibling branches: of a fixed element of an array that
/// `present_arrays` proves is there and long enough, which is what such a read cannot fault on.
fn shared_loads(
    run: &Run<'_>,
    operands: &[Vec<SlotId>],
    redundant: &[bool],
    cells: &Cells<'_>,
) -> Vec<shared_ancestor::Insertion> {
    let code = run.effects.code;
    let heap = cells.heap;
    let length = |index: &SlotId| {
        let value = (heap[index.0].ty == SlotType::INT32)
            .then(|| int_literal(heap, cells.constants, *index))??;
        (value >= 0).then(|| value.checked_add(1)).flatten()
    };
    let mut proofs = None;
    shared_ancestor::choose(run, operands, redundant, &mut |key, block, at| {
        let [array, index] = &operands[key][..] else {
            return false;
        };
        let Some(length) = length(index) else {
            return false;
        };
        let (sites, presence) = proofs.get_or_insert_with(|| {
            (
                Sites::analyze(code, heap, cells.exported, cells.extern_inputs),
                Presence::new(code, heap, cells.exported, run.per_block, cells.constants),
            )
        });
        sites.as_ref().is_some_and(|sites| {
            let env = Env {
                flow: run.graph,
                sites,
            };
            presence.holds(&env, *array, length, block, at)
        })
    })
}

/// Which operations a run shares.
#[derive(Clone, Copy, PartialEq)]
enum Shared {
    Scalars,
    ElementReads,
    /// Tokens of one value, and whether a dictionary has a key.
    Lookups,
}

fn scalar_cells(heap: &[HeapSlot], cells: &[SlotId]) -> bool {
    cells.iter().all(|cell| heap[cell.0].ty.is_arithmetic())
}

/// Returns whether any computation of a pure scalar operation was replaced.
pub fn eliminate(unit: &mut Unit) -> bool {
    reuse(unit, Shared::Scalars)
}

/// Returns whether any element read of an object array was replaced. Why a run of its own, after
/// the loops' reads were hoisted and their guards merged: a read that an earlier read of another
/// loop makes redundant would leave the loop with a cell that two loads write, which the hoisting
/// does not move, and the loop would keep a load that one run before it replaces.
pub fn eliminate_loads(unit: &mut Unit) -> bool {
    reuse(unit, Shared::ElementReads)
}

/// Returns whether any token or dictionary lookup was replaced. Why after the element reads: two
/// operations on one map read its dictionary from the map's cells, which have to be one cell for
/// the lookups to have the same operands.
pub fn eliminate_lookups(unit: &mut Unit) -> bool {
    reuse(unit, Shared::Lookups)
}

/// For each cell, the one cell that stands for its value. Constant cells that hold one literal are
/// one value: inlined copies each have cells of their own for the same constant, which
/// `merge_constants` joins only at the end.
fn canonical_cells(heap: &[HeapSlot], constants: &[bool]) -> Vec<SlotId> {
    let mut literals = HashMap::<(&SlotType, &str), SlotId>::default();
    heap.iter()
        .enumerate()
        .map(|(index, slot)| match &slot.initializer {
            Some(value) if constants.get(index) == Some(&true) && slot.ty.is_arithmetic() => {
                *literals
                    .entry((&slot.ty, value.as_str()))
                    .or_insert(SlotId(index))
            }
            _ => SlotId(index),
        })
        .collect()
}

fn reuse(unit: &mut Unit, shared_kind: Shared) -> bool {
    // Why not look inside a frame operation: it reads and writes cells without naming them.
    if unit.code().iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    }) {
        return false;
    }
    let graph = unit.graph(true);
    let blocks = graph.bounds.len() - 2;
    let per_block = unit.block_groups();
    let constants = unit.constants();
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        ..
    } = unit.edit();
    let canonical = canonical_cells(heap, &constants);
    let elements: HashMap<SlotId, i32> = heap
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.ty == SlotType::INT32)
        .filter_map(|(cell, _)| Some((SlotId(cell), int_literal(heap, &constants, SlotId(cell))?)))
        .collect();
    let mut keys = HashMap::<(String, Vec<SlotId>), usize>::default();
    let mut computations = Vec::<Computation>::new();
    let mut unfailing = HashSet::<usize>::default();
    let mut loads = HashSet::<usize>::default();
    let mut lookups = HashSet::<usize>::default();
    for group in per_block.iter().flatten() {
        let Instruction::Extern(signature, count) = &code[group.end] else {
            continue;
        };
        if group.end - group.start != *count
            || group.writes.len() != 1
            || group.reads.len() + 1 != *count
            || group.reads.len() > 2
            || group.reads.contains(&group.writes[0])
            || !(group.start..group.end).all(|index| matches!(code[index], Instruction::Push(_)))
        {
            continue;
        }
        let load = shared_kind == Shared::ElementReads
            && signature.as_str() == KnownExtern::ObjectGet.signature();
        let lookup = shared_kind == Shared::Lookups
            && signature.as_str() == KnownExtern::DataDictionaryContainsKey.signature();
        let admitted = match shared_kind {
            Shared::Scalars => {
                purity(signature.as_str()) == Some(Purity::Pure)
                    && scalar_cells(heap, &group.reads)
                    && scalar_cells(heap, &group.writes)
            }
            // Why not a scalar descriptor cell: the array is a reference, which is the point.
            Shared::ElementReads => {
                load && group.reads.len() == 2 && scalar_cells(heap, &group.reads[1..])
            }
            Shared::Lookups => lookup || makes_token(signature.as_str()),
        };
        if !admitted {
            continue;
        }
        let next = keys.len();
        let key = *keys
            .entry((
                signature.as_str().to_owned(),
                group.reads.iter().map(|cell| canonical[cell.0]).collect(),
            ))
            .or_insert(next);
        // Why not a test: a branch takes it where it is computed, which the passes that follow
        // read, and ahead of the branches it is one more cell to test.
        if effect(signature.as_str()).faults == Faults::Never
            && heap[group.writes[0].0].ty != SlotType::BOOLEAN
        {
            unfailing.insert(key);
        }
        if load {
            loads.insert(key);
        }
        if lookup {
            lookups.insert(key);
        }
        computations.push(Computation {
            key,
            start: group.start,
            end: group.end,
            result: group.writes[0],
        });
    }
    // Only an operation computed more than once has anything to reuse.
    let mut counts = vec![0usize; keys.len()];
    for computation in &computations {
        counts[computation.key] += 1;
    }
    let mut renumbered = vec![usize::MAX; keys.len()];
    let mut operands = Vec::<Vec<SlotId>>::new();
    let mut load_keys = Vec::<(usize, SlotId, Option<i32>)>::new();
    let mut never_faults = Vec::<bool>::new();
    let mut lookup_keys = Vec::<usize>::new();
    let mut shared: Vec<_> = keys
        .iter()
        .filter(|(_, key)| counts[**key] > 1)
        .map(|((_, reads), key)| (*key, reads))
        .collect();
    shared.sort_unstable_by_key(|(key, _)| *key);
    for (key, reads) in shared {
        renumbered[key] = operands.len();
        never_faults.push(unfailing.contains(&key));
        if loads.contains(&key) {
            load_keys.push((operands.len(), reads[0], elements.get(&reads[1]).copied()));
        }
        if lookups.contains(&key) {
            lookup_keys.push(operands.len());
        }
        operands.push(reads.clone());
    }
    computations.retain_mut(|computation| {
        computation.key = renumbered[computation.key];
        computation.key < operands.len()
    });
    let total = operands.len();
    if total == 0 || blocks.saturating_mul(total) > LARGEST_TABLE {
        return false;
    }
    let words = total.div_ceil(64);
    let mut readers = HashMap::<SlotId, Vec<usize>>::default();
    for (key, cells) in operands.iter().enumerate() {
        for cell in cells {
            readers.entry(*cell).or_default().push(key);
        }
    }
    let computed: HashMap<usize, usize> = computations
        .iter()
        .enumerate()
        .map(|(number, computation)| (computation.end, number))
        .collect();
    let effects = Effects {
        code,
        loads: load_keys,
        plain: heap.iter().map(|slot| slot.ty.is_plain()).collect(),
        elements: &elements,
        lookups: lookup_keys,
        readers,
        computed,
        computations: &computations,
    };
    let run = Run {
        graph: &graph,
        per_block: &per_block,
        effects: &effects,
        words,
    };
    // The computations an earlier one makes unnecessary.
    let mut redundant = run.redundant(&[]);
    let inserted = match shared_kind {
        Shared::Scalars => {
            shared_ancestor::choose(&run, &operands, &redundant, &mut |key, _, _| {
                never_faults[key]
            })
        }
        Shared::ElementReads => shared_loads(
            &run,
            &operands,
            &redundant,
            &Cells {
                heap,
                exported,
                extern_inputs,
                constants: &constants,
            },
        ),
        Shared::Lookups => Vec::new(),
    };
    if !inserted.is_empty() {
        redundant = run.redundant(&inserted);
    }
    let mut any = vec![false; total];
    for (computation, redundant) in computations.iter().zip(&redundant) {
        any[computation.key] |= *redundant;
    }
    // The operations that have one, whose computations all produce one type of result.
    let mut holders = vec![None::<SlotId>; total];
    let mut types = vec![None::<&SlotType>; total];
    let mut mixed = vec![false; total];
    for computation in &computations {
        let ty = &heap[computation.result.0].ty;
        match types[computation.key] {
            None => types[computation.key] = Some(ty),
            Some(seen) if seen != ty => mixed[computation.key] = true,
            _ => {}
        }
    }
    let mut fresh = Vec::<HeapSlot>::new();
    for key in 0..total {
        if any[key] && !mixed[key] {
            holders[key] = Some(SlotId(heap.len() + fresh.len()));
            fresh.push(HeapSlot {
                kind: SlotKind::Internal,
                symbol: format!("__common_{}", heap.len() + fresh.len()),
                ty: types[key].cloned().unwrap_or(SlotType::INT32),
                initializer: None,
            });
        }
    }
    if fresh.is_empty() {
        return false;
    }
    heap.extend(fresh);
    let mut rewrites = HashMap::<usize, (usize, SlotId, SlotId, bool)>::default();
    for (number, computation) in computations.iter().enumerate() {
        if let Some(holder) = holders[computation.key] {
            rewrites.insert(
                computation.start,
                (
                    computation.end,
                    holder,
                    computation.result,
                    redundant[number],
                ),
            );
        }
    }
    let read_later = run.read_later(&redundant, &inserted);
    for (number, computation) in computations.iter().enumerate() {
        // A computation whose holder nothing reads again keeps writing its own result.
        if !redundant[number] && !read_later[number] {
            rewrites.remove(&computation.start);
        }
    }
    let mut before = HashMap::<usize, Vec<Instruction>>::default();
    for insertion in &inserted {
        let Some(holder) = holders[insertion.key] else {
            continue;
        };
        let at = before.entry(insertion.at).or_default();
        at.extend(
            operands[insertion.key]
                .iter()
                .map(|cell| Instruction::Push(*cell)),
        );
        at.extend([
            Instruction::Push(holder),
            Instruction::Extern(
                insertion.signature.clone(),
                operands[insertion.key].len() + 1,
            ),
        ]);
    }
    let mut old = std::mem::take(code);
    let mut rewritten = Vec::with_capacity(old.len() + rewrites.len() * 3);
    let mut index = 0;
    while index < old.len() {
        rewritten.extend(before.remove(&index).into_iter().flatten());
        let Some((end, holder, result, redundant)) = rewrites.get(&index) else {
            rewritten.push(std::mem::replace(&mut old[index], Instruction::Copy));
            index += 1;
            continue;
        };
        if !*redundant {
            // The operation writes the cell that holds it, and the result is a copy of that.
            for (at, instruction) in old[index..*end].iter_mut().enumerate() {
                rewritten.push(if index + at + 1 == *end {
                    Instruction::Push(*holder)
                } else {
                    std::mem::replace(instruction, Instruction::Copy)
                });
            }
            rewritten.push(std::mem::replace(&mut old[*end], Instruction::Copy));
        }
        rewritten.extend([
            Instruction::Push(*holder),
            Instruction::Push(*result),
            Instruction::Copy,
        ]);
        index = *end + 1;
    }
    rewritten.extend(before.into_values().flatten());
    *code = rewritten;
    true
}
