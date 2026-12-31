//! Proves that a cell holds an object array with at least a given length where a pass is about to
//! read a fixed element of it, so the pass can drop the tests that the array is there and long
//! enough.
//!
//! What a guard before such a read protects against: the cell can be read before anything is
//! written to it, hold an array the program did not build, or hold a shorter one. None of that
//! happens to an object or a descriptor that the program built and read back through a field or
//! an element whose type excludes `null` and `undefined`.
//!
//! A cell is present when every write to it is an allocation, a copy of a present cell that was
//! written before the copy, or a read the compiler marked as returning a reference that is there
//! (`Signature::is_present`). It is long enough when every allocation it can hold, which the
//! allocation sites of `object_sites` name, is a `__ctor__` of a constant length that is. It is
//! also written on every path that reaches the point the proof is asked for: a path from an entry
//! of the program that writes none of the cell's writes reads a cell that holds nothing yet.
//!
//! A flag carries that last fact past a branch. It is a private Boolean that is only ever written
//! with a constant: where a branch on it finds it other than it started, one of the instructions
//! that turned it has run, in this event or an earlier one, so a cell written before each of
//! them has been written, whatever turned the flag back in between. This is what a setup that
//! runs on its first entry only leaves behind, whether its flag says that it has run or that it
//! still has to.
//!
//! Why nothing is proven for an exported cell, or an allocation sized by one: the outside can put
//! anything there. Why a depth bound: a chain of copies is followed one cell at a time.
//!
//! Where the length is not asked (`holds_reference`), the type that marked a read is not taken for
//! the value: the read has to be a field of an object the program built and kept, whose every
//! store puts a reference there.
use super::facts::effect;
use super::flow::Graph;
use super::flow::Group;
use super::object_sites::Sites;
use super::*;
use crate::facts::cells::{Const, constant, int_literal};
use std::cell::RefCell;
use std::ops::Not;
use std::rc::Rc;
use typeudon_externs::KnownExtern;

/// The longest chain of copies a proof follows.
const DEPTH: usize = 32;

enum Source {
    Allocated,
    Copied(SlotId),
    /// A read whose result the compiler marked as present.
    PresentRead {
        receiver: SlotId,
        index: SlotId,
        exact: bool,
    },
    Other,
}

struct Write {
    source: Source,
    block: usize,
    at: usize,
}

/// An `ObjectSet` of the program.
struct Store {
    array: SlotId,
    index: SlotId,
    value: SlotId,
    block: usize,
    at: usize,
}

/// What one question is asked against.
pub(super) struct Env<'q> {
    pub(super) flow: &'q Graph,
    pub(super) sites: &'q Sites,
}

/// One question about a cell, over the cells it is copied and read from.
#[derive(Default)]
struct Walk {
    strict: bool,
    path: Vec<SlotId>,
    /// The cells already shown present. Why this is sound although a cycle through `path` was
    /// only assumed: every step of the walk has to succeed, so one failure answers the question.
    checked: HashSet<SlotId>,
}

/// A private Boolean that only constants are written to.
struct Flag {
    starts: bool,
    /// The instructions that write the other value, as block and position.
    turns: Vec<(usize, usize)>,
}

/// One entry per block: whether a path enters it.
type Entered = Rc<Vec<bool>>;

pub(super) struct Presence {
    exported: HashSet<SlotId>,
    writes: HashMap<SlotId, Vec<Write>>,
    /// The length of each allocation, by the position of its `__ctor__`.
    lengths: HashMap<usize, (SlotId, i32)>,
    /// The number each constant index cell holds.
    indices: HashMap<SlotId, i32>,
    stores: Vec<Store>,
    /// The cells an extern takes that may store into an object array in a way no `Store` names.
    opaque: Vec<SlotId>,
    flags: HashMap<SlotId, Flag>,
    /// The flag each block ends by testing.
    tests: HashMap<usize, SlotId>,
    /// The blocks a path from an entry reaches before it writes a cell, by the cell and whether
    /// its flags are followed. They do not depend on the block asked about, so each is searched
    /// once. Why this holds across questions: they are all asked of one graph.
    reached: RefCell<HashMap<(SlotId, bool), Entered>>,
}

impl Presence {
    /// `constants` flags the cells that hold their initial value wherever they are read.
    pub(super) fn new(
        code: &[Instruction],
        heap: &[HeapSlot],
        exported: &HashSet<&str>,
        per_block: &[Vec<Group>],
        constants: &[bool],
    ) -> Self {
        let mut writes = HashMap::<SlotId, Vec<Write>>::default();
        let mut lengths = HashMap::default();
        let mut stores = Vec::new();
        let mut opaque = Vec::new();
        let mut tests = HashMap::default();
        for (block, groups) in per_block.iter().enumerate() {
            for group in groups {
                let pushed: Vec<SlotId> = code[group.start..group.end]
                    .iter()
                    .filter_map(|instruction| match instruction {
                        Instruction::Push(slot) => Some(*slot),
                        _ => None,
                    })
                    .collect();
                if let (Instruction::Extern(signature, _), [length, _]) =
                    (&code[group.end], pushed.as_slice())
                    && typeudon_externs::entry(signature.as_str())
                        .is_some_and(|row| row.id.is_array_constructor())
                    && heap[length.0].ty == SlotType::INT32
                    && let Some(value) = int_literal(heap, constants, *length)
                {
                    lengths.insert(group.end, (*length, value));
                }
                if let (Instruction::JumpIfFalse(_), [flag]) = (&code[group.end], pushed.as_slice())
                {
                    tests.insert(block, *flag);
                }
                if let Instruction::Extern(signature, _) = &code[group.end] {
                    let name = signature.as_str();
                    match (KnownExtern::of(name), pushed.as_slice()) {
                        (Some(KnownExtern::ObjectSet), [array, index, value]) => {
                            stores.push(Store {
                                array: *array,
                                index: *index,
                                value: *value,
                                block,
                                at: group.end,
                            });
                        }
                        (Some(KnownExtern::ReferenceEquals | KnownExtern::ObjectLength), _) => {}
                        _ if effect(name).leaves_object_arrays || effect(name).allocates => {}
                        _ => opaque.extend(
                            pushed
                                .iter()
                                .copied()
                                .filter(|slot| !heap[slot.0].ty.is_plain()),
                        ),
                    }
                }
                for cell in &group.writes {
                    let source = match (&code[group.end], pushed.as_slice()) {
                        (Instruction::Copy, [from, _]) => Source::Copied(*from),
                        (Instruction::Extern(signature, _), _)
                            if typeudon_externs::entry(signature.as_str())
                                .is_some_and(|row| row.id.is_array_constructor()) =>
                        {
                            Source::Allocated
                        }
                        (Instruction::Extern(signature, _), [receiver, index, _])
                            if signature.is_present()
                                && signature.as_str() == KnownExtern::ObjectGet.signature() =>
                        {
                            Source::PresentRead {
                                receiver: *receiver,
                                index: *index,
                                exact: signature.is_exact(),
                            }
                        }
                        _ => Source::Other,
                    };
                    writes.entry(*cell).or_default().push(Write {
                        source,
                        block,
                        at: group.end,
                    });
                }
            }
        }
        let starts = |cell: SlotId, value: bool| {
            !exported.contains(heap[cell.0].symbol.as_str())
                && Const::initial(&heap[cell.0]) == Some(Const::Boolean(value))
        };
        let holds = |cell: SlotId, value: bool| {
            constant(heap, constants, cell) == Some(Const::Boolean(value))
        };
        let flags = tests
            .values()
            .filter_map(|flag| {
                let began = [false, true]
                    .into_iter()
                    .find(|value| starts(*flag, *value))?;
                let mut turns = Vec::new();
                for write in writes.get(flag)? {
                    let Source::Copied(from) = write.source else {
                        return None;
                    };
                    let value = if holds(from, true) {
                        true
                    } else if holds(from, false) {
                        false
                    } else {
                        return None;
                    };
                    if value != began {
                        turns.push((write.block, write.at));
                    }
                }
                Some((
                    *flag,
                    Flag {
                        starts: began,
                        turns,
                    },
                ))
            })
            .collect();
        Self {
            flags,
            tests,
            exported: heap
                .iter()
                .enumerate()
                .filter(|(_, slot)| exported.contains(slot.symbol.as_str()))
                .map(|(index, _)| SlotId(index))
                .collect(),
            writes,
            lengths,
            indices: (0..heap.len())
                .map(SlotId)
                .filter_map(|cell| Some((cell, int_literal(heap, constants, cell)?)))
                .collect(),
            stores,
            opaque,
            reached: RefCell::default(),
        }
    }

    /// Whether `cell` holds an object array of at least `length` elements at `at`, an instruction
    /// of `block` that no instruction of the block's own writes reaches before.
    pub(super) fn holds(
        &self,
        env: &Env,
        cell: SlotId,
        length: i32,
        block: usize,
        at: usize,
    ) -> bool {
        self.present(env, cell, &mut Walk::default())
            && self.long_enough(env, cell, length)
            && self.written_before(env, cell, block, at)
    }

    /// Whether `cell` holds a reference at `at` of `block`, of whatever length. Stricter than the
    /// presence `holds` asks for, which has the length of every allocation to go with it: a read
    /// marked present counts only as a field whose every store puts a reference there, because
    /// the type that marked it does not stop `null!` from being stored.
    pub(super) fn holds_reference(&self, env: &Env, cell: SlotId, block: usize, at: usize) -> bool {
        let mut walk = Walk {
            strict: true,
            ..Walk::default()
        };
        self.present(env, cell, &mut walk) && self.written_before(env, cell, block, at)
    }

    /// Whether every store that can reach the field `index` of what `receiver` holds puts a
    /// reference there, and one does. The receiver holds only objects the program built and did
    /// not hand out, so no store is out of sight.
    fn field_holds_references(
        &self,
        env: &Env,
        receiver: SlotId,
        index: SlotId,
        walk: &mut Walk,
    ) -> bool {
        let Some(&field) = self.indices.get(&index) else {
            return false;
        };
        if field.checked_add(1).is_none_or(|length| {
            !self.long_enough(env, receiver, length) || env.sites.has_escaped(receiver)
        }) || self
            .opaque
            .iter()
            .any(|taken| env.sites.may_alias(receiver, *taken))
        {
            return false;
        }
        let mut stored = false;
        self.stores
            .iter()
            .filter(|store| {
                self.indices
                    .get(&store.index)
                    .is_none_or(|index| *index == field)
                    && env.sites.may_alias(receiver, store.array)
            })
            .all(|store| {
                stored = true;
                self.present(env, store.value, walk)
                    && self.written_before(env, store.value, store.block, store.at)
            })
            && stored
    }

    /// Whether every write of the cell leaves a reference there.
    fn present(&self, env: &Env, cell: SlotId, walk: &mut Walk) -> bool {
        if self.exported.contains(&cell) {
            return false;
        }
        // A cell that copies itself holds what its other writes put in it.
        if walk.path.contains(&cell) || walk.checked.contains(&cell) {
            return true;
        }
        if walk.path.len() >= DEPTH {
            return false;
        }
        let Some(writes) = self.writes.get(&cell) else {
            return false;
        };
        walk.path.push(cell);
        let present = writes.iter().all(|write| match write.source {
            Source::Allocated => true,
            Source::PresentRead {
                receiver,
                index,
                exact,
            } => {
                // Why only an exact read: it is a field of an object, which its constructor
                // assigned. An element can be a hole that no store shows.
                !walk.strict || exact && self.field_holds_references(env, receiver, index, walk)
            }
            Source::Copied(from) => {
                self.present(env, from, walk)
                    && self.written_before(env, from, write.block, write.at)
            }
            Source::Other => false,
        });
        walk.path.pop();
        if present {
            walk.checked.insert(cell);
        }
        present
    }

    /// The constant size shared by every possible allocation. Equal cell names alone
    /// would not suffice since a constructor can run with a different size each time.
    pub(super) fn common_length(&self, sites: &Sites, cell: SlotId) -> Option<SlotId> {
        let mut held = sites.named_allocations(cell);
        let &(source, value) = self.lengths.get(&held.next()?)?;
        (!sites.holds_outside_array(cell)
            && held.all(|site| {
                self.lengths
                    .get(&site)
                    .is_some_and(|(_, length)| *length == value)
            }))
        .then_some(source)
    }

    /// Whether every array the cell can hold has `length` elements or more.
    fn long_enough(&self, env: &Env, cell: SlotId, length: i32) -> bool {
        let mut held = env.sites.named_allocations(cell).peekable();
        env.sites.holds_outside_array(cell).not()
            && held.peek().is_some()
            && held.all(|site| {
                self.lengths
                    .get(&site)
                    .is_some_and(|(_, actual)| *actual >= length)
            })
    }

    /// Whether a write of `cell` runs before `at` of `block` on every path from an entry.
    fn written_before(&self, env: &Env, cell: SlotId, block: usize, at: usize) -> bool {
        self.written_on_paths(env, cell, block, at, true)
    }

    /// `written_before`, following the branch a flag takes once turned only if `by_flags`
    /// does not show the cell written wherever the flag is turned.
    fn written_on_paths(
        &self,
        env: &Env,
        cell: SlotId,
        block: usize,
        at: usize,
        by_flags: bool,
    ) -> bool {
        let Some(writes) = self.writes.get(&cell) else {
            return false;
        };
        if writes
            .iter()
            .any(|write| write.block == block && write.at < at)
        {
            return true;
        }
        !self.reached_unwritten(env, cell, writes, by_flags)[block]
    }

    /// The blocks that a path from an entry can enter with `cell` still unwritten.
    fn reached_unwritten(
        &self,
        env: &Env,
        cell: SlotId,
        writes: &[Write],
        by_flags: bool,
    ) -> Entered {
        if let Some(reached) = self.reached.borrow().get(&(cell, by_flags)) {
            return Rc::clone(reached);
        }
        let writing: HashSet<usize> = writes.iter().map(|write| write.block).collect();
        let mut seen = vec![false; env.flow.successors.len()];
        // Whether the cell is written wherever the flag is turned, asked once per flag.
        let mut covered = HashMap::<SlotId, bool>::default();
        let mut stack: Vec<usize> = (0..env.flow.entered.len())
            .filter(|block| env.flow.entered[*block])
            .collect();
        while let Some(next) = stack.pop() {
            if std::mem::replace(&mut seen[next], true) || writing.contains(&next) {
                continue;
            }
            // Why only a branch to two blocks: a jump to the block that follows has both its
            // edges there, which is reached either way.
            let successors = &env.flow.successors[next];
            // The value of a branch's flag that no path brings here with the cell unwritten.
            let shown = (by_flags
                && matches!(successors[..], [fallthrough, target] if fallthrough != target))
            .then(|| self.tests.get(&next))
            .flatten()
            .and_then(|cell_tested| {
                let flag = self.flags.get(cell_tested)?;
                covered
                    .entry(*cell_tested)
                    .or_insert_with(|| {
                        flag.turns
                            .iter()
                            .all(|(block, at)| self.written_on_paths(env, cell, *block, *at, false))
                    })
                    .then_some(!flag.starts)
            });
            // A true test falls through to the next block; a false one jumps.
            stack.extend(
                successors
                    .iter()
                    .filter(|successor| shown != Some(**successor == next + 1)),
            );
        }
        let seen = Rc::new(seen);
        self.reached
            .borrow_mut()
            .insert((cell, by_flags), Rc::clone(&seen));
        seen
    }
}
