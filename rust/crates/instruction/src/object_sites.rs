//! Which cells can hold the same array: the allocation sites an object-array cell can refer to.
//!
//! `object_array_forward` has to assume that any two array cells may be one object. A loop that
//! stores into one array (a sparse store that grows it) would then keep every descriptor load of
//! every other array in the loop. This analysis names the allocations (`__ctor__`) whose objects a
//! cell can hold, flow-insensitively over the whole program, so two cells that share no allocation
//! are known to be different objects.
//!
//! A reference that reaches the program from outside (an exported cell, the result of an extern
//! this analysis does not model) is `TOP`, and a site that an unmodelled extern or an exported
//! cell receives has escaped: the outside can store anything into it, and it may be what a `TOP`
//! cell holds. A site that has not escaped is held only by cells the program names, so no `TOP`
//! cell is one of its objects.
//!
//! Why a budget: the sets are field-insensitive (one contents set per site), and a program whose
//! arrays all feed each other would make the fixpoint cost more than the loop it serves; the
//! caller then keeps what it kept before.
use super::facts::effect;
use super::flow::groups;
use super::site_set::SiteSet as Set;
use super::*;
use typeudon_externs::KnownExtern;

/// The number of an array from outside; the allocations are numbered from 1 in the order of the code.
const TOP: u32 = 0;
/// Passes over the constraints before the analysis gives up.
const MAX_PASSES: usize = 48;
/// Set elements the fixpoint may touch before the analysis gives up, so that the cost of the
/// analysis is bounded by the size of the program and not by how its sets grow.
const MAX_WORK: usize = 20_000_000;

enum Constraint {
    Copy(usize, usize),
    /// `result` receives the contents of every array in `array`.
    Load {
        array: usize,
        result: usize,
    },
    /// Every array in `array` receives `value`.
    Store {
        array: usize,
        value: usize,
    },
    /// An extern this analysis does not model takes the cell.
    Escape(usize),
    /// An extern this analysis does not model writes the cell.
    Unknown(usize),
}

/// What a call does to the elements of the object arrays there are when it runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArrayWrite {
    Nothing,
    /// It stores the element of `array` at `index`.
    Element {
        array: SlotId,
        index: SlotId,
    },
    Anything,
}

/// Why a contained extern whose cells all have plain types writes nothing: it is given no
/// reference through which an object array could be reached.
pub(crate) fn array_write(
    signature: &str,
    pushed: &[SlotId],
    plain: impl Fn(SlotId) -> bool,
) -> ArrayWrite {
    let row = effect(signature);
    if row.leaves_object_arrays || row.allocates {
        return ArrayWrite::Nothing;
    }
    match pushed {
        [array, index, _] if row.array_store => ArrayWrite::Element {
            array: *array,
            index: *index,
        },
        _ if row.leaf && pushed.iter().all(|slot| plain(*slot)) => ArrayWrite::Nothing,
        _ => ArrayWrite::Anything,
    }
}

/// Whether a store of an element can change what a load answers. Each element is the array cell
/// and the index where that is one constant. No array has one element at two indices; without
/// `sites`, any two cells may hold one array.
pub(crate) fn store_may_change(
    sites: Option<&Sites>,
    (stored, stored_at): (SlotId, Option<i32>),
    (loaded, loaded_at): (SlotId, Option<i32>),
) -> bool {
    if matches!((stored_at, loaded_at), (Some(a), Some(b)) if a != b) {
        return false;
    }
    sites.is_none_or(|sites| sites.may_alias(stored, loaded))
}

pub struct Sites {
    cells: Vec<Set>,
    escaped: Set,
    /// Where the allocation of each number is made; the entry of `TOP` is unused.
    allocations: Vec<usize>,
}

impl Sites {
    /// `None` where the code has a frame operation or an instruction group this analysis does not
    /// read, or where the fixpoint exceeds its budget.
    pub fn analyze(
        code: &[Instruction],
        heap: &[HeapSlot],
        exported: &HashSet<&str>,
        extern_inputs: &HashMap<String, usize>,
    ) -> Option<Sites> {
        Self::analyze_within(code, heap, exported, extern_inputs, MAX_WORK)
    }

    fn analyze_within(
        code: &[Instruction],
        heap: &[HeapSlot],
        exported: &HashSet<&str>,
        extern_inputs: &HashMap<String, usize>,
        max_work: usize,
    ) -> Option<Sites> {
        let mut covered = HashSet::<usize>::default();
        let mut constraints = Vec::<Constraint>::new();
        let mut cells = vec![Set::default(); heap.len()];
        let mut allocations = vec![usize::MAX];
        for group in groups(code, 0..code.len(), extern_inputs) {
            covered.insert(group.end);
            let pushed: Vec<usize> = (group.start..group.end)
                .filter_map(|at| match code[at] {
                    Instruction::Push(slot) => Some(slot.0),
                    _ => None,
                })
                .collect();
            match &code[group.end] {
                Instruction::Copy => {
                    constraints.push(Constraint::Copy(group.reads[0].0, group.writes[0].0));
                }
                Instruction::Extern(signature, _) => {
                    let name = signature.as_str();
                    if (name == KnownExtern::ObjectCtor.signature() || effect(name).allocates)
                        && !pushed.is_empty()
                    {
                        cells[*pushed.last()?].insert(allocations.len() as u32);
                        allocations.push(group.end);
                    } else if name == KnownExtern::ObjectGet.signature() && pushed.len() == 3 {
                        constraints.push(Constraint::Load {
                            array: pushed[0],
                            result: pushed[2],
                        });
                    } else if name == KnownExtern::ObjectSet.signature() && pushed.len() == 3 {
                        constraints.push(Constraint::Store {
                            array: pushed[0],
                            value: pushed[2],
                        });
                    } else if matches!(
                        KnownExtern::of(name),
                        Some(KnownExtern::ReferenceEquals) | Some(KnownExtern::ObjectLength)
                    ) {
                        // Why not an escape: the test and the length read an array without
                        // storing it anywhere, and what they return is a boolean or a number.
                    } else if !pushed.iter().all(|slot| heap[*slot].ty.is_plain()) {
                        let reads = group.reads.iter().map(|slot| slot.0);
                        constraints.extend(reads.map(Constraint::Escape));
                        constraints
                            .extend(group.writes.iter().map(|slot| Constraint::Unknown(slot.0)));
                    }
                }
                _ => {}
            }
        }
        for instruction in code {
            match instruction {
                Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => return None,
                _ => {}
            }
        }
        // A group is read for every extern the pass can parse; an extern outside one writes cells
        // nobody can name.
        if code.iter().enumerate().any(|(at, instruction)| {
            matches!(instruction, Instruction::Extern(..) | Instruction::Copy)
                && !covered.contains(&at)
        }) {
            return None;
        }
        let mut escaped = Set::default();
        for (index, slot) in heap.iter().enumerate() {
            if exported.contains(slot.symbol.as_str()) {
                constraints.push(Constraint::Unknown(index));
                constraints.push(Constraint::Escape(index));
            }
        }
        let mut contents = vec![Set::default(); allocations.len()];
        // Why a constraint is skipped when its inputs are unchanged: every pass would otherwise
        // redo the whole union work of the previous one, and the sets of a large program are
        // thousands wide. An input is a set that only grows, so its length says whether it changed;
        // `epoch` counts the growth of `contents` and `escaped`, which a load reads in bulk.
        let mut seen = vec![(usize::MAX, usize::MAX); constraints.len()];
        let mut epoch = 0usize;
        let mut escaped_seen = (usize::MAX, usize::MAX);
        let mut work = 0usize;
        let mut changed = true;
        let mut passes = 0;
        while changed {
            passes += 1;
            if passes > MAX_PASSES || work > max_work {
                return None;
            }
            changed = false;
            for (constraint, seen) in constraints.iter().zip(&mut seen) {
                if work > max_work {
                    return None;
                }
                match constraint {
                    Constraint::Copy(from, to) => {
                        let stamp = (cells[*from].len(), 0);
                        if *seen == stamp {
                            continue;
                        }
                        *seen = stamp;
                        let add = cells[*from].clone();
                        work += add.len();
                        changed |= cells[*to].extend(&add);
                    }
                    Constraint::Load { array, result } => {
                        let stamp = (cells[*array].len(), epoch);
                        if *seen == stamp {
                            continue;
                        }
                        *seen = stamp;
                        let mut add = Set::default();
                        for site in cells[*array].iter() {
                            if site == TOP {
                                add.insert(TOP);
                            } else {
                                let held = &contents[site as usize];
                                work += held.len();
                                add.extend(held);
                            }
                        }
                        work += cells[*array].len();
                        changed |= cells[*result].extend(&add);
                    }
                    Constraint::Store { array, value } => {
                        let stamp = (cells[*array].len(), cells[*value].len());
                        if *seen == stamp {
                            continue;
                        }
                        *seen = stamp;
                        let add = cells[*value].clone();
                        let into = cells[*array].clone();
                        work += into.len() * add.len().max(1);
                        for site in into.iter() {
                            let grew = if site == TOP {
                                // An array from outside may be anything reachable from outside.
                                escaped.extend(&add)
                            } else {
                                contents[site as usize].extend(&add)
                            };
                            epoch += usize::from(grew);
                            changed |= grew;
                        }
                    }
                    Constraint::Escape(cell) => {
                        let stamp = (cells[*cell].len(), 0);
                        if *seen == stamp {
                            continue;
                        }
                        *seen = stamp;
                        let add = cells[*cell].clone();
                        work += add.len();
                        let grew = escaped.extend(&add);
                        epoch += usize::from(grew);
                        changed |= grew;
                    }
                    Constraint::Unknown(cell) => {
                        changed |= cells[*cell].insert(TOP);
                    }
                }
            }
            // What an escaped site holds is what the outside stored, and what it reaches escapes.
            // The stamp is taken before the closure: a site that it adds is processed on the next
            // pass, which the changed stamp forces.
            let stamp = (escaped.len(), epoch);
            if escaped_seen != stamp {
                escaped_seen = stamp;
                let sites: Vec<u32> = escaped.iter().filter(|site| *site != TOP).collect();
                for site in sites {
                    let held = &mut contents[site as usize];
                    let mut grew = held.insert(TOP);
                    let add = held.clone();
                    work += add.len();
                    grew |= escaped.extend(&add);
                    epoch += usize::from(grew);
                    changed |= grew;
                }
            }
        }
        Some(Sites {
            cells,
            escaped,
            allocations,
        })
    }

    /// Whether the cell may hold an array from outside the program.
    pub fn holds_outside_array(&self, cell: SlotId) -> bool {
        self.cells[cell.0].contains(TOP)
    }

    /// The allocations the cell can hold, leaving out an array from outside: such an array is
    /// none of the arrays of an allocation that has not escaped.
    pub fn named_allocations(&self, cell: SlotId) -> impl Iterator<Item = usize> + '_ {
        self.cells[cell.0]
            .iter()
            .filter(|site| *site != TOP)
            .map(|site| self.allocations[site as usize])
    }

    /// Whether an array the cell can hold has reached something the analysis does not read, which
    /// may store into it.
    pub fn has_escaped(&self, cell: SlotId) -> bool {
        self.cells[cell.0].intersects(&self.escaped)
    }

    /// Whether code that is not shown the cell can hold the array in it.
    pub(crate) fn reached_from_outside(&self, cell: SlotId) -> bool {
        self.cells[cell.0].contains(TOP) || self.has_escaped(cell)
    }

    /// Whether the two cells can hold one array.
    pub fn may_alias(&self, a: SlotId, b: SlotId) -> bool {
        if a == b {
            return true;
        }
        let (left, right) = (&self.cells[a.0], &self.cells[b.0]);
        let reaches = |holder: &Set, other: &Set| {
            holder.contains(TOP) && (other.contains(TOP) || other.intersects(&self.escaped))
        };
        left.intersects(right) || reaches(left, right) || reaches(right, left)
    }
}
