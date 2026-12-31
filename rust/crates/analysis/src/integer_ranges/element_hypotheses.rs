//! The element hypotheses of the families of arrays of Numbers: the range every element of a family
//! is assumed to lie in, until a later solve has proved it. They are candidates of the same kind as
//! the ones in `field_invariants` (a greatest fixed point reached by removals and widenings), kept
//! in its `Store`; the solve of `integer_ranges` asks them what to assume and settles them against
//! the stores of the solve that used them.
//!
//! A family qualifies when no use of it escapes the model (`array_families::Families`), and every
//! element store keeps the invariant "the element is an integer in `R`, a subrange of Int32, and
//! never `-0`" assuming every element read of every family that qualifies keeps it. Such an
//! invariant is inductive, so it holds in every execution; it is found as a greatest fixpoint:
//!
//! 1. `R` starts as the join of the constants the first solve gives the stores, or as the zeros of
//!    an empty array when there is none (`State::Empty`, which waits a few solves for the families
//!    its stores read), and a store outside Int32 refuses the family.
//! 2. The range solve runs again with the assumption that an element read of the family has range
//!    `R` when it is defined (a read can be `undefined`: a hole, or past the end).
//! 3. A store whose value is not within `R` and never `-0` fails its family: `R` widens to the whole
//!    Int32 range the first time, and the family is dropped after that or when the value has no
//!    range at all. Each family moves down this chain at most twice, so the loop ends. A family
//!    whose only fault is a store without a range waits while another family moves, because the
//!    range may come from a family not yet assumed; it is widened once none moves.
//!
//! Arrays of bigints go through the same loop with the safe integers in place of Int32 (an Int64
//! holds them) and no `-0`.
use super::Analysis;
use super::array_families::Families;
use super::element_cells::{self, Cells, Slot, Write};
use crate::hir::*;
use crate::integer_range::{IntegerKind, Range};
use crate::negative_zero;
use std::collections::BTreeMap;
use typeudon_hir::diagnostics::Diagnostics;
use typeudon_hir::{HashMap, HashSet};

fn whole() -> Range {
    Range {
        min: i64::from(i32::MIN),
        max: i64::from(i32::MAX),
        kind: IntegerKind::Number,
    }
}

/// The widest range a family of bigints may assume: the safe integers, which every range of a
/// bigint stays inside and an Int64 holds.
fn safe() -> Range {
    use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as EXACT;
    Range {
        min: -EXACT,
        max: EXACT,
        kind: IntegerKind::BigInt,
    }
}

/// The widest range a family of Numbers (`big` false) or bigints may assume.
fn widest(big: bool) -> Range {
    if big { safe() } else { whole() }
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    /// No store has been seen: the family is assumed to hold only zeros, as an empty array grown by
    /// the first stores, and the next state is the join of what those stores ranged. Why not the
    /// join of the first solve's ranges: a store computed from the elements themselves was ranged
    /// under elements nothing had assumed, so it is as wide as its arithmetic allows (a square
    /// turned into a row and a column of another form spans a quarter of Int32), where a family
    /// that grows from the empty array settles on the stores' real range. The count is how many
    /// solves a store without a range has waited for the families it reads; after `PROBES` the
    /// whole range is assumed once (`OPEN`), and a store still without a range, or one outside Int32,
    /// drops the family.
    /// Why a bounded wait and not one until no family moves: the unbounded wait kept families that
    /// the bounded one drops, and the code of a flattening loop grew from it.
    Empty(u8),
    /// The join of the ranges the stores had in the solve before, and how many times it grew.
    Joined(Range, u8),
    Widened,
    Dropped,
}

impl State {
    /// The range assumed for the elements of a family of Numbers, or of a typed array, whose
    /// element type's range `typed` is.
    fn range(self, typed: Option<Range>, big: bool) -> Option<Range> {
        match self {
            Self::Joined(range, _) => Some(range),
            Self::Widened if typed.is_some() => typed,
            Self::Empty(OPEN..) => Some(widest(big)),
            Self::Empty(_) => Some(Range {
                min: 0,
                max: 0,
                kind: widest(big).kind,
            }),
            Self::Widened => Some(widest(big)),
            Self::Dropped => None,
        }
    }
}

/// What a typed array of element range `all` holds of a value in `stored`.
fn converted(stored: Range, all: Range) -> Range {
    if stored.min >= all.min && stored.max <= all.max {
        stored
    } else {
        all
    }
}

/// How many times a joined range may grow before it widens to Int32. A range that grows without
/// end (a counter) reaches Int32 in few rounds this way instead of one step per value.
const GROWTH: u8 = 3;

/// How many solves an empty family waits for the families its stores read to settle before it is
/// assumed over the whole range.
const PROBES: u8 = 3;

/// The `Empty` count of the solve that assumes the whole range, after the probes found no range.
const OPEN: u8 = PROBES + 1;

/// What the stores of a family did in a solve that assumed `assumed`.
#[derive(Default)]
struct Stores {
    /// The join of the ranges of the stores that run.
    grown: Option<Range>,
    /// A store outside Int32, or that may be `-0`: no assumption holds it.
    refused: bool,
    /// A store the solve gave no range: it may be code the solve skips, not code that is dead.
    unknown: bool,
}

impl Stores {
    /// `dead` is whether the solve proved the store unreachable, by a branch whose condition rules
    /// it out. Such a store stays dead when the assumptions hold: the first store to break the
    /// invariant would have to run after only invariant-keeping steps, which never reach it. Why a
    /// store without a range is not dead for that alone: the solve also skips code it does not model.
    /// A store into a typed array keeps the value converted to the element type, so a value
    /// outside the type's range `all` stores something in it and never refuses the family.
    fn add_typed(&mut self, stored: Option<Range>, dead: bool, all: Range) {
        match stored {
            _ if dead => {}
            Some(stored) => {
                let stored = converted(stored, all);
                self.grown = Some(self.grown.map_or(stored, |grown| grown.join(stored)));
            }
            None => self.unknown = true,
        }
    }
    fn add(&mut self, stored: Option<Range>, dead: bool, unshown: bool, big: bool) {
        let widest = widest(big);
        match stored {
            // A dead store never writes, so neither its range nor its sign matters.
            _ if dead => {}
            Some(stored) if !unshown && stored.min >= widest.min && stored.max <= widest.max => {
                self.grown = Some(self.grown.map_or(stored, |grown| grown.join(stored)));
            }
            Some(_) => self.refused = true,
            None => self.unknown = true,
        }
    }
    /// The state of a typed array family for the next solve: the range grows to the stores, and
    /// the wider range is the element type's. `None` while a store has no range and nothing has grown, which
    /// `settle` decides once it knows whether another family still moves.
    fn next_typed(&self, state: State, assumed: Range) -> Option<State> {
        let grown = self.grown.unwrap_or(assumed);
        let inside = grown.min >= assumed.min && grown.max <= assumed.max;
        match state {
            State::Joined(..) if inside && !self.unknown => Some(state),
            State::Joined(..) if inside => None,
            State::Joined(_, count) if count < GROWTH => {
                Some(State::Joined(assumed.join(grown), count + 1))
            }
            _ => Some(State::Widened),
        }
    }
    /// Whether a joined family keeps its state while another family may still move: some store
    /// has no range yet but the ones that have stay inside the assumption. Why: the missing range
    /// can come from a family a store reads that is not settled, which a later solve gives it,
    /// and widening now would fix the family at the whole range for good. `settle` widens it
    /// once no family moves.
    fn waits(&self, state: State, assumed: Range) -> bool {
        let grown = self.grown.unwrap_or(assumed);
        match state {
            State::Joined(..) => {
                self.unknown
                    && !self.refused
                    && grown.min >= assumed.min
                    && grown.max <= assumed.max
            }
            _ => false,
        }
    }
    /// The state for the next solve. Why an unknown store is tolerated while the range grows: code
    /// the solve skips under the current assumption (a move no piece can make while every cell is
    /// empty) is reached under a larger one. It never survives into an accepted state.
    fn next(&self, state: State, assumed: Range, held_back: bool) -> State {
        if let State::Empty(tries) = state {
            return match self.grown {
                Some(grown) if !self.refused && !self.unknown => State::Joined(grown, 0),
                _ if !self.refused && tries < PROBES => State::Empty(tries + 1),
                _ if tries < OPEN => State::Empty(OPEN),
                // The whole range did not hold either: a store that has no range under it, or one
                // outside Int32, leaves nothing to assume.
                _ if self.refused || self.unknown => State::Dropped,
                _ => state,
            };
        }
        let grown = self.grown.unwrap_or(assumed);
        let inside = grown.min >= assumed.min && grown.max <= assumed.max;
        if held_back
            && !self.refused
            && let State::Joined(_, count) = state
        {
            return State::Joined(assumed.join(grown), count);
        }
        if self.refused || (!self.unknown && inside) {
            // The stores under an assumption that keeps them are what a narrower assumption would
            // hold too, so the range settles on them: the first solve's range can be wider than
            // the stores it made once correlated locals are known.
            return match state {
                State::Joined(held, count) if !self.refused && grown != held && count < GROWTH => {
                    State::Joined(grown, count + 1)
                }
                _ if self.refused => State::Dropped,
                _ => state,
            };
        }
        match state {
            State::Joined(_, count) if count < GROWTH && !inside => {
                State::Joined(assumed.join(grown), count + 1)
            }
            State::Joined(..) => State::Widened,
            _ => State::Dropped,
        }
    }
}

/// What is assumed of one family.
struct Entry {
    /// The family's index in `Families`, whose facts it is judged by.
    family: usize,
    state: State,
    /// A store by position of the last solve may have landed past the end of its array and left a
    /// hole. A family starts without that and gains it once, so the loop ends.
    gapped: bool,
    /// The cells of a family split into them (`element_cells`).
    cells: Option<Cells>,
}

/// The families still assumed to qualify, and the range assumed for each, by the escape component
/// that names the family (`Families::keys`).
pub(crate) struct Candidates<'f> {
    families: &'f Families,
    entries: BTreeMap<u32, Entry>,
    /// The solves in which a cell moved. They count neither as the families' growth nor as
    /// their rounds, since the stores a family saw in them read cells that were not settled.
    cell_rounds: usize,
}

/// More rounds than a program needs: a round changes a family only when another one changed the
/// round before. A candidate left after them is dropped, which is always sound.
const ROUNDS: usize = 12;

/// What a store of `value` leaves in the element, from the range `held` the solve has for the
/// expression. An update's expression stands for its own store, and a postfix one evaluates to the
/// old element. Where that value is another store's too, the range covers both.
fn left_in_element(families: &Families, value: ExprId, held: Option<Range>) -> Option<Range> {
    let Some(&operator) = families.postfix.get(&value) else {
        return held;
    };
    // The postfix value is the old element, and the store is that element combined with one.
    let raised = held.and_then(|old| old.binary(operator, Range::number(1.0)?.cast(old.kind)?))?;
    match families.shared_stores.contains(&value) {
        true => raised.typed_join(held?),
        false => Some(raised),
    }
}

impl<'f> Candidates<'f> {
    pub(crate) fn new(
        families: &'f Families,
        first: &Analysis,
        relations: &[super::field_relations::Entry],
    ) -> Self {
        let counted: HashSet<_> = relations
            .iter()
            .filter_map(|entry| {
                let invariant = entry.invariant;
                if let super::field_relations::Bound::Length(array) = invariant.bound
                    && invariant.appended
                {
                    families.fields.get(&array).copied()
                } else {
                    None
                }
            })
            .collect();
        let entries = families
            .stores
            .iter()
            .zip(&families.typed)
            .enumerate()
            .map(|(family, (stores, typed))| {
                let state = if families.mixed[family] {
                    State::Dropped
                } else {
                    Self::start(families, family, stores, typed.is_some(), first)
                };
                (
                    families.keys[family],
                    Entry {
                        family,
                        state,
                        gapped: false,
                        cells: Cells::new(
                            families.cells[family],
                            families.stationary[family] && counted.contains(&family),
                        ),
                    },
                )
            })
            .collect();
        Self {
            families,
            entries,
            cell_rounds: 0,
        }
    }
    /// What is assumed of a family.
    fn entry(&self, family: usize) -> &Entry {
        &self.entries[&self.families.keys[family]]
    }
    /// The state a family starts from.
    fn start(
        families: &Families,
        family: usize,
        stores: &[ExprId],
        typed: bool,
        first: &Analysis,
    ) -> State {
        // A typed array starts as zeros, and the first solve's stores can only add to
        // that: the assumption grows from it until the stores keep it.
        if typed {
            if stores.is_empty() {
                return State::Widened;
            }
            return State::Joined(
                Range {
                    min: 0,
                    max: 0,
                    kind: IntegerKind::Number,
                },
                0,
            );
        }
        // A family nothing stores into holds whatever its allocations give, so no store
        // ranges it: it is assumed over the whole range, which nothing narrows.
        let mut exact: Option<Range> = None;
        for store in stores {
            let Some(range) = families.defined(family, *store, first) else {
                continue;
            };
            // A store outside Int32 drops the family only if it can run, which `verdict`
            // decides once the assumed solve says whether its branch is dead.
            let widest = widest(families.bigints[family]);
            if range.min < widest.min || range.max > widest.max {
                continue;
            }
            if range.min == range.max {
                exact = Some(exact.map_or(range, |exact| exact.join(range)));
            }
        }
        // Why the constants alone, and not the join of every store the first solve
        // ranged: a store computed from the elements themselves was ranged under elements
        // nothing had assumed, so it is as wide as its arithmetic allows (a square turned
        // into a row and a column of another form spans a quarter of Int32). A family that
        // starts there is consistent with its own stores and narrows by a fraction per
        // round, while one that grows from the constants or the empty array settles on the
        // stores' real range.
        exact.map_or(State::Empty(0), |exact| State::Joined(exact, 0))
    }
    /// The families no longer assumed, by key.
    pub(crate) fn dropped(&self) -> HashSet<u32> {
        self.entries
            .iter()
            .filter(|(_, entry)| matches!(entry.state, State::Dropped))
            .map(|(key, _)| *key)
            .collect()
    }
    /// Drops the families an earlier round of the caller dropped. Why it is sound: a drop only
    /// removes an assumption, and the next round has no more facts than the one that dropped them.
    pub(crate) fn drop_all(&mut self, dropped: &HashSet<u32>) {
        for key in dropped {
            if let Some(entry) = self.entries.get_mut(key) {
                entry.state = State::Dropped;
            }
        }
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.entries
            .values()
            .all(|entry| matches!(entry.state, State::Dropped))
    }
    /// The range of an element read, keyed by the array operand of the read.
    pub(crate) fn assumptions(&self) -> HashMap<ExprId, Range> {
        self.families
            .operands
            .iter()
            .filter_map(|(expr, family)| {
                let typed = self.families.typed[*family];
                let state = self.entry(*family).state;
                // A typed family at its element type's range says what the default does.
                if typed.is_some() && state == State::Widened {
                    return None;
                }
                let big = self.families.bigints[*family];
                Some((*expr, state.range(typed, big)?))
            })
            .collect()
    }
    /// The cells of the families still assumed that are split into them, keyed by the array
    /// operand of a read.
    pub(crate) fn cell_assumptions(&self) -> HashMap<ExprId, element_cells::Ranges> {
        let split: BTreeMap<usize, element_cells::Ranges> = self
            .entries
            .values()
            .filter(|entry| !matches!(entry.state, State::Dropped))
            .filter_map(|entry| Some((entry.family, entry.cells.as_ref()?.assumed())))
            .filter(|(_, cells)| cells.iter().any(Option::is_some))
            .collect();
        self.families
            .operands
            .iter()
            .filter_map(|(expr, family)| Some((*expr, split.get(family)?.clone())))
            .collect()
    }
    /// Whether the solve proved the store of `value` unreachable.
    fn dead(&self, value: ExprId, solved: &Analysis) -> bool {
        self.families
            .guards
            .get(&value)
            .is_some_and(|guards| guards.iter().any(|guard| solved.dead_branch(*guard)))
    }
    /// What the store of `value` by the family `family` did in a solve.
    fn write(&self, family: usize, value: ExprId, solved: &Analysis) -> Write {
        let slot = self.families.slots[&value];
        let held = self.families.defined_in_cell(family, value, solved);
        let stored = left_in_element(self.families, value, held);
        Write {
            slot,
            value: stored,
            index: match slot {
                Slot::Index(index) => solved.get(index),
                Slot::At(_) | Slot::Initial | Slot::All => None,
            },
        }
    }
    /// Checks the cells of every split family against the solve that assumed them. Whether an
    /// assumption changed.
    fn settle_cells(&mut self, solved: &Analysis, strict: bool) -> bool {
        let writes: Vec<(u32, Vec<Write>)> = self
            .entries
            .iter()
            .filter(|(_, entry)| entry.cells.is_some() && !matches!(entry.state, State::Dropped))
            .map(|(key, entry)| {
                let writes = self.families.stores[entry.family]
                    .iter()
                    .filter(|value| !self.dead(**value, solved))
                    .map(|value| self.write(entry.family, *value, solved))
                    .collect();
                (*key, writes)
            })
            .collect();
        let mut changed = false;
        for (key, writes) in writes {
            if let Some(cells) = self
                .entries
                .get_mut(&key)
                .and_then(|entry| entry.cells.as_mut())
            {
                changed |= if self.cell_rounds >= element_cells::CUTOFF {
                    cells.widen()
                } else {
                    cells.settle(&writes, strict)
                };
            }
        }
        changed
    }
    /// The array operands of the families still assumed that no store leaves a hole or an
    /// `undefined` in: every
    /// position below the length of such an array holds an element. Appending and a store by
    /// position inside the length keep it so; `settle` checks the second against the solve.
    pub(crate) fn dense_operands(&self) -> HashSet<ExprId> {
        self.families
            .operands
            .iter()
            .filter(|(_, family)| {
                let entry = self.entry(**family);
                !self.families.holey[**family]
                    && !entry.gapped
                    && self.families.typed[**family].is_none()
                    && !self.families.rows[**family]
                    && entry
                        .state
                        .range(None, self.families.bigints[**family])
                        .is_some()
            })
            .map(|(expr, _)| *expr)
            .collect()
    }
    /// The number of elements the arrays read through each array operand have at least, for the
    /// families still assumed whose arrays are literals nothing shortens: every position below it
    /// holds an element.
    pub(crate) fn prefix_operands(&self) -> HashMap<ExprId, u32> {
        self.families
            .operands
            .iter()
            .filter(|(_, family)| {
                self.families.prefix[**family] > 0
                    && self.families.typed[**family].is_none()
                    && !self.families.bigints[**family]
                    && self.entry(**family).state.range(None, false).is_some()
            })
            .map(|(expr, family)| (*expr, self.families.prefix[*family]))
            .collect()
    }
    /// The stores of the families still assumed, whose never being `-0` `settle` needs.
    pub(crate) fn stores(&self) -> HashSet<ExprId> {
        self.entries
            .values()
            // A bigint has no `-0`, so its stores need no check.
            .filter(|entry| {
                self.families.typed[entry.family].is_none()
                    && !self.families.bigints[entry.family]
                    && !matches!(entry.state, State::Dropped)
            })
            .flat_map(|entry| self.families.stores[entry.family].iter().copied())
            // A postfix update stores the old element plus or minus one, never `-0`, though its
            // own value may be the old one, which another store may take.
            .filter(|store| {
                !self.families.postfix.contains_key(store)
                    || self.families.shared_stores.contains(store)
            })
            .collect()
    }
    /// Checks the stores of every family against the solve that assumed them, and widens or drops
    /// the families a store breaks. `round` counts the solves in which the families settled. Whether
    /// anything changed.
    pub(crate) fn settle(
        &mut self,
        solved: &Analysis,
        zero: &negative_zero::Analysis,
        round: usize,
    ) -> bool {
        let cells_moved = self.settle_cells(solved, false);
        let round = round.saturating_sub(self.cell_rounds);
        let mut changed = cells_moved;
        // The families whose stores the solve could not range, which wait while another family moves.
        let mut waiting = Vec::new();
        for (key, entry) in &mut self.entries {
            let index = entry.family;
            let state = &mut entry.state;
            let stores = &self.families.stores[index];
            let typed = self.families.typed[index];
            let big = self.families.bigints[index];
            let Some(assumed) = state.range(typed, big) else {
                continue;
            };
            let next = if round >= ROUNDS {
                State::Dropped
            } else {
                let mut found = Stores::default();
                for store in stores {
                    let dead = self.families.guards.get(store).is_some_and(|guards| {
                        guards.iter().any(|guard| solved.dead_branch(*guard))
                    });
                    let update = self.families.updates.contains(store);
                    if let Some(all) = typed {
                        // A typed store wraps, so an update leaves a value of the type whatever
                        // it adds to.
                        let stored = if update {
                            Some(all)
                        } else {
                            solved.get(*store)
                        };
                        found.add_typed(stored, dead, all);
                    } else {
                        let stored = self.families.defined(index, *store, solved);
                        let stored = left_in_element(self.families, *store, stored);
                        found.add(stored, dead, !big && zero.unshown(*store), big);
                    }
                }
                if typed.is_some() {
                    match found.next_typed(*state, assumed) {
                        Some(next) => next,
                        None => {
                            waiting.push(*key);
                            *state
                        }
                    }
                } else if found.waits(*state, assumed) {
                    waiting.push(*key);
                    *state
                } else {
                    found.next(*state, assumed, cells_moved)
                }
            };
            changed |= *state != next;
            *state = next;
        }
        // Why a store by position is judged by this solve: the room it has in its array was
        // derived under the assumption that every family is dense, which this check keeps.
        // A stored value whose range holds only where it is defined may be `undefined`: an element
        // read again after its array was emptied, which its type still calls a number.
        for entry in self.entries.values_mut() {
            if !entry.gapped
                && !matches!(entry.state, State::Dropped)
                && (self.families.positional[entry.family]
                    .iter()
                    .any(|array| !solved.stored_inside_prefix(*array))
                    || self.families.typed[entry.family].is_none()
                        && self.families.stores[entry.family]
                            .iter()
                            .any(|store| solved.only_when_defined(*store)))
            {
                entry.gapped = true;
                changed = true;
            }
        }
        let strict_moved = !changed && self.settle_cells(solved, true);
        changed |= strict_moved;
        self.cell_rounds += usize::from(cells_moved || strict_moved);
        // A store without a range may be code the assumption of another family rules out. Only
        // when no family moves is it code the solve cannot range at all, and then a typed family
        // holds any value of its type.
        if !changed && !waiting.is_empty() {
            for key in waiting {
                if let Some(entry) = self.entries.get_mut(&key) {
                    entry.state = State::Widened;
                }
            }
            changed = true;
        }
        changed
    }
    /// `--why`: the families the settle loop dropped, which the poisoning pass let through, each
    /// at its allocations with the first stored value the final solve could not keep inside Int32.
    pub(crate) fn report_dropped(&self, solved: &Analysis, diagnostics: &Diagnostics) {
        if !diagnostics.missed.enabled() {
            return;
        }
        for entry in self.entries.values() {
            let family = entry.family;
            if !matches!(entry.state, State::Dropped) || self.families.typed[family].is_some() {
                continue;
            }
            let big = self.families.bigints[family];
            let whole = widest(big);
            let culprit = self.families.stores[family]
                .iter()
                // A store in a dead branch never ran, so `settle` ignored it too.
                .filter(|store| {
                    !self
                        .families
                        .guards
                        .get(store)
                        .is_some_and(|guards| guards.iter().any(|guard| solved.dead_branch(*guard)))
                })
                .find_map(|store| {
                    let stored = match big {
                        true => solved.bigint(*store),
                        false => solved.get(*store),
                    };
                    match left_in_element(self.families, *store, stored) {
                        None => Some((*store, "has no proven range".to_owned())),
                        Some(range) if range.min < whole.min || range.max > whole.max => Some((
                            *store,
                            format!(
                                "ranges over [{}, {}], outside {}",
                                range.min,
                                range.max,
                                if big { "the safe integers" } else { "Int32" }
                            ),
                        )),
                        Some(_) => None,
                    }
                });
            let because = culprit
                .as_ref()
                .and_then(|(store, _)| self.families.store_origins.get(store).copied());
            let reason = match (&culprit, big) {
                (Some((_, what)), true) => {
                    format!("bigint array not held as Int64: a value stored into it {what}")
                }
                (Some((_, what)), false) => {
                    format!("number array not held as Int32: a value stored into it {what}")
                }
                (None, true) => "bigint array not held as Int64: its stored values do not settle \
                                 on a range inside the safe integers, or it has a hole"
                    .to_owned(),
                (None, false) => "number array not held as Int32: its stored values do not \
                                  settle on a range inside Int32, or one may be `-0`"
                    .to_owned(),
            };
            for (expr, id) in &self.families.allocations {
                if *id != family {
                    continue;
                }
                if let Some(origin) = self.families.allocation_origins.get(expr) {
                    diagnostics
                        .missed
                        .record("int32-array", *origin, reason.clone(), because);
                }
            }
        }
    }
    /// The ranges of the families that stay assumed, by family.
    pub(crate) fn ranges(&self) -> Vec<Option<Range>> {
        let mut ranges = vec![None; self.families.keys.len()];
        for entry in self.entries.values() {
            let (typed, big) = (
                self.families.typed[entry.family].is_some(),
                self.families.bigints[entry.family],
            );
            // The ranges of a typed array feed the solve but are no backing decision.
            ranges[entry.family] = entry.state.range(None, big).filter(|_| !typed);
        }
        ranges
    }
}
