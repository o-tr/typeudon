//! What the elements of an array hold where the function being walked has just replaced them.
//!
//! ```ts
//! for (let i = 0; i < 16; i++) counts[i] = 0;
//! for (const code of codes) counts[code] = (counts[code] ?? 0) + 1;
//! ```
//!
//! A table kept in a field, or handed in as a parameter, holds what an earlier call left there, so
//! it has no hull (`elements`) where the function starts. Once every position below `end` has been
//! stored to, those positions hold only what these stores put there: the hull of the stored values
//! is then the hull of the positions below `end`, and it follows the later stores as the hull of
//! an array allocated here does. `State::replaced` holds `end`, and a read has the hull only at an
//! index that is below it.
//!
//! How far a loop has stored without a gap is the term `Term::Covered` of
//! `ArrayId::Overwritten`, which the search of the loop proves as it does the present prefix of a
//! new array (`coverage`).
//!
//! `State::replaced` never falls while its reference names one array: the head of an enclosing
//! loop may hold a hull for the positions it had there, which an edge back with a hull for fewer
//! positions would not keep.
use super::array_families::Families;
use super::coverage::{ArrayId, Frontier, fills_whole};
use super::elements::{ElementKind, key};
use super::relations::{DEPTH, Form, Term};
use super::*;
use crate::effects::{array_change, reads_only};
use lengths::Reference;
use typeudon_hir::actions::AssignedLocals;

/// The end of a hull that holds for every element of its array, however long that is.
const WHOLE: i64 = i64::MAX;

/// A place whose array the walk follows while a loop replaces its elements.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(super) enum Slot {
    Local(BindingId),
    /// A field of `this`.
    Own(ShapeId, FieldId),
}

impl Slot {
    pub(super) fn of(reference: &Reference) -> Option<Self> {
        match reference {
            Reference::Local(id) => Some(Self::Local(*id)),
            Reference::Field(receiver, shape, field) if **receiver == Reference::This => {
                Some(Self::Own(*shape, *field))
            }
            Reference::Field(..)
            | Reference::Module(_)
            | Reference::This
            | Reference::Behavior(_)
            | Reference::Row(..)
            | Reference::Entry(_) => None,
        }
    }
}

/// The array operands of the stores and fills whose array the function changes through this one
/// name alone, so that a walk of the function sees every change but those of the code it calls.
///
/// Why the families of arrays answer for the other names: two operands of different families
/// never name one array, and an operand whose array the model cannot follow has no family.
/// Why not a local array that is private (`Names::holds_only`): its hull starts at its allocation
/// and holds for the whole array.
pub(super) fn operands(
    program: &Program,
    families: &Families,
    private: &HashMap<Reference, ElementKind>,
    effects: &write_effects::Analysis,
    exempt: impl Fn(ExprId) -> bool,
) -> HashSet<ExprId> {
    #[derive(Default)]
    struct Changes {
        /// The array operand of each change, with its name where it has one.
        arrays: Vec<(ExprId, Option<Reference>)>,
    }
    impl Visit for Changes {
        fn expr(&mut self, expr: &Expr) {
            if let Some(named) = array_change(expr).named {
                self.arrays.push((named.array.id, key(named.array)));
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut found = HashSet::default();
    for (id, function) in &program.functions {
        let Some(written) = effects.get(*id) else {
            continue;
        };
        let mut changes = Changes::default();
        visit::function(&mut changes, function);
        let mut assigned = AssignedLocals::default();
        visit::function(&mut assigned, function);
        // The one name each family is changed through, `None` once there are two.
        let mut names: HashMap<usize, Option<&Reference>> = HashMap::default();
        let mut unknown = false;
        for (array, name) in &changes.arrays {
            match families.operands.get(array) {
                Some(family) => {
                    names
                        .entry(*family)
                        .and_modify(|held| *held = held.filter(|held| Some(*held) == name.as_ref()))
                        .or_insert(name.as_ref());
                }
                None => unknown |= !exempt(*array),
            }
        }
        if unknown {
            continue;
        }
        for (array, name) in &changes.arrays {
            let (Some(name), Some(family)) = (name, families.operands.get(array)) else {
                continue;
            };
            let stable = match Slot::of(name) {
                Some(Slot::Local(id)) => !assigned.0.contains(&id) && !private.contains_key(name),
                // A constructor gives the field its array.
                Some(Slot::Own(..)) => {
                    function.kind != CallableKind::Constructor && !written.touches(name)
                }
                None => false,
            };
            let numbers = families.typed[*family].is_none()
                && !families.mixed[*family]
                && !families.bigints[*family];
            if stable && numbers && names[family].is_some() {
                found.insert(*array);
            }
        }
    }
    found
}

/// An array a loop may replace the elements of, from the position `start` on.
pub(super) struct Replacing {
    reference: Reference,
    slot: Slot,
    start: i64,
    /// The hull of the positions below `start`, where that is past the first.
    before: Option<Range>,
    values: Vec<ExprId>,
}

/// The plain stores of a loop, by the name of the array.
#[derive(Default)]
struct Stores<'e> {
    plain: Vec<(Reference, &'e Expr, &'e Expr, &'e Expr)>,
    other: HashSet<Reference>,
}

impl<'e> Stores<'e> {
    fn collect(&mut self, child: visit::Child<'e>) {
        match child {
            visit::Child::Expr(expr) => {
                if let Some(write) = expr.write()
                    && let Some(value) = write.stored
                    && let Some((array, index)) = write.target.index_operands()
                    && let Some(reference) = key(array)
                {
                    self.plain.push((reference, array, index, value));
                } else if let Some(named) = array_change(expr).named
                    && let Some(reference) = key(named.array)
                {
                    self.other.insert(reference);
                }
                visit::for_each_expr_child(expr, |child| self.collect(child));
            }
            visit::Child::Stmt(stmt) => {
                visit::for_each_stmt_child(stmt, |child| self.collect(child));
            }
            visit::Child::Place(place) => {
                visit::for_each_place_child(place, |child| self.collect(child));
            }
        }
    }
}

impl State {
    /// A state that knows nothing but how far the elements of each array have been replaced,
    /// which must not fall (see the module).
    pub(super) fn forgotten(&self) -> Self {
        Self {
            replaced: self.replaced.clone(),
            ..Self::default()
        }
    }
}

impl Walk<'_> {
    /// Gives the positions of `reference` below `end` the hull `hull`, unless a hull was held for
    /// more of them.
    ///
    /// Why the margins above the elements go: they are of values read before, and a hull that
    /// starts again may be lower than those were (`p[1] + p.fill(0).length`). The relations over
    /// the elements go with the old hull.
    fn replace_elements(
        &mut self,
        reference: &Reference,
        end: i64,
        hull: Range,
        state: &mut State,
    ) {
        if state
            .replaced
            .get(reference)
            .is_some_and(|held| *held > end)
        {
            return;
        }
        self.above.retain(|_, (held, _)| held != reference);
        state.drop_hulls(|held| held == reference);
        state.elems_mut().insert(reference.clone(), hull);
        state.replaced.insert(reference.clone(), end);
    }

    /// Whether every position `index` can name is one the hull of `reference` holds for.
    pub(super) fn inside_hull(&self, reference: &Reference, index: &Expr, state: &State) -> bool {
        match state.replaced.get(reference) {
            Some(&end) => self
                .analysis
                .get(index.id)
                .is_some_and(|index| index.min >= 0 && index.max < end),
            None => true,
        }
    }

    /// The arrays the loop about to be searched stores to at a position that is the first, or the
    /// first past those already replaced, where the loop is entered. The loop's search then proves
    /// how far it stores without a gap.
    ///
    /// Why no loop around another: the inner one is followed itself, and every array followed is
    /// one more term for the search of each loop.
    pub(super) fn follow_replacing(
        &self,
        parts: &[Option<&Expr>],
        body: &Stmt,
        writes: &Writes,
        initial: &mut State,
    ) -> Vec<Replacing> {
        if writes.4 || writes.3.is_empty() || typeudon_hir::effort::contains_loop(body) {
            return Vec::new();
        }
        let mut stores = Stores::default();
        for part in parts.iter().flatten() {
            stores.collect(visit::Child::Expr(part));
        }
        stores.collect(visit::Child::Stmt(body));
        let mut found: Vec<Replacing> = Vec::new();
        for (reference, array, index, _) in &stores.plain {
            let Some(slot) = Slot::of(reference) else {
                continue;
            };
            if !self.carriers.replaceable.contains(&array.id)
                || stores.other.contains(reference)
                || writes.0.iter().any(|id| reference.uses_binding(*id))
                || found.iter().any(|known| known.slot == slot)
            {
                continue;
            }
            let Some(entry) = self.entry_position(index, initial) else {
                continue;
            };
            let (start, before) = if entry == 0 {
                (0, None)
            } else {
                let held = initial.replaced.get(reference).copied();
                let hull = initial.elems().get(reference).copied();
                match (held, hull) {
                    (Some(end), Some(hull)) if (0..=end).contains(&entry) && end != WHOLE => {
                        (end, Some(hull))
                    }
                    _ => continue,
                }
            };
            initial.coverage.follow_overwritten(slot, start);
            found.push(Replacing {
                reference: reference.clone(),
                slot,
                start,
                before,
                values: stores
                    .plain
                    .iter()
                    .filter(|(held, ..)| held == reference)
                    .map(|(.., value)| value.id)
                    .collect(),
            });
        }
        found
    }

    /// The one position `index` names in `state`.
    fn entry_position(&self, index: &Expr, state: &State) -> Option<i64> {
        let position = self.exact_number(index, state)?;
        (position >= 0.0 && position.fract() == 0.0 && position <= f64::from(u32::MAX))
            .then_some(position as i64)
    }

    /// Notes the store at `index` that a followed loop makes.
    pub(super) fn replace_position(
        &self,
        array: &Expr,
        index: &Expr,
        value: Option<&Expr>,
        state: &mut State,
    ) {
        let Some(slot) = key(array).as_ref().and_then(Slot::of) else {
            return;
        };
        let array = ArrayId::Overwritten(slot);
        // Why only operands that read: the relations speak of the index after the right side ran,
        // and the store took the one before.
        if !state.coverage.follows_frontier(array, Frontier::Prefix)
            || !reads_only(index)
            || !value.is_none_or(reads_only)
        {
            return;
        }
        let covered = Form::term(Term::Covered(array, Frontier::Prefix));
        if let Some(index) = self.coverage_linear(index)
            && self.form_le(&index, &covered, state)
        {
            state.relations.cover(array, Frontier::Prefix, &index);
        }
    }

    /// Gives each array the loop replaced elements of the hull of what it stored there, once the
    /// state is the one the loop leaves. `proved` is whether the loop's search settled.
    pub(super) fn settle_replacing(
        &mut self,
        replacing: Vec<Replacing>,
        proved: bool,
        state: &mut State,
    ) {
        for Replacing {
            reference,
            slot,
            start,
            before,
            values,
        } in replacing
        {
            let array = ArrayId::Overwritten(slot);
            let covered = Form::term(Term::Covered(array, Frontier::Prefix));
            let end = (proved && state.coverage.follows_frontier(array, Frontier::Prefix))
                .then(|| self.upper(&covered.negated(), state, DEPTH))
                .flatten()
                .and_then(|most| i64::try_from(most.checked_neg()?).ok())
                .filter(|end| *end > start);
            // The range of a stored value holds at every visit of the loop, so the join holds
            // whichever store was the last at a position.
            let hull = values.iter().try_fold(before, |hull, value| {
                let value = self.analysis.get(*value)?;
                Some(Some(hull.map_or(value, |hull: Range| hull.join(value))))
            });
            if let (Some(end), Some(Some(hull))) = (end, hull) {
                self.replace_elements(&reference, end, hull, state);
            }
            state.coverage.forget_overwritten(slot);
        }
        state.end_uncovered();
    }

    /// Follows a plain store outside a followed loop: one at the first position starts a hull, and
    /// one right past the positions replaced so far adds its own. `store_elems` has joined the
    /// value into the hull there was.
    pub(super) fn replace_next(
        &mut self,
        array: &Expr,
        index: &Expr,
        value: &Expr,
        state: &mut State,
    ) {
        if !self.carriers.replaceable.contains(&array.id) {
            return;
        }
        let (Some(reference), Some(at), Some(stored)) = (
            key(array),
            self.analysis.get(index.id),
            self.analysis.get(value.id),
        ) else {
            return;
        };
        if at.min != at.max {
            return;
        }
        if state.elems().get(&reference).is_none() {
            if at.min == 0 {
                self.replace_elements(&reference, 1, stored, state);
            }
        } else if let Some(end) = state.replaced.get_mut(&reference)
            && *end == at.min
        {
            *end += 1;
        }
    }

    /// Gives the array of a `fill` the hull of the value, where it fills every position.
    pub(super) fn replace_all(&mut self, array: &Expr, arguments: &[Expr], state: &mut State) {
        if fills_whole(arguments)
            && self.carriers.replaceable.contains(&array.id)
            && let Some(reference) = key(array)
            && let Some(value) = self.analysis.get(arguments[0].id)
        {
            self.replace_elements(&reference, WHOLE, value, state);
        }
    }
}
