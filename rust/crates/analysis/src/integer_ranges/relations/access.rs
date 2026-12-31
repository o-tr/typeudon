//! How far below the array's length each index sits where a relation says so: `index - length`
//! at an access, the greatest it can be on every visit. A value below zero puts the access inside
//! the array once the index is also a whole number from zero, which the range of the index says.
use super::*;

impl Walk<'_> {
    /// Records the room of the access `array[index]`, after both operands were evaluated.
    pub(in crate::integer_ranges) fn record_room(
        &mut self,
        array: &Expr,
        index: &Expr,
        state: &State,
    ) -> Option<i64> {
        // Why the invariants are left out for an appending index: the increment has already moved
        // the cursor, and the invariant that keeps it at or below the length only holds again once
        // the store has made room, so using it here would put the index below a length that the
        // store is about to extend.
        let unfixed;
        let state = if self.carriers.appends.contains_key(&index.id) {
            let mut stripped = state.clone();
            stripped.relations.unseed();
            unfixed = stripped;
            &unfixed
        } else {
            state
        };
        let room = self.access_room(array, index, state);
        // Why a relation also counts for the lower end: an index such as `a.length - 1` has the
        // range the length has less one, which reaches below zero, while `a.length !== 0` leaves
        // `1 <= a.length` and so keeps it from the first element on. It is kept apart from the
        // range, which holds for the values of every visit.
        let from_zero = self
            .analysis
            .get(index.id)
            .is_some_and(|range| range.min >= 0)
            || self
                .index_least(index, state)
                .is_some_and(|least| least >= 0);
        self.analysis
            .index_from_zero
            .record(array.id, from_zero.then_some(0));
        self.analysis.room.record(array.id, room);
        let below = self.below_cursor(array, index, state);
        self.analysis
            .below_cursor
            .record(array.id, below.then_some(-1));
        room
    }
    /// Whether the index is below a cursor of the array: a local that copied one, or the cursor
    /// field itself. Why not an index that steps the cursor: it reads the element the store is
    /// about to make, which the cursor does not yet count.
    fn below_cursor(&self, array: &Expr, index: &Expr, state: &State) -> bool {
        if matches!(index.kind, ExprKind::Update { .. }) {
            return false;
        }
        let Some(reference) = Reference::array(array) else {
            return false;
        };
        let mut cursors: Vec<Term> = state
            .relations
            .cursors()
            .iter()
            .filter_map(|cursor| match cursor {
                Cursor::Copy { array, local } if *array == reference => {
                    Some(Term::Value(Reference::Local(*local)))
                }
                Cursor::Copy { .. } | Cursor::Written(..) => None,
            })
            .collect();
        if let Reference::Field(root, shape, field) = &reference {
            cursors.extend(
                self.observed
                    .relations(*shape)
                    .filter_map(|invariant| invariant.appended_cursor(*shape, *field))
                    .map(|small| Term::Value(Reference::Field((*root).clone(), *shape, small))),
            );
        }
        if cursors.is_empty() {
            return false;
        }
        let Some(form) = self.index_ceiling(index, state) else {
            return false;
        };
        cursors.into_iter().any(|cursor| {
            let mut gap = form.clone();
            gap.add(&Form::term(cursor), -1).is_some()
                && self
                    .upper(&gap, state, relations::DEPTH + 1)
                    .is_some_and(|room| room < 0)
        })
    }
    /// The least value the index can have where a relation in force bounds it from below.
    fn index_least(&self, index: &Expr, state: &State) -> Option<i64> {
        if state.relations.is_empty() {
            return None;
        }
        let mut negated = Form::default();
        negated.add(&self.index_value(index, state)?, -1)?;
        let least = -self.upper(&negated, state, relations::DEPTH + 1)?;
        i64::try_from(least).ok()
    }
    /// What remains true once the RHS runs, after both place operands were
    /// captured. A finite removal may weaken the room without preserving an
    /// earlier element or a relation through a replaced receiver/key.
    pub(in crate::integer_ranges) fn store_extent_after_value(
        &self,
        array: &Expr,
        index: &Expr,
        value: &Expr,
        state: &State,
    ) -> StoreExtent {
        let Some(length) = Reference::operand(array) else {
            return StoreExtent::Unknown;
        };
        let (writes, effects) = self.written_by(value);
        let untouched = |term: &Term| {
            !term.touched(&effects)
                && !match term {
                    Term::Value(reference) | Term::Length(reference) | Term::Resized(reference) => {
                        writes.0.iter().any(|id| reference.uses_binding(*id))
                    }
                    Term::Elem(..) | Term::Moved(_) | Term::Covered(..) => false,
                }
        };
        let name_kept = !writes.0.iter().any(|id| length.uses_binding(*id));
        let extent_kept = untouched(&Term::Length(length.clone()));
        let index_kept = self
            .index_ceiling(index, state)
            .is_some_and(|form| form.terms().iter().all(|(term, _)| untouched(term)));
        if index_kept && (extent_kept || (name_kept && self.out_of_reach(&length, value))) {
            StoreExtent::Room
        } else if extent_kept {
            StoreExtent::Extent
        } else if index_kept
            && name_kept
            && !effects.touches(&length)
            && !effects.unnamed
            && let Some(bound) = self.carriers.store_removals.get(&array.id)
        {
            StoreExtent::Removals(*bound)
        } else {
            StoreExtent::Unknown
        }
    }
    pub(in crate::integer_ranges) fn room_survives(
        &self,
        array: &Expr,
        index: &Expr,
        value: &Expr,
        state: &State,
    ) -> bool {
        self.store_extent_after_value(array, index, value, state) == StoreExtent::Room
    }
    /// Whether `length` is of a local array that no call can reach and that `value` does not
    /// name, so nothing `value` runs, a suspension included, changes it. Why also the other
    /// arrays of that set: a `const` copy is a second name for the same array.
    fn out_of_reach(&self, length: &Reference, value: &Expr) -> bool {
        matches!(length, Reference::Local(id) if self.carriers.unreached_arrays.contains(id))
            && !self.mentions_unreached_array(value)
    }

    pub(in crate::integer_ranges) fn mentions_unreached_array(&self, value: &Expr) -> bool {
        struct Names<'a>(&'a HashSet<BindingId>, bool);
        impl Visit for Names<'_> {
            fn expr(&mut self, expr: &Expr) {
                self.1 |= matches!(expr.kind, ExprKind::Local(id) if self.0.contains(&id));
                visit::walk_expr(self, expr);
            }
        }
        let mut names = Names(&self.carriers.unreached_arrays, false);
        names.expr(value);
        names.1
    }
    /// Whether running `value` may write the local or field `target` names. A compound write
    /// combines the value `target` had before its right side ran, so where the right side may
    /// write it, nothing the state says of `target` afterwards describes that operand.
    pub(in crate::integer_ranges) fn may_rewrite(&self, target: &Place, value: &Expr) -> bool {
        let (writes, effects) = self.written_by(value);
        match target {
            Place::Local(id) => writes.0.contains(id),
            Place::Field { target, receiver } => field_values::key(*target, receiver.as_deref())
                .is_none_or(|key| effects.touches(&key)),
            Place::Module(_) | Place::Index { .. } => false,
        }
    }
    /// Whether running `value` may write anything that outlives it (`Effects::writes_storage`).
    pub(in crate::integer_ranges) fn writes_shared_state(&self, value: &Expr) -> bool {
        self.written_by(value).1.writes_storage()
    }
    fn written_by(&self, value: &Expr) -> (Writes, write_effects::Effects) {
        let mut writes = Writes::default();
        writes.expr(value);
        let effects = self
            .carriers
            .write_effects
            .of(|collector| collector.expr(value));
        (writes, effects)
    }
    pub(in crate::integer_ranges) fn access_room(
        &self,
        array: &Expr,
        index: &Expr,
        state: &State,
    ) -> Option<i64> {
        if self.remainder_by_length(array, index, state) {
            return Some(-1);
        }
        if let Some(reference) = Reference::operand(array) {
            // A local whose length can later shrink cannot rely on the lifetime
            // bound. Its current authenticated origin can still have an exact
            // extent. Use the already evaluated index interval, not a second
            // relation search; the index must leave the captured receiver alone.
            let known = if self.carriers.program.arrays_may_shrink
                && let Reference::Local(local) = &reference
                && !self.extents.stable_array(*local)
                && !self.carriers.suspended_array_operands.contains(&array.id)
                && self.carriers.ordinary_arrays.contains(&array.id)
                && let Some(length) = state.coverage.evaluated_exact_extent(array)
                && let Some(range) = self.analysis.get(index.id)
                && range.array_index()
                && range.max <= length
                && crate::effects::reads_only(index)
            {
                range.max.checked_sub(length)
            } else {
                None
            };
            if state.relations.is_empty() {
                return known;
            }
            let related = (|| {
                let mut form = self.index_ceiling(index, state)?;
                form.add(&Form::term(Term::Length(reference)), -1)?;
                i64::try_from(self.upper(&form, state, relations::DEPTH + 1)?).ok()
            })();
            return match (related, known) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
        }
        if !matches!(array.kind, ExprKind::Call { .. }) {
            return None;
        }
        let ceiling = self.index_ceiling(index, state)?;
        let mut room: Option<i128> = None;
        for length in self.result_link_lower_forms(array) {
            let mut form = ceiling.clone();
            if form.add(&length, -1).is_none() {
                continue;
            }
            let Some(bound) = self.upper(&form, state, relations::DEPTH + 1) else {
                continue;
            };
            room = Some(room.map_or(bound, |old| old.min(bound)));
        }
        room.and_then(|room| i64::try_from(room).ok())
    }
    /// Records `index + 1 <= array.length` once `array[index] = value` ran at an index the room
    /// relation puts at or below the length: the store overwrote an element or appended one, so
    /// the array has a position `index`. This is what lets a loop that fills a list from zero
    /// (`for (m = 0; m < n; m += 1) list[m] = v`) keep the counter at or below the list's length,
    /// and so relate the length after the loop to the bound `n`. Why only a private list (`list_arrays`,
    /// which no other name reaches): a typed array drops a store past its end, and a second name
    /// would see a length this relation does not follow. The relations that bound the length from
    /// above were dropped by the store itself. The index is an integer because the room relation
    /// and `linear` only hold for exact integer forms.
    pub(in crate::integer_ranges) fn relate_store_extension(
        &self,
        array: &Expr,
        index: &Expr,
        state: &mut State,
    ) {
        if !state.live
            || matches!(index.kind, ExprKind::Update { .. })
            || !crate::effects::reads_only(index)
        {
            return;
        }
        // The candidate starts at an integer no greater than zero. Each unit
        // advance either leaves the prefix empty or writes at an index no
        // greater than the current array length. An independent interval for
        // the old cursor can still be wider during the inductive solve.
        if let Some(((shape, field), cursor)) = field_relations::indexed_fields(array, index)
            && self
                .observed
                .relations(shape)
                .any(|r| r.appended_cursor(shape, field) == Some(cursor))
        {
            state
                .relations
                .add_cursor(Cursor::Written((shape, field), cursor));
        }
        let Some(reference @ Reference::Local(id)) = Reference::array(array) else {
            return;
        };
        if !self.carriers.list_arrays.contains(&id)
            || !self
                .analysis
                .get(index.id)
                .is_some_and(|range| range.min >= 0 && range.max < i64::from(u32::MAX) - 1)
        {
            return;
        }
        if !self
            .access_room(array, index, state)
            .is_some_and(|room| room <= 0)
        {
            return;
        }
        // Why not a term that reads the stored array (`a[a.length + k]`): the index was taken
        // before the store, and the relation would state it of what the term reads after, so
        // `a.length + k + 1 <= a.length`.
        if let Some(form) = self
            .linear(index, &mut None, true)
            .filter(|form| !form.terms().iter().any(|(term, _)| term.uses_binding(id)))
        {
            state
                .relations
                .ordered(&form, &Form::term(Term::Length(reference)), true);
        }
    }
    /// Whether the index is `x % array.length` for an `x` that is a whole number from zero and an
    /// array that is never empty where this runs: the remainder is then a whole number below the
    /// length. Why the range of the length decides emptiness: with no element the remainder is
    /// `NaN`, which the read does not reach.
    fn remainder_by_length(&self, array: &Expr, index: &Expr, state: &State) -> bool {
        let ExprKind::Binary {
            operator: BinaryOperator::Remainder,
            left,
            right,
        } = &index.kind
        else {
            return false;
        };
        let ExprKind::Get {
            target: FieldTarget::ArrayLength,
            receiver: Some(measured),
        } = &right.kind
        else {
            return false;
        };
        Reference::array(array).is_some()
            && Reference::array(array) == Reference::array(measured)
            && self
                .analysis
                .get(left.id)
                .is_some_and(|range| range.min >= 0)
            && (self
                .analysis
                .get(right.id)
                .is_some_and(|range| range.min >= 1)
                || self.non_empty(array, state))
    }
    /// Whether the array has an element where this runs: a relation that puts a whole number
    /// from zero below its length leaves the length above zero.
    pub(in crate::integer_ranges) fn non_empty(&self, array: &Expr, state: &State) -> bool {
        let Some(length) = Reference::operand(array) else {
            return false;
        };
        let mut form = Form::default();
        form.add(&Form::term(Term::Length(length)), -1)
            .and_then(|()| self.upper(&form, state, relations::DEPTH + 1))
            .is_some_and(|room| room < 0)
    }
    /// A linear form of the current terms that the index does not exceed. Why apart from
    /// `index_value`: a form that only bounds from above says nothing of the least value, and
    /// negating it claims that the index is at least it.
    fn index_ceiling(&self, index: &Expr, state: &State) -> Option<Form> {
        // Why `n - 1` bounds the remainder: for a divisor of at least one the result is below it,
        // whatever the sign of the dividend, and a divisor below one gives a range the index
        // check refuses.
        if let ExprKind::Binary {
            operator: BinaryOperator::Remainder,
            right,
            ..
        } = &index.kind
        {
            let mut form = self.linear(right, &mut None, true)?;
            let least = self
                .upper(&form.negated(), state, relations::DEPTH)
                .and_then(|negated| negated.checked_neg())?;
            if least < 1 {
                return None;
            }
            form.add(&Form::default().with_constant(-1), 1)?;
            return Some(form);
        }
        self.index_value(index, state)
    }
    /// The value of the index as a linear form of the current terms. A postfix update has already
    /// moved its local, so the value it yields is one step behind the local's new value.
    fn index_value(&self, index: &Expr, state: &State) -> Option<Form> {
        let ExprKind::Update {
            operator,
            target,
            prefix,
        } = &index.kind
        else {
            return self.linear(index, &mut None, true);
        };
        let (kind, reference) = match target {
            Place::Local(local) => (state.values().get(local)?.kind, Reference::Local(*local)),
            Place::Field { target, receiver } => (
                self.analysis.stores.get(index.id)?.kind,
                field_values::key(*target, receiver.as_deref())?,
            ),
            _ => return None,
        };
        if kind != IntegerKind::Int32 && kind != IntegerKind::Number {
            return None;
        }
        let mut form = Form::term(Term::Value(reference));
        if !*prefix {
            let step = if *operator == UpdateOperator::Increment {
                -1
            } else {
                1
            };
            form.add(&Form::default().with_constant(step), 1)?;
        }
        Some(form)
    }
    /// Records, in the state a `for` body starts in, that its counter is below the limit its test
    /// names, for the test `counter < limit` or `counter <= limit`. The counter has a range in the
    /// body (the loop's own), so the relation rests on exact terms; a write to the counter or to
    /// what the limit is made of drops it, so the accesses under it are bounded by the limit.
    pub(in crate::integer_ranges) fn assume_test_relation(&self, test: &Expr, state: &mut State) {
        // The body runs only where every conjunct of an `&&` chain held.
        if let Some((left, right)) = flow::conjunction_operands(test) {
            // Why the left conjunct needs a pure right one: the right conjunct runs between the
            // left test and the body, so what it writes can end a relation the left one made.
            if crate::effects::reads_only(right) {
                self.assume_test_relation(left, state);
            }
            self.assume_test_relation(right, state);
            return;
        }
        let Some((counter, observed)) = flow::written_left_ordering(test) else {
            return;
        };
        let strict = match observed.relation {
            flow::OrderedRelation::Less => true,
            flow::OrderedRelation::LessEqual => false,
            flow::OrderedRelation::Greater | flow::OrderedRelation::GreaterEqual => return,
        };
        let right = observed.other;
        if !crate::effects::reads_only(right) || !state.values().contains_key(&counter) {
            return;
        }
        let Some(limit) = self.linear(right, &mut None, false) else {
            return;
        };
        let counter = Form::term(Term::Value(Reference::Local(counter)));
        state.relations.ordered(&counter, &limit, strict);
    }
}

impl Walk<'_> {
    /// Records, for a `shift()` or `pop()`, whether the array is non-empty where it runs. Why this
    /// holds at the call and not only at the guard: the state keeps the length relation only while
    /// nothing that may shorten the array has run since the test.
    pub(in crate::integer_ranges) fn record_removal(&mut self, expr: &Expr, state: &State) {
        let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayShift | HostCall::ArrayPop),
            receiver: Some(receiver),
            arguments,
        } = &expr.kind
        else {
            return;
        };
        if !arguments.is_empty() {
            return;
        }
        let nonempty = state.live && self.non_empty(receiver, state);
        self.analysis
            .nonempty_removals
            .record(receiver.id, nonempty.then_some(-1));
    }
}
