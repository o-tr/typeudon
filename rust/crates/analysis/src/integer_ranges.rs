//! Typed integer intervals and closed-call summaries. Unknowns never create facts.
//! Counted loops use induction bounds, not body unrolling or selected callers.
use super::array_extents;
use crate::effects::{Action, ChangeKind, declared_by};
use crate::numeric_demand::Locus;
use typeudon_hir::write::Operand;
pub mod array_families;
use super::integer_range::{Bounds, IntegerKind, Range};
use super::negative_zero;
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::diagnostics::Diagnostics;
use typeudon_hir::{HashMap, HashSet};

mod bits;
mod bitwise;
mod bounded_updates;
mod element_cells;
mod element_hypotheses;
mod elements;
mod envelopes;
mod executions;
mod field_entries;
mod store_lengths;
mod trip_bounds;
pub(crate) use bitwise::expression_payloads;
pub use bitwise::{UnsignedFill, shift_count_range};
mod calls;
pub use calls::entry_windows;
mod clamps;
mod collection_sizes;
mod coverage;
mod dead_locals;
mod defined_values;
mod field_gaps;
mod field_intervals;
mod field_invariants;
mod field_inventory;
mod field_relations;
pub use field_relations::append_cursors;
mod field_values;
mod fresh_slots;
mod index_sources;
mod intervals;
mod journal;
pub(crate) mod lengths;
pub use lengths::LONGEST_ARRAY;
mod loop_invariants;
mod mixed_arms;
mod multiples;
mod one_way;
mod overwrites;
mod parameter_forms;
mod points;
use crate::private_arrays;
mod real_bounds;
mod relations;
mod spine;
mod statements;
mod stride;
mod whole_numbers;
mod write_effects;

/// Whether evaluating `expression` can give a name another string. `i++` writes only numbers.
fn may_assign_texts(expression: &Expr) -> bool {
    struct Assigns(bool);
    impl Visit for Assigns {
        fn expr(&mut self, expr: &Expr) {
            let assigns = match crate::effects::action(expr) {
                // An update writes a number.
                Action::Write(_) => expr.assignment().is_some(),
                // The footprint of an entered function is not in the node.
                Action::Enter(..) | Action::Construct(NewTarget::Ready(_)) => true,
                Action::Construct(_)
                | Action::Host(_)
                | Action::NativeRead(_)
                | Action::Wait
                | Action::Register
                | Action::ReplaceCaught(_)
                | Action::Nothing => {
                    let mut effects = crate::effects::Effects::default();
                    effects.leaf(expr, &Default::default());
                    effects.writes_storage()
                }
            };
            self.0 |= assigns;
            visit::walk_expr(self, expr);
        }
    }
    let mut assigns = Assigns(false);
    Visit::expr(&mut assigns, expression);
    assigns.0
}

/// A mark of each journal of a `StoreFacts`.
type StoreMark = (usize, usize, usize);

// A site stays unknown once any visit stored an unknown range: joining a later known range into
// it would claim a range the unknown visit may not satisfy.
#[derive(Clone, Default, Debug, PartialEq)]
struct StoreFacts {
    known: journal::Journal<ExprId, Range>,
    unknown: journal::Journal<ExprId, ()>,
    /// The pieces of `known` that the visits stored, where they leave a gap (`points::Shape`).
    shapes: journal::Journal<ExprId, points::Shape>,
}
impl StoreFacts {
    fn get(&self, id: ExprId) -> Option<Range> {
        self.known.get(&id).copied()
    }
    fn unreached(&self, id: ExprId) -> bool {
        !self.known.contains_key(&id) && !self.unknown.contains(&id)
    }
    fn record(&mut self, id: ExprId, value: Option<Range>) {
        self.record_shaped(id, value, None);
    }
    fn record_shaped(&mut self, id: ExprId, next: Option<Range>, shape: Option<points::Shape>) {
        if self.unknown.contains(&id) {
            return;
        }
        let old = self.known.get(&id).copied();
        let joined = match (old, next) {
            (Some(old), Some(next)) => old.typed_join(next),
            (_, value) => value,
        };
        let Some(joined) = joined else {
            self.known.remove(&id);
            self.shapes.remove(&id);
            self.unknown.insert(id, ());
            return;
        };
        let shape = match (old, next) {
            (Some(old), Some(next)) if joined.kind == IntegerKind::Number => {
                let union = points::union(
                    &points::clip(self.shapes.get(&id), old),
                    &points::clip(shape.as_ref(), next),
                );
                (union.len() > 1).then(|| union.into())
            }
            (None, Some(_)) => shape,
            _ => None,
        };
        self.known.insert(id, joined);
        self.shapes.remove(&id);
        if let Some(shape) = shape {
            self.shapes.insert(id, shape);
        }
    }
    fn merge(&mut self, other: &StoreFacts) {
        for id in other.unknown.keys() {
            self.record(*id, None);
        }
        for (id, range) in other.known.iter() {
            self.record_shaped(*id, Some(*range), other.shapes.get(id).cloned());
        }
    }
    fn mark(&mut self) -> StoreMark {
        (self.known.mark(), self.unknown.mark(), self.shapes.mark())
    }
    fn rollback(&mut self, (known, unknown, shapes): StoreMark) {
        self.known.rollback(known);
        self.unknown.rollback(unknown);
        self.shapes.rollback(shapes);
    }
    fn release(&mut self) {
        self.known.release();
        self.unknown.release();
        self.shapes.release();
    }
}
#[derive(Default, Clone, PartialEq)]
pub struct Analysis {
    ranges: journal::Journal<ExprId, intervals::Value>,
    stores: StoreFacts,
    old_stores: StoreFacts,
    /// The length of the local array each `push` leaves it with, by the call (`length_peaks`).
    pushes: StoreFacts,
    dead_statements: journal::Journal<StmtId, ()>,
    /// The branches of an `if` that some visit found ruled out by the condition, and those some
    /// visit found live.
    dead_branches: journal::Journal<StmtId, ()>,
    live_branches: journal::Journal<StmtId, ()>,
    unknown: journal::Journal<ExprId, ()>,
    room: journal::Joined,
    /// The range an expression without one has where it is defined, joined over the visits; `None`
    /// once a visit found no such range.
    when_defined: journal::Journal<ExprId, Option<Range>>,
    /// The form of the parameters its function never writes that an integer expression equals at
    /// every visit, `None` once a visit has none (`parameter_forms`).
    parameter_forms: journal::Journal<ExprId, Option<parameter_forms::ParameterForm>>,
    /// The `set` calls that fit at every visit, by the id of the call.
    set_room: journal::Joined,
    /// The range bounds of `clamps` calls that lie inside the array at every visit, by operand.
    bound_room: journal::Joined,
    /// The `clamps` calls whose range needs no test at every visit, by the id of the call.
    range_room: journal::Joined,
    /// The fewest elements the copy a `subarray` or `slice` call makes has at every visit, by the
    /// id of the call, as the negated count (`store_lengths`).
    view_room: journal::Joined,
    /// The fewest elements the array a local names has at every visit of the read, as the negated
    /// count, by the read.
    local_length: journal::Joined,
    /// The arrays an element store by position finds below the initialised prefix of the array at
    /// every visit, by the array operand of the store: no hole is left below it.
    store_room: journal::Joined,
    /// The element reads that find an element at every visit.
    read_present: journal::Joined,
    /// The array reads whose array is proved to have every position present at every visit.
    full_covered: journal::Joined,
    /// The array reads proved to have an element (including stored `null`) at every position at
    /// every visit, without proving physical presence bits are set.
    semantic_covered: journal::Joined,
    /// The accesses whose index a relation keeps from zero up at every visit, by array operand.
    index_from_zero: journal::Joined,
    /// The element reads whose index a cursor keeps below the elements stored at it, by array operand.
    below_cursor: journal::Joined,
    /// The `shift()` and `pop()` calls that find the array non-empty at every visit, by receiver.
    nonempty_removals: journal::Joined,
    /// The most times the body of each loop runs in one entry of its function, joined over the
    /// visits; a loop without an entry has no bound (`executions`).
    trips: journal::Joined<StmtId>,
    /// The stores that keep each assumed field relation at every visit (`field_relations`).
    invariants: journal::Joined<(field_relations::Invariant, ExprId)>,
}

/// These native fields read the current collection element count. The receiver is
/// observed by the caller, not authenticated here: conversions and guard inventory
/// also inspect the written field identity independently of its receiver.
fn native_collection_count_read(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::Get {
            target: FieldTarget::Native(NativeMember::ListCount | NativeMember::DictionaryCount),
            ..
        }
    )
}

/// The current native collection count is a nonnegative Int32, represented as a Number.
fn native_collection_count_range() -> Range {
    Range {
        kind: IntegerKind::Number,
        min: 0,
        max: i64::from(i32::MAX),
    }
}

impl Analysis {
    /// Whether the store keeps the relation wherever it was visited, and was visited.
    fn invariant_kept(&self, invariant: &field_relations::Invariant, store: ExprId) -> bool {
        self.invariants.get((*invariant, store)).is_some()
    }
    /// The most times the body of the loop runs in one entry of its function.
    pub(super) fn trip_bound(&self, stmt: StmtId) -> Option<u64> {
        u64::try_from(self.trips.get(stmt)?).ok()
    }
    /// The range of an expression, or what it has where it is defined. Why the second is enough
    /// for a value stored into an array of numbers: the backend rejects the store of a value that
    /// may be undefined into a place whose type excludes it, so what is stored is defined.
    pub fn value_when_defined(&self, id: ExprId) -> Option<Range> {
        self.get(id)
            .or_else(|| self.when_defined.get(&id).copied().flatten())
    }
    /// Whether the solve knows what the expression is only where it is defined, so that it may be
    /// `undefined`.
    pub(crate) fn only_when_defined(&self, id: ExprId) -> bool {
        self.raw(id).is_none() && self.when_defined.get(&id).copied().flatten().is_some()
    }
    /// The range of a local or object field a compound assignment reads before it combines it with the
    /// right side; that read has no expression of its own to carry a range.
    pub fn previous(&self, id: ExprId) -> Option<Range> {
        self.old_stores
            .get(id)
            .filter(|range| range.kind == IntegerKind::Number)
    }
    /// The range of an expression that is a bigint, as `get` is for a Number.
    pub fn bigint(&self, id: ExprId) -> Option<Range> {
        self.raw(id)
            .filter(|range| range.kind == IntegerKind::BigInt)
    }
    /// Whether the value of the expression is never zero.
    pub fn excludes_zero(&self, id: ExprId) -> bool {
        self.ranges
            .get(&id)
            .and_then(intervals::Value::whole)
            .is_some_and(|value| value.excludes_zero())
    }
    /// Whether the value of the expression is never below zero.
    pub fn never_negative(&self, id: ExprId) -> bool {
        self.ranges
            .get(&id)
            .and_then(intervals::Value::whole)
            .is_some_and(|value| value.never_negative())
    }
    /// The range of a bigint expression, or what it has where it is defined: `get` and
    /// `value_when_defined` for the values an array of bigints holds.
    pub fn bigint_when_defined(&self, id: ExprId) -> Option<Range> {
        self.raw(id)
            .or_else(|| self.when_defined.get(&id).copied().flatten())
            .filter(|range| range.kind == IntegerKind::BigInt)
    }
    pub fn stored(&self, id: ExprId) -> Option<Range> {
        self.stores.get(id)
    }
    /// The stores `stored` answers for.
    fn known_stores(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.stores.known.keys().copied()
    }
    fn stored_shape(&self, id: ExprId) -> Option<&points::Shape> {
        self.stores.shapes.get(&id)
    }
    /// The length the array has after the `push` call, `Err(())` where a visit could not bound it
    /// and `Ok(None)` where no visit reached the call.
    pub(crate) fn pushed(&self, call: ExprId) -> Result<Option<Range>, ()> {
        if self.pushes.unknown.contains(&call) {
            Err(())
        } else {
            Ok(self.pushes.get(call))
        }
    }
    /// Whether no visit of the walk reached the store: its value has no range to check yet.
    pub fn store_unreached(&self, id: ExprId) -> bool {
        self.stores.unreached(id)
    }
    /// A Boolean certificate needs no exact Number reconstruction (in particular,
    /// integer intervals deliberately do not distinguish positive/negative zero).
    pub fn comparison(&self, expression: &Expr) -> Option<bool> {
        let ExprKind::Binary {
            operator,
            left,
            right,
        } = &expression.kind
        else {
            return None;
        };
        self.raw(left.id)?.compare(*operator, self.raw(right.id)?)
    }
    pub fn bigint_input(&self, id: ExprId, representation: BigIntRepresentation) -> bool {
        self.get(id).is_some_and(|range| {
            representation != BigIntRepresentation::NativeInt32 || range.fits_int32()
        })
    }
    /// Whether every visit of the branch of an `if` found its condition ruling the branch out.
    /// A branch the walk did not visit at all is not one: only a visit proves it.
    pub fn dead_branch(&self, id: StmtId) -> bool {
        self.dead_branches.contains(&id) && !self.live_branches.contains(&id)
    }
    /// Whether the access of the array expression is below the array's length at every visit: a
    /// relation bounds the index under the length. Whole-number-from-zero is for the index range.
    pub fn element_present(&self, read: ExprId) -> bool {
        self.read_present.get(read).is_some()
    }
    pub fn stored_inside_prefix(&self, array: ExprId) -> bool {
        self.store_room.get(array).is_some_and(|room| room < 0)
    }
    /// Whether the saved index remains at or below the captured receiver's
    /// length after a bounded removal. This is not a presence/overwrite proof.
    pub fn store_after_removal_appends(&self, array: ExprId) -> bool {
        self.store_room.get(array) == Some(0)
    }
    /// Whether every visit of the array read `read` proved every position present.
    pub fn fully_covered_at(&self, read: ExprId) -> bool {
        self.full_covered.get(read).is_some()
    }
    /// Whether every visit proved every index holds an element, not only a present one.
    pub fn semantically_covered_at(&self, read: ExprId) -> bool {
        self.semantic_covered.get(read).is_some()
    }
    /// The array reads proved to have every position present at every visit.
    pub fn covered_reads(&self) -> HashSet<ExprId> {
        self.full_covered.known().map(|(&id, _)| id).collect()
    }
    /// The array reads proved to have an element at every index at every visit.
    pub fn semantic_covered_reads(&self) -> HashSet<ExprId> {
        self.semantic_covered.known().map(|(&id, _)| id).collect()
    }
    /// Whether every read through the array operand is at an index below a cursor of the array,
    /// whose elements were all stored at the cursor, so no read is at a skipped position. What was
    /// stored may be `undefined`: `ElementPresence::stored_below_cursor` answers for the element.
    pub fn below_cursor(&self, array: ExprId) -> bool {
        self.below_cursor.get(array).is_some_and(|room| room < 0)
    }
    /// Whether every `shift()` or `pop()` on the receiver runs on an array a relation leaves
    /// non-empty, so it removes an element.
    pub fn removal_nonempty(&self, receiver: ExprId) -> bool {
        self.nonempty_removals.get(receiver).is_some()
    }
    /// Whether the access of a string or of an array that has no hole at the index finds an
    /// element at every visit: the index is a whole number from zero (the range holds only whole
    /// numbers) below the length.
    pub fn index_inside(&self, text: ExprId, index: ExprId) -> bool {
        self.below_length(text) && self.get(index).is_some_and(|range| range.min >= 0)
    }
    /// Whether the access `array[index]` is at a whole number from zero below the array's length.
    pub fn inside(&self, array: ExprId, index: ExprId) -> bool {
        self.below_length(array)
            && self
                .value_when_defined(index)
                .is_some_and(|range| range.array_index())
    }
    pub fn below_length(&self, array: ExprId) -> bool {
        self.room.get(array).is_some_and(|room| room < 0)
    }
    /// Whether the index of the access whose array operand is `array`, shifted by `offset`,
    /// stays below the array's length at every visit of that access. The access's index is
    /// at most `room` above the length; shifting the index adds `offset` to that room.
    pub fn below_length_shifted(&self, array: ExprId, offset: i64) -> bool {
        self.room
            .get(array)
            .and_then(|room| room.checked_add(offset))
            .is_some_and(|room| room < 0)
    }
    /// Whether every visit of the store through the array operand finds its index a whole number
    /// from zero at or below the array's length. Such a store overwrites an element or appends
    /// one, so it leaves no hole.
    pub fn at_most_length(&self, array: ExprId) -> bool {
        self.room.get(array).is_some_and(|room| room <= 0)
            && self.index_from_zero.get(array).is_some()
    }
    /// Whether the `set` call fits its target at every visit: no `RangeError`, and no bound of
    /// the source range to clamp.
    pub fn set_fits(&self, call: ExprId) -> bool {
        self.set_room.get(call) == Some(0)
    }
    /// Whether the `set` call raises no `RangeError` at any visit, though it may clamp the end of
    /// the copied range to the source's length: the offset and the clamped count fit the target.
    pub fn set_in_room(&self, call: ExprId) -> bool {
        self.set_room.get(call).is_some()
    }
    /// Whether the range bound `operand` of a `slice`, `subarray`, `fill` or `copyWithin` call
    /// lies between zero and the length of the array at every visit, so it is not clamped.
    pub fn bound_within(&self, operand: ExprId) -> bool {
        self.bound_room.get(operand).is_some()
    }
    /// Whether the range of such a call ends at or after its start at every visit, and for
    /// `copyWithin` also fits after its target, so no count is clamped.
    pub fn range_fits(&self, call: ExprId) -> bool {
        self.range_room.get(call).is_some()
    }
    /// The fewest elements the array that the `subarray` or `slice` call makes has, at every visit.
    pub fn view_length(&self, call: ExprId) -> Option<u32> {
        let room = self.view_room.get(call)?;
        u32::try_from(room.checked_neg()?)
            .ok()
            .filter(|least| *least > 0)
    }
    /// The fewest elements an actual array read or materialization gives, where the walk
    /// proved any.
    pub fn local_lengths(&self) -> HashMap<ExprId, u32> {
        self.local_length
            .known()
            .filter_map(|(&read, &room)| {
                let least = u32::try_from(room.checked_neg()?).ok()?;
                (least > 0).then_some((read, least))
            })
            .collect()
    }
    /// Whether no visit of the walk was ever live at the expression: the code never runs, so it
    /// has no value to bound.
    pub fn expression_unreached(&self, id: ExprId) -> bool {
        !self.ranges.contains_key(&id) && !self.unknown.contains(&id)
    }
    pub fn raw(&self, id: ExprId) -> Option<Range> {
        self.ranges.get(&id)?.whole()?.closed().copied()
    }
    pub fn unreachable(&self, id: StmtId) -> bool {
        self.dead_statements.contains(&id)
    }
    /// A read of a wrapped locus is the Number or its signed low 32 bits, so its range covers
    /// both and no conversion may assume either.
    fn cover_wrapped_reads(&mut self, program: &Program, wrapped: &HashSet<Locus>) {
        if wrapped.is_empty() {
            return;
        }
        struct Reads<'a>(&'a HashSet<Locus>, Vec<ExprId>);
        impl Visit for Reads<'_> {
            fn expr(&mut self, expr: &Expr) {
                if Locus::read_by(expr).is_some_and(|locus| self.0.contains(&locus)) {
                    self.1.push(expr.id);
                }
                visit::walk_expr(self, expr);
            }
        }
        let mut reads = Reads(wrapped, Vec::new());
        visit::program(&mut reads, program);
        for id in reads.1 {
            if let Some(mut range) = self.get(id) {
                range.min = range.min.min(i64::from(i32::MIN));
                range.max = range.max.max(i64::from(i32::MAX));
                self.ranges.insert(id, range.into());
            }
        }
    }
    /// Bits that can be set in the Number's ToInt32/ToUint32 word. Unknown is all bits.
    pub fn possible_word_bits(&self, id: ExprId) -> u32 {
        !self
            .get(id)
            .map(bits::Bits::from_range)
            .unwrap_or(bits::Bits::TOP)
            .known_clear()
    }
    /// The possible ECMAScript shift counts, after the common modulo-32 coercion.
    pub fn possible_shift_counts(&self, expression: &Expr) -> u32 {
        bitwise::shift_counts(expression, self.get(expression.id))
    }
    /// The ordered outcomes of this actual Number have a safe ceiling for
    /// a nonnegative, strictly ascending integer counter. NaN is still possible.
    pub fn ordered_counter_limit(&self, id: ExprId) -> bool {
        match self.ranges.get(&id) {
            Some(intervals::Value::Ordered(value)) => value.ceil_fits_int32(),
            _ => false,
        }
    }
    pub fn get(&self, id: ExprId) -> Option<Range> {
        self.raw(id)
            .filter(|range| range.kind == IntegerKind::Number)
    }
    /// A finite Number range wholly outside ECMAScript's array-index domain.
    /// In particular, exceeding the compiler's Int32 allocation limit is not
    /// enough: keys below 2^32 - 1 are still element indices in JavaScript.
    pub fn numeric_property_range(&self, id: ExprId) -> bool {
        self.get(id)
            .is_some_and(|range| range.max < 0 || range.min >= i64::from(u32::MAX))
    }
    pub fn numeric_property_key(&self, index: &Expr) -> bool {
        self.numeric_property_range(index.id)
            || typeudon_hir::literals::constant_numeric_array_property(index)
    }
}
#[derive(Clone, PartialEq)]
struct State {
    /// Intervals of locals, fields and array lengths, one store keyed by term.
    intervals: intervals::Intervals,
    defined: HashMap<BindingId, calls::ResultRange>,
    relations: relations::Facts,
    coverage: coverage::Coverage,
    /// How many positions from zero the hull of an array holds for that was not allocated here
    /// (`overwrites`).
    replaced: HashMap<lengths::Reference, i64>,
    /// Avoid scanning the shared interval store in programs without a tracked Map.
    collection_sizes_active: bool,
    live: bool,
}
impl Default for State {
    fn default() -> Self {
        Self {
            intervals: intervals::Intervals::default(),
            defined: HashMap::default(),
            relations: relations::Facts::default(),
            coverage: coverage::Coverage::default(),
            replaced: HashMap::default(),
            collection_sizes_active: false,
            live: true,
        }
    }
}
impl State {
    fn values(&self) -> intervals::View<'_, intervals::Locals> {
        self.intervals.view()
    }
    fn values_mut(&mut self) -> intervals::ViewMut<'_, intervals::Locals> {
        self.intervals.view_mut()
    }
    fn fields(&self) -> intervals::View<'_, intervals::Fields> {
        self.intervals.view()
    }
    fn fields_mut(&mut self) -> intervals::ViewMut<'_, intervals::Fields> {
        self.intervals.view_mut()
    }
    fn lengths(&self) -> intervals::View<'_, intervals::Lengths> {
        self.intervals.view()
    }
    fn lengths_mut(&mut self) -> intervals::ViewMut<'_, intervals::Lengths> {
        self.intervals.view_mut()
    }
    fn collection_sizes(&self) -> intervals::View<'_, intervals::CollectionSizes> {
        self.intervals.view()
    }
    fn collection_sizes_mut(&mut self) -> intervals::ViewMut<'_, intervals::CollectionSizes> {
        self.intervals.view_mut()
    }
    fn elems(&self) -> intervals::View<'_, intervals::Elems> {
        self.intervals.view()
    }
    /// Forgets the hull of each array `lost` names, and every relation over the elements of an
    /// array with no hull.
    fn drop_hulls(&mut self, lost: impl Fn(&lengths::Reference) -> bool) {
        self.elems_mut().retain(|reference, _| !lost(reference));
        let mut held = HashSet::default();
        self.elems_mut().retain(|reference, _| {
            held.insert(reference.clone());
            true
        });
        self.relations
            .retain_elements(|reference| held.contains(reference));
    }
    fn elems_mut(&mut self) -> intervals::ViewMut<'_, intervals::Elems> {
        self.intervals.view_mut()
    }
    fn clear(&mut self) {
        self.intervals.clear();
        self.collection_sizes_active = false;
        self.defined.clear();
        self.relations.clear();
        self.coverage.clear();
    }
    /// Drops the relations over the covered length of every array that lost its coverage, so that
    /// none of them speaks of a later coverage of the same array.
    fn end_uncovered(&mut self) {
        let Self {
            relations,
            coverage,
            ..
        } = self;
        relations.retain_covered(|array, frontier| coverage.follows_frontier(array, frontier));
    }
    fn new() -> Self {
        Self::default()
    }
}
fn bind(state: &mut State, id: BindingId, value: Option<Range>) {
    state.coverage.forget_binding(id);
    state.end_uncovered();
    state
        .lengths_mut()
        .retain(|reference, _| !reference.uses_binding(id));
    state
        .fields_mut()
        .retain_keys(|reference| !reference.uses_binding(id));
    state
        .elems_mut()
        .retain(|reference, _| !reference.uses_binding(id));
    state
        .replaced
        .retain(|reference, _| !reference.uses_binding(id));
    state.intervals.forget_local(id);
    state.defined.remove(&id);
    state.relations.binding(id);
    if let Some(value) = value {
        state.values_mut().insert(id, value);
    }
}
fn join(mut left: State, right: &State) -> State {
    if !left.live {
        return right.clone();
    }
    if !right.live {
        return left;
    }
    defined_values::join(&mut left, right);
    left.relations.join(&right.relations);
    left.coverage.join(&right.coverage);
    collection_sizes::join(&mut left, right);
    left.end_uncovered();
    left.lengths_mut().retain(|reference, range| {
        if let Some(other) = right.lengths().get(reference) {
            *range = range.join(*other);
            true
        } else {
            false
        }
    });
    left.elems_mut().retain(|reference, range| {
        if let Some(other) = right.elems().get(reference) {
            *range = range.join(*other);
            true
        } else {
            false
        }
    });
    left.replaced.retain(|reference, end| {
        right.replaced.get(reference).is_some_and(|other| {
            *end = (*end).min(*other);
            true
        })
    });
    left.drop_hulls(|_| false);
    left.fields_mut().join_values(right.fields());
    let points = points::join(&left, right);
    // Why before the values join: the joined class is computed from both pre-join
    // entries, before either interval is mutated.
    let strides = stride::join(&left, right);
    left.values_mut().join_values(right.values());
    left.intervals.replace_points(HashMap::default());
    for (id, pieces) in points {
        left.record_pieces(id, pieces);
    }
    left.intervals.replace_strides(strides);
    left
}
/// The locals a statement writes, and the ones among them that a write may leave holding more than
/// a single bit (the per-term bit domain).
///
/// It also notes the private arrays that the statement changes (`.2`; `.3` for the ones it only
/// stores to with `=`), which the hull of an array depends on, and whether it may change arrays it
/// does not name (`.4`).
#[derive(Default)]
struct Writes(
    HashSet<BindingId>,
    HashSet<BindingId>,
    HashSet<lengths::Reference>,
    HashSet<lengths::Reference>,
    bool,
);
impl Visit for Writes {
    fn expr(&mut self, expr: &Expr) {
        let change = crate::effects::array_change(expr);
        if let Some(named) = change.named
            && let Some(array) = elements::key(named.array)
        {
            match named.kind {
                ChangeKind::Store => self.3.insert(array),
                ChangeKind::Elements | ChangeKind::Length => self.2.insert(array),
            };
        }
        self.4 |= change.others;
        if let ExprKind::Assign {
            operator,
            target: Place::Local(id),
            value,
        } = &expr.kind
            && bits::preserves(*id, *operator, value)
        {
            self.0.insert(*id);
            self.expr(value);
        } else {
            visit::walk_expr(self, expr);
        }
    }
    fn stmt(&mut self, stmt: &Stmt) {
        for id in declared_by(stmt) {
            self.0.insert(id);
            self.1.insert(id);
        }
        visit::walk_stmt(self, stmt);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Local(id) = place {
            self.0.insert(*id);
            self.1.insert(*id);
        }
        visit::walk_place(self, place);
    }
}
/// `kill_keeping` for the state after a loop: the hull of an array the loop only stores to is
/// gone until `Walk::keep` puts back the one the loop head was verified to hold. Why not kept: a
/// loop without a checked head (`kept` is `None`) proved nothing about what its stores left.
fn kill_after(
    state: &mut State,
    writes: &Writes,
    effects: &write_effects::Effects,
    extents: &array_extents::Analysis,
    read_only: &HashSet<BindingId>,
) {
    kill_keeping(state, writes, Some(effects), extents, read_only);
    drop_stored_hulls(state, writes);
}
/// Forgets the hull of each array the construct only stores to. Why a loop that is walked once,
/// unchecked, calls it too: the hull of the first trip does not hold on the later ones.
fn drop_stored_hulls(state: &mut State, writes: &Writes) {
    state.drop_hulls(|reference| writes.3.contains(reference));
}
fn kill(
    state: &mut State,
    writes: &Writes,
    extents: &array_extents::Analysis,
    read_only: &HashSet<BindingId>,
) {
    kill_keeping(state, writes, None, extents, read_only);
}
/// Whether the length of the array `reference` names is the same throughout a construct.
fn length_survives(
    reference: &lengths::Reference,
    effects: Option<&write_effects::Effects>,
    writes: &Writes,
) -> bool {
    effects.is_some_and(|effects| !effects.resizes.may(reference) && !effects.touches(reference))
        && !writes.0.iter().any(|id| reference.uses_binding(*id))
}
/// Forgets what a loop or switch may change. Only the relations that none of its `effects` and
/// none of the locals it writes can break survive; without `effects` none does.
fn kill_keeping(
    state: &mut State,
    writes: &Writes,
    effects: Option<&write_effects::Effects>,
    extents: &array_extents::Analysis,
    read_only: &HashSet<BindingId>,
) {
    collection_sizes::clear(state);
    // Why a length survives: an array changes length only through a write of the place that
    // holds it or a resize, and `effects` names both; a local the construct writes holds another
    // array afterwards.
    state
        .lengths_mut()
        .retain(|reference, _| length_survives(reference, effects, writes));
    // Why only without a store or a resize anywhere in the construct: an element is written
    // through the array operand of any store, and a loop that stores is the case the hull cannot
    // follow without a bound on how often it runs.
    // Why a private array keeps its hull although the construct stores: nothing else can write
    // its elements, the stores that raise it are what the total counts (`stored`), and a loop
    // checks the hull it keeps against what its plain stores leave (`checked_loop`). Why a
    // construct without `effects` loses it on any store: nothing checks it there.
    let replaced: HashSet<_> = state.replaced.keys().cloned().collect();
    state.drop_hulls(|reference| {
        let untouched = !writes.2.contains(reference)
            && (effects.is_some() || !writes.3.contains(reference))
            && match reference {
                // Why an array not allocated here is like a field: other code may hold it.
                lengths::Reference::Local(_) if !replaced.contains(reference) => true,
                lengths::Reference::Local(_) | lengths::Reference::Field(..) => {
                    // Why a call in the construct ends it only where the footprints leave an
                    // element write possible: a callee may hold the array through the receiver.
                    effects.map_or(!writes.4, |effects| {
                        !effects.touches(reference) && (!writes.4 || !effects.writes_arrays())
                    })
                }
                _ => false,
            };
        !untouched || writes.0.iter().any(|id| reference.uses_binding(*id))
    });
    // Why even where the hull stays: how often the construct stores is not known here. A loop
    // head proposes these again and checks them.
    state.relations.elements_stored(&writes.3);
    let ghosts = state.relations.ghost_only();
    state.fields_mut().clear();
    // Why `unknown` too: a call the footprints cannot name writes no local, and the effect
    // drops every relation over what it may change. A read-only parameter's length survives:
    // no code of the program changes that array (`array_arguments::read_only_parameters`).
    for id in &writes.0 {
        state.relations.binding(*id);
    }
    match effects {
        Some(effects) => state
            .relations
            .effect_except(effects, extents, &|reference| {
                matches!(reference, lengths::Reference::Local(id) if read_only.contains(id))
            }),
        None => state
            .relations
            .effect_except(
                &write_effects::Effects {
                    unknown: true,
                    ..Default::default()
                },
                extents,
                &|reference| {
                    matches!(reference, lengths::Reference::Local(id) if read_only.contains(id))
                },
            ),
    }
    for (key, bound) in ghosts {
        // Why not the distance of a field the region writes: a step or a call inside it moves the
        // field, and the distance the relation holds is the one before the region ran.
        if key.iter().any(|(term, _)| {
            matches!(term, relations::Term::Moved(field)
                if effects.is_none_or(|effects| effects.touches(field)))
        }) {
            continue;
        }
        state.relations.at_most(&key, bound);
    }
    state.intervals.kill_locals(&writes.0, &writes.1);
    state.defined.retain(|id, _| !writes.0.contains(id));
}
// These are owned storage/ABI carriers, not source assertions or caller values.
// A fresh read from an Int32 carrier stays in range even after alias/callee writes.
struct Carriers<'a> {
    definitions: typeudon_hir::definitions::Definitions<'a>,
    collections: collection_sizes::Origins,
    bounded_updates: bounded_updates::Analysis,
    upper_cache: relations::UpperCache,
    program: &'a Program,
    bindings: HashMap<BindingId, ValueType>,
    /// The bindings declared `bigint`. A comparison with a bigint literal bounds a local only when
    /// it is one of these: a number compared with `1n` may be fractional, which no bound proves away.
    bigints: HashSet<BindingId>,
    /// The fields of class instances declared `bigint`, as `bigints` is for bindings.
    bigint_fields: HashSet<(ShapeId, FieldId)>,
    number_payloads: HashSet<ExprId>,
    bigint_payloads: HashSet<ExprId>,
    statement_facts: Option<flow::StatementFacts<'a>>,
    absent_local_observations: HashMap<BindingId, flow::LocalObservations>,
    /// The array operands that are an integer typed array, with the least and greatest value an
    /// element holds (`elements::typed_limits`).
    typed_elements: HashMap<ExprId, (i64, i64)>,
    /// The array operands that hold objects or arrays, and so no property.
    reference_arrays: HashSet<ExprId>,
    /// The operands that are an array with a scalar backing.
    scalar_arrays: HashSet<ExprId>,
    /// The operands whose declared representation is an ordinary array.
    ordinary_arrays: HashSet<ExprId>,
    /// Array operands that may run after a suspension, from the common occurrence index.
    suspended_array_operands: HashSet<ExprId>,
    /// The fields whose every read names an array whose length never falls
    /// (`field_relations::unshrunk_fields`); `None` where the program shrinks no array.
    unshrunk: Option<HashSet<(ShapeId, FieldId)>>,
    store_removals: HashMap<ExprId, u32>,
    /// The range of a module binding that is never reassigned and starts as a Number literal.
    constants: HashMap<BindingId, Range>,
    write_effects: write_effects::Analysis,
    /// The Number fields of class instances: the fields a walk follows the distance of when its
    /// function writes several.
    number_fields: HashSet<(ShapeId, FieldId)>,
    /// The increments that move a cursor and make room for the element stored at it.
    appends: HashMap<ExprId, (ShapeId, FieldId)>,
    /// The methods that return one field of their receiver.
    getters: HashMap<FunctionId, (ShapeId, FieldId)>,
    shapes: HashMap<FunctionId, calls::Shape>,
    /// The parameters nothing in the program changes, whatever the callers pass.
    read_only: HashSet<BindingId>,
    /// The local arrays no other name can reach (`private_arrays`).
    private_arrays: HashSet<BindingId>,
    /// The array fields no other name reaches, and the objects that differ (`fresh_slots`).
    fresh_slots: fresh_slots::Analysis,
    /// The private arrays that are lists, not typed arrays: a store at their length extends them
    /// (`room::relate_store_extension`).
    list_arrays: HashSet<BindingId>,
    /// The local arrays no call can reach: the private ones and those fixed by calls.
    unreached_arrays: HashSet<BindingId>,
    /// The local arrays only their own pushes and stores resize (`length_peaks::fixed_by_calls`).
    fixed_arrays: HashSet<BindingId>,
    /// The private arrays whose elements `Term::Elem` follows, with the limit of the element
    /// kind (`elements`).
    elements_of: HashMap<lengths::Reference, elements::ElementKind>,
    /// The array operands of the stores and fills through which `overwrites` follows an array
    /// that was not allocated in the function.
    replaceable: HashSet<ExprId>,
    has_owned_fields: bool,
    /// The declared kinds of expressions, used to tell a `concat` array argument from one item.
    kinds: crate::array_kinds::Kinds,
}
/// What the passes of `solve` give the walks: assumptions a later solve proves, and proofs drawn
/// from an earlier solve. Why not among the `Carriers`, which the program alone fixes: a walk reads
/// these only through `calls::Observed`, which records each read, so that a later solve can tell
/// whether the walk reads the same (`calls::Memo`).
#[derive(Default)]
struct Given {
    /// The range of the elements of an array of Numbers, by the array operand of a read. An
    /// assumption of the solve that holds it, which `array_families` proves before it is published.
    elements: HashMap<ExprId, Range>,
    /// The assumed range of each cell of the array an operand of `elements` names, for a family
    /// split into cells (`element_cells`).
    cells: HashMap<ExprId, element_cells::Ranges>,
    /// The array operands of `elements` that are only appended to, so that every position below
    /// the length holds an element.
    dense: HashSet<ExprId>,
    /// The number of elements the array of an operand of `elements` has at least.
    prefixes: HashMap<ExprId, u32>,
    /// The field relations and gaps the solve assumes (`field_invariants`).
    assumed: field_invariants::Assumed,
    /// How hard the search of each loop tries.
    effort: Effort,
    /// Whether `effort` kept a loop from searching its relations. Why not one of the
    /// reads `calls::Observed` records: it is no input of a walk. A replayed walk was taken, and
    /// noted here, by an earlier solve of the same emission or by one at the same effort.
    narrowed: std::sync::atomic::AtomicBool,
}

pub use typeudon_hir::effort::Effort;
impl<'a> Carriers<'a> {
    fn new_with_budget(
        program: &'a Program,
        budget: &typeudon_hir::budget::CompilationBudget,
    ) -> Self {
        let bitwise::PayloadSets {
            numbers: number_payloads,
            bigints: bigint_payloads,
            typed,
            references: reference_arrays,
            scalars: scalar_arrays,
            arrays: ordinary_arrays,
        } = bitwise::number_payloads(program);
        let read_only = crate::array_arguments::read_only_parameters(program);
        let names = private_arrays::Names::of(program);
        let private_arrays = names.fresh_locals(program);
        let unreached_arrays = private_arrays.clone();
        let bigints = bigint_bindings(program);
        let definitions = typeudon_hir::definitions::Definitions::of(program);
        let (
            write_effects,
            mutation,
            statement_facts,
            bounded_updates,
            collections,
            absent_local_observations,
            suspended_array_operands,
        ) = {
            let index = flow::Index::build(program);
            let writes =
                write_effects::Analysis::new_with_unreached(&index, budget, &unreached_arrays);
            let mutation = program
                .arrays_may_shrink
                .then(|| crate::array_mutation::analyze_with_index(&index, None));
            let statement_facts = index.statement_facts(!bigints.is_empty());
            let suspended_array_operands = if program.arrays_may_shrink {
                let suspension = crate::suspension::Analysis::build(program, &index);
                ordinary_arrays
                    .iter()
                    .copied()
                    .filter(|&id| suspension.after_expression(&index, id))
                    .collect()
            } else {
                HashSet::default()
            };
            (
                writes,
                mutation,
                statement_facts,
                bounded_updates::Analysis::new(&index, budget),
                collection_sizes::Origins::new(program, &definitions, &index),
                index.absent_local_observations(),
                suspended_array_operands,
            )
        };
        let typed_elements = typed
            .into_iter()
            .filter_map(|(id, kind)| Some((id, elements::typed_limits(kind)?)))
            .collect();
        let appends = field_relations::appends(program, &write_effects);
        let fresh_slots = fresh_slots::Analysis::new(program, &names);
        let fixed_arrays = super::length_peaks::fixed_by_calls(program, &read_only);
        // Why the arrays fixed by calls join only here: the footprints of `write_effects` came
        // from the arrays no call reaches, and a call that receives one reads it.
        let mut unreached_arrays = unreached_arrays;
        unreached_arrays.extend(fixed_arrays.iter().copied());
        let list_arrays = names.lists(program);
        let elements_of = elements::analyze(program, &names);
        let fields_of = |kind| {
            program
                .functions
                .values()
                .filter_map(|function| {
                    Some((function.object_shape?, function.object_fields.as_ref()?))
                })
                .flat_map(move |(shape, fields)| {
                    fields
                        .iter()
                        .filter(move |field| field.ty == ValueType::plain(kind))
                        .map(move |field| (shape, field.identity))
                })
                .collect::<HashSet<_>>()
        };
        let number_fields = fields_of(ScalarKind::Number);
        let bigint_fields = fields_of(ScalarKind::BigInt);
        Self {
            number_fields,
            bigint_fields,
            definitions,
            collections,
            upper_cache: relations::UpperCache::default(),
            program,
            bindings: program
                .modules
                .iter()
                .map(|d| (d.binding.id, d.binding.declared))
                .chain(
                    program
                        .functions
                        .values()
                        .flat_map(|f| f.parameters.iter().map(|p| (p.binding, p.ty))),
                )
                .collect(),
            bigints,
            statement_facts,
            absent_local_observations,
            bounded_updates,
            number_payloads,
            bigint_payloads,
            typed_elements,
            reference_arrays,
            scalar_arrays,
            ordinary_arrays,
            suspended_array_operands,
            unshrunk: mutation
                .as_ref()
                .map(|mutation| field_relations::unshrunk_fields(program, mutation)),
            store_removals: mutation
                .map(|mutation| mutation.into_store_removals())
                .unwrap_or_default(),
            constants: program
                .modules
                .iter()
                .filter(|d| !d.binding.mutable)
                .filter_map(|d| Some((d.binding.id, literal_range(&d.initializer)?)))
                .filter(|(_, range)| range.kind != IntegerKind::Int32)
                .collect(),
            write_effects,
            appends,
            getters: field_relations::returned_fields(program),
            shapes: calls::shapes(program, &read_only),
            read_only,
            private_arrays,
            fresh_slots,
            list_arrays,
            unreached_arrays,
            fixed_arrays,
            kinds: crate::array_kinds::Kinds::new(program),
            has_owned_fields: elements_of
                .keys()
                .any(|key| matches!(key, lengths::Reference::Field(..))),
            elements_of,
            replaceable: HashSet::default(),
        }
    }
}
fn bigint_bindings(program: &Program) -> HashSet<BindingId> {
    #[derive(Default)]
    struct Declared(HashSet<BindingId>);
    impl Visit for Declared {
        fn stmt(&mut self, stmt: &Stmt) {
            let declarations = match &stmt.kind {
                StmtKind::Declare(declarations) => declarations.as_slice(),
                StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } => declarations.as_slice(),
                _ => &[],
            };
            let for_of: Option<&Binding> = match &stmt.kind {
                StmtKind::ForOf { binding, .. } => Some(binding),
                _ => None,
            };
            let bindings = declarations.iter().map(|d| &d.binding).chain(for_of);
            self.0.extend(
                bindings
                    .filter(|binding| binding.declared == ValueType::plain(ScalarKind::BigInt))
                    .map(|binding| binding.id),
            );
            visit::walk_stmt(self, stmt);
        }
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } = &expr.kind
            {
                self.0.extend(
                    [fulfilled, rejected]
                        .into_iter()
                        .flatten()
                        .flat_map(|handler| &handler.parameters)
                        .filter(|p| p.declared == ValueType::plain(ScalarKind::BigInt))
                        .map(|p| p.id),
                );
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut declared = Declared::default();
    visit::program(&mut declared, program);
    declared.0.extend(
        program
            .functions
            .values()
            .flat_map(|f| &f.parameters)
            .filter(|p| p.ty == ValueType::plain(ScalarKind::BigInt))
            .map(|p| p.binding),
    );
    declared.0
}
impl Carriers<'_> {
    fn plain_int32(&self, expr: &Expr, ready_object_reads: bool) -> bool {
        let ty = match &expr.kind {
            ExprKind::Literal(Literal::Int32(_)) => Some(ValueType::plain(ScalarKind::UdonInt)),
            ExprKind::Local(id) | ExprKind::Module(id) => self.bindings.get(id).copied(),
            ExprKind::Get {
                target: FieldTarget::Behavior(id),
                ..
            } => self
                .program
                .fields
                .iter()
                .find(|field| field.identity == *id)
                .map(|field| field.ty),
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } if ready_object_reads => self.program.objects.shapes.get(shape).and_then(|fields| {
                fields.iter().find_map(|candidate| match candidate {
                    ReadyField::Scalar(value) if value.identity == *field => Some(value.ty),
                    ReadyField::ConstructedValue { identity, ty, .. } if identity == field => {
                        Some(*ty)
                    }
                    _ => None,
                })
            }),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.program.functions.get(function).and_then(|function| {
                match function.return_kind {
                    ReturnKind::Value(ty) => Some(ty),
                    ReturnKind::Void => None,
                }
            }),
            _ => None,
        };
        ty == Some(ValueType::plain(ScalarKind::UdonInt))
    }
}
/// The values behind calls and field reads that a walk gives `points`.
struct PieceOracle<'w, 'a>(&'w Walk<'a>);
impl points::Oracle for PieceOracle<'_, '_> {
    fn result(&self, function: FunctionId) -> Option<Vec<i64>> {
        if self.0.is_async(function) {
            return None;
        }
        self.0.observed.summary(&function)?.result_values()
    }
    fn field(&self, shape: ShapeId, field: FieldId) -> Option<Vec<i64>> {
        if !self.0.ready_object_reads {
            return None;
        }
        let range = *self.0.observed.field(&(shape, field))?;
        (range.kind == IntegerKind::Number)
            .then(|| points::values(&points::clip(self.0.observed.pieces((shape, field)), range)))
            .flatten()
    }
}
/// A function walk's accumulated return evidence, not the currently evaluated value.
#[derive(Clone, Default, PartialEq)]
struct ReturnFacts {
    numeric: calls::ResultRange,
    defined: calls::ResultRange,
    pieces: points::PieceSet,
    bits: Option<bits::Bits>,
    true_ranges: Option<Vec<calls::ResultRange>>,
    false_ranges: Option<Vec<calls::ResultRange>>,
    if_true: Option<Vec<calls::TrueFact>>,
    /// Ranges of the fields of this at exits the walk can follow.
    exit_fields: Option<Vec<(lengths::Reference, calls::Argument)>>,
    /// The lengths of the array fields of this against the array parameters at the returns.
    links: Option<Vec<calls::LengthLink>>,
    /// The distance of the array fields of this from their entry lengths at the returns.
    effects: Option<Vec<calls::LengthEffect>>,
    /// The length of the returned array against the array parameters at the returns.
    result_links: Option<Vec<calls::ResultLink>>,
    /// The array fields of the returned object against array fields of this at the returns.
    object_links: Option<Vec<calls::ObjectLink>>,
    /// How far the function moves the one field its footprint names, by kind of result.
    deltas: Vec<calls::FieldDelta>,
    /// The numeric result relative to each unchanged array parameter's length.
    bounds: Option<Vec<(usize, i64)>>,
    /// Whether every return gives a complete array, with no bare return or fallthrough.
    full_result: Option<bool>,
    presence: Option<coverage::Presence>,
    /// Receipt of the actual input-array group at normal exits, not the current parameter spelling.
    parameter_presence: Option<coverage::Presence>,
}

/// Facts of operands that have already run. A combining write reads its old value
/// from a place, not from a second expression.
struct EvaluatedOperands<'a> {
    left: Option<&'a Expr>,
    a: Option<Range>,
    left_coerced: Option<Range>,
    right: &'a Expr,
    b: Option<Range>,
    number_pair: bool,
    bigint_pair: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StoreExtent {
    Room,
    Extent,
    Removals(u32),
    Unknown,
}

struct Walk<'a> {
    /// The movement of a field the last call of the walk made, until its result is bound.
    call_outcome: Option<(ExprId, relations::Outcome)>,
    analysis: Analysis,
    /// Absent in a walk that only computes a provisional callee result.
    program: Option<&'a Program>,
    extents: &'a array_extents::Analysis,
    carriers: &'a Carriers<'a>,
    ready_object_reads: bool,
    /// The field ranges, contracts and caps the walk reads; see `calls::Observed`.
    observed: &'a calls::Observed<'a>,
    calls: journal::Journal<ExprId, calls::Site>,
    /// The call sites a walk reached only where the state was already dead, such as the right
    /// operand of `&&` after a test the assumed ranges make false.
    dead_calls: HashSet<ExprId>,
    /// The functions whose contracts the walk read for a call of another function made under the
    /// arguments of that call, which it has to be walked again for when they change.
    reads: HashSet<FunctionId>,
    return_facts: ReturnFacts,
    /// The array fields of `this` whose distance from the entry length the walk follows.
    resized_fields: Vec<(ShapeId, FieldId)>,
    /// The word facts of the last expression evaluation, not an expression-site cache.
    last_bits: bits::Bits,
    last_ordered: Option<real_bounds::Ordered>,
    /// The function being walked, when it returns a Boolean: its parameters, those it never
    /// assigns. Return-time ranges are kept separately in the return facts.
    parameters: Vec<BindingId>,
    unassigned: HashSet<BindingId>,
    /// Whether a call on `this` that the walk has made is of a function nobody has walked yet.
    provisional_fields: bool,
    /// The relations each loop's last search proposed and gave up, by the loop's body.
    dropped_relations: HashMap<StmtId, Vec<loop_invariants::Relation>>,
    /// The head range each search of a loop ended with for each local it started with, and the
    /// range it started with (`None` where it found none), by the loop's body and the place of the search in the walk of the loop.
    loop_heads: HashMap<(StmtId, u8), loop_invariants::SearchHeads>,
    /// How many searches of each loop the walk of it has made.
    search_ordinals: HashMap<StmtId, u8>,
    /// Fresh allocation/row sites reached in this walk; no state is imported from another walk.
    /// Repeated sites may still have old aliases. This is monotonic, not a proof fact.
    coverage_seen_origins: HashSet<coverage::ArrayId>,
    /// The array parameters of the function being walked that its body never assigns.
    array_parameters: Vec<(usize, BindingId)>,
    /// The required array parameters whose entry allocation length this function may relate to
    /// its result independently of later rebinding.
    entry_parameters: Vec<(usize, BindingId)>,
    /// The original shared parameter origin whose normal-exit receipt this walk observes.
    coverage_parameter: Option<BindingId>,
    /// The most elements the array parameters of the function being walked hold, by what every
    /// call passes (`Argument::length`).
    parameter_caps: HashMap<BindingId, u32>,
    frames: Vec<loop_invariants::Frame>,
    /// The range each ordinary field declared so far holds while the initializers run, which is
    /// its literal: no event has run, and neither the Inspector nor a sync has stored into it.
    initial_fields: HashMap<FieldId, Range>,
    defined_expressions: journal::Journal<ExprId, calls::ResultRange>,
    /// `const` locals declared so far; nothing writes them, so a read sees the declared value.
    constants: HashSet<BindingId>,
    /// `const flag = left < right` over literals and constants: a test of `flag` restates the
    /// comparison, which no write can have changed since the declaration.
    flags: HashMap<BindingId, Expr>,
    /// The tests that `relations::Predicate`s name.
    tests: HashMap<ExprId, Expr>,
    /// The parameters of the function being walked that its body never assigns.
    unwritten: HashSet<BindingId>,
    /// `const m = a | b | ...`: the operands that are constants or unwritten parameters, which still
    /// hold the values `m` was made from wherever `m` is read.
    or_operands: HashMap<BindingId, Vec<BindingId>>,
    /// The interval of a `+`, `-` or `*` of Numbers whose exact result passes 2^53 and so has no
    /// `Range`, as the visit just made computed it; an entry is replaced or removed on every visit
    /// of its expression, and only the walk of the parent that follows reads it.
    wide: HashMap<ExprId, (f64, f64)>,
    /// How far an expression's value is at most above the elements of an array, as the visit just
    /// made found it (`note_above`); replaced or removed on every visit, as `wide` is.
    above: HashMap<ExprId, (lengths::Reference, i64)>,
}
impl Walk<'_> {
    fn declarations(&mut self, declarations: &[Declaration], state: &mut State) {
        for declaration in declarations {
            let value = self.expr(&declaration.initializer, state);
            let bits = self.last_bits;
            let ordered = self.last_ordered;
            if !declaration.binding.mutable {
                self.constants.insert(declaration.binding.id);
                if self.constant_comparison(&declaration.initializer) {
                    self.flags
                        .insert(declaration.binding.id, declaration.initializer.clone());
                }
                self.record_or_operands(declaration.binding.id, &declaration.initializer);
            }
            let defined = self.defined_expression(&declaration.initializer);
            let points = points::of(&declaration.initializer, state, &self.piece_results());
            let stride = stride::of(&declaration.initializer, state, &self.analysis);
            let bounds = self.bounds_of(&declaration.initializer, value, state);
            bind(state, declaration.binding.id, value);
            self.bind_array_coverage(declaration.binding.id, &declaration.initializer, state);
            if let Some(bounds) = bounds {
                state.values_mut().set_value(declaration.binding.id, bounds);
            } else if let Some(ordered) = ordered {
                state
                    .values_mut()
                    .set_ordered(declaration.binding.id, ordered);
            }
            if let (Some(points), Some(_)) = (points, value) {
                state.record_points(declaration.binding.id, points);
            }
            if let (Some(stride), Some(_)) = (stride, value) {
                state.record_stride(declaration.binding.id, stride);
            }
            state.set_bits(declaration.binding.id, bits);
            self.note_predicate(declaration.binding.id, &declaration.initializer, state);
            self.note_outcome(declaration.binding.id, &declaration.initializer, state);
            self.relate_read(declaration.binding.id, &declaration.initializer, state);
            self.relate_element_read(declaration.binding.id, &declaration.initializer, state);
            state.defined.insert(declaration.binding.id, defined);
            if value.is_some() {
                self.relate_alias(declaration.binding.id, &declaration.initializer, state);
                self.relate_cursor(declaration.binding.id, &declaration.initializer, state);
            }
            if let Some(copy) = self.relate_array_store(
                &lengths::Reference::Local(declaration.binding.id),
                &declaration.initializer,
                state,
            ) {
                lengths::record_copy_range(copy, state);
            }
            self.seed_elems(declaration, state);
        }
    }
    fn constant_comparison(&self, expr: &Expr) -> bool {
        let ExprKind::Binary {
            operator,
            left,
            right,
        } = &expr.kind
        else {
            return false;
        };
        let steady = |operand: &Expr| match &operand.kind {
            ExprKind::Literal(Literal::Number(_)) => true,
            ExprKind::Local(id) => self.constants.contains(id),
            _ => false,
        };
        operator.mirrored().is_some() && steady(left) && steady(right)
    }
    fn place(&mut self, place: &Place, state: &mut State) {
        match place {
            Place::Field { receiver, .. } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
            }
            Place::Index { array, index } => {
                self.place_index(array, index, state, |_, _| StoreExtent::Room);
                self.forget_elems(array, state);
            }
            Place::Local(_) | Place::Module(_) => {}
        }
    }
    /// Evaluates the operands of an element place and records what the access has: the room
    /// below the length, and whether a store leaves no hole. `survives` says what holds once the
    /// right side has run: the relation, the extent, or a separately bounded removal.
    fn place_index(
        &mut self,
        array: &Expr,
        index: &Expr,
        state: &mut State,
        survives: impl Fn(&Self, &State) -> StoreExtent,
    ) {
        self.expr(array, state);
        self.expr(index, state);
        let before = self.record_room(array, index, state);
        let survives = survives(self, state);
        if survives != StoreExtent::Room {
            self.analysis.room.forget(array.id);
        }
        self.record_store_room(array, index, survives, before);
    }
    /// `x % array.length` where a relation leaves the array non-empty, so the divisor is at least
    /// one though its range alone allows zero.
    fn remainder_by_length_range(
        &self,
        operator: BinaryOperator,
        divisor: &Expr,
        a: Range,
        b: Range,
        state: &State,
    ) -> Option<Range> {
        let ExprKind::Get {
            target: FieldTarget::ArrayLength,
            receiver: Some(array),
        } = &divisor.kind
        else {
            return None;
        };
        (operator == BinaryOperator::Remainder && a.min >= 0 && self.non_empty(array, state))
            .then(|| a.binary(operator, Range { min: 1, ..b }))
            .flatten()
    }
    /// `x % m` where `x` is a sum, difference or product of finite integer-valued Numbers whose
    /// exact result may pass 2^53, so that no `Range` denotes it (`h * 131 + k` for an `h` assumed
    /// up to 2^52). Why the result is still an integer in `(-m, m)`: IEEE addition and
    /// multiplication of finite integer-valued doubles give a finite integer-valued double, and
    /// the remainder takes the dividend's sign and is smaller in magnitude than the divisor.
    /// The bounds are only used for the sign of the dividend, which the monotone rounding of
    /// `f64` keeps.
    fn remainder_of_wide_integer(
        &self,
        operator: BinaryOperator,
        dividend: &Expr,
        divisor: Range,
    ) -> Option<Range> {
        if operator != BinaryOperator::Remainder
            || divisor.min <= 0
            || divisor.kind != IntegerKind::Number
        {
            return None;
        }
        let (low, high) = self.wide.get(&dividend.id).copied()?;
        let bound = i128::from(divisor.max) - 1;
        let (min, max) = (
            if low >= 0.0 { 0 } else { -bound },
            if high <= 0.0 { 0 } else { bound },
        );
        Range::new(min, max)
    }
    /// Keeps in `wide` the interval of a sum, difference or product of finite integer-valued
    /// Numbers that no `Range` denotes because its exact value may pass 2^53.
    #[allow(clippy::too_many_arguments)]
    fn note_wide(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        a: Option<Range>,
        b: Option<Range>,
        result: Option<Range>,
        id: ExprId,
    ) {
        const LIMIT: f64 = 1e300;
        self.wide.remove(&id);
        if result.is_some()
            || !matches!(
                operator,
                BinaryOperator::Addition
                    | BinaryOperator::Subtraction
                    | BinaryOperator::Multiplication
            )
        {
            return;
        }
        let interval = |walk: &Self, expr: &Expr, range: Option<Range>| match range {
            Some(range) if range.kind == IntegerKind::Number => {
                Some((range.min as f64, range.max as f64))
            }
            Some(_) => None,
            None => walk.wide.get(&expr.id).copied(),
        };
        let (Some((p, q)), Some((c, d))) = (interval(self, left, a), interval(self, right, b))
        else {
            return;
        };
        let (low, high) = match operator {
            BinaryOperator::Addition => (p + c, q + d),
            BinaryOperator::Subtraction => (p - d, q - c),
            _ => {
                let products = [p * c, p * d, q * c, q * d];
                (
                    products.iter().copied().fold(f64::INFINITY, f64::min),
                    products.iter().copied().fold(f64::NEG_INFINITY, f64::max),
                )
            }
        };
        if low.abs() < LIMIT && high.abs() < LIMIT {
            self.wide.insert(id, (low, high));
        }
    }
    /// The operator transfer shared by a binary expression and a combining write.
    /// Extra facts of a written left expression are used only where that expression exists.
    fn evaluated_binary_result(
        &self,
        operator: BinaryOperator,
        operands: EvaluatedOperands<'_>,
        quotient: Option<Range>,
        state: &State,
    ) -> Option<Range> {
        let EvaluatedOperands {
            left,
            a,
            left_coerced,
            right,
            b,
            number_pair,
            bigint_pair,
        } = operands;
        a.zip(b)
            .and_then(|(a, b)| a.binary(operator, b))
            .or(quotient)
            .or_else(|| {
                let left = left?;
                if operator != BinaryOperator::BitwiseOR {
                    return None;
                }
                if b == Range::number(0.0) {
                    self.truncated_quotient(left)
                } else if a == Range::number(0.0) {
                    self.truncated_quotient(right)
                } else {
                    None
                }
            })
            .or_else(|| a.zip(b).and_then(|(a, b)| bitwise::native(operator, a, b)))
            .or_else(|| {
                (operator == BinaryOperator::BitwiseAnd && bigint_pair)
                    .then(|| Range::bigint_and(a, b))
                    .flatten()
            })
            .or_else(|| {
                left?;
                self.remainder_by_length_range(operator, right, a?, b?, state)
            })
            .or_else(|| self.remainder_of_wide_integer(operator, left?, b?))
            .or_else(|| {
                number_pair
                    .then(|| {
                        let right_coerced = if left.is_some() {
                            self.coerced_operand(right, b, state).or(b)
                        } else {
                            b
                        };
                        bitwise::range(operator, left, left_coerced, right, right_coerced)
                    })
                    .flatten()
            })
    }
    fn binary_range(
        &mut self,
        id: ExprId,
        operator: &BinaryOperator,
        left: &Expr,
        right: &Expr,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        let a = self.expr(left, state);
        let left_bits = self.last_bits;
        // Why before the right side runs: an assignment there rewrites the fact the left read used.
        let left_coerced = self.coerced_operand(left, a, state).or(a);
        let b = self.expr(right, state);
        let right_bits = self.last_bits;
        // Why only effect-free operands: the classes are read here, after both ran.
        let integral_quotient = (*operator == BinaryOperator::Division
            && crate::effects::reads_only(left)
            && crate::effects::reads_only(right))
        .then(|| {
            let divisor = stride::of(right, state, &self.analysis)?;
            if divisor.modulus != 0 || divisor.residue == 0 {
                return None;
            }
            let dividend = a?;
            let quotient = |class| stride::quotient_range(dividend, class, divisor.residue);
            stride::of(left, state, &self.analysis)
                .and_then(quotient)
                .or_else(|| self.linear_stride(left, state).and_then(quotient))
        })
        .flatten();
        let operands = EvaluatedOperands {
            left: Some(left),
            a,
            left_coerced,
            right,
            b,
            number_pair: self.carriers.number_payloads.contains(&left.id)
                && self.carriers.number_payloads.contains(&right.id),
            bigint_pair: self.carriers.bigint_payloads.contains(&left.id)
                && self.carriers.bigint_payloads.contains(&right.id),
        };
        let result = self.evaluated_binary_result(*operator, operands, integral_quotient, state);
        if result.is_some_and(|range| range.kind == IntegerKind::Number)
            && matches!(
                operator,
                BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOR
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight
                    | BinaryOperator::ShiftRightZeroFill
            )
        {
            *word = left_bits.binary(*operator, right_bits);
        }
        let result = match (operator, &left.kind, &right.kind) {
            (BinaryOperator::Subtraction, ExprKind::Local(counter), ExprKind::Local(amount)) => {
                Self::multiple_difference(state, *counter, *amount, result)
            }
            _ => result,
        };
        let result = self.narrowed_binary(*operator, left, right, result, state);
        self.note_wide(*operator, left, right, a, b, result, id);
        result
    }
    fn assign_range(
        &mut self,
        expr: &Expr,
        operator: &AssignmentOperator,
        target: &Place,
        value: &Expr,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        if let Place::Index { array, index } = target {
            // The right side runs between the operands and the store, so it must not be able to
            // move what the relation about the index and the length rests on. Why the extent
            // outlives a right side the relation does not: it needs only that the length stays.
            let pure = crate::effects::reads_only(value);
            self.place_index(array, index, state, |walk, state| {
                if pure {
                    StoreExtent::Room
                } else {
                    walk.store_extent_after_value(array, index, value, state)
                }
            });
        } else {
            self.place(target, state);
        }
        let old = match target {
            Place::Local(id) => self.carriers.bounded_updates.write(
                *id,
                expr,
                state.values().get(id).copied(),
                false,
            ),
            Place::Field { target, receiver } => {
                self.field_value(*target, receiver.as_deref(), state)
            }
            // Compound assignment reads the element before its right side runs, just as an
            // index update does. The value of that read is the left operand of the operation.
            Place::Index { array, index } if *operator != AssignmentOperator::Assign => {
                self.element_range(array, index, state)
            }
            _ => None,
        };
        let old_bits = match target {
            Place::Local(id) => state.bits(*id),
            Place::Field { target, receiver } => field_values::key(*target, receiver.as_deref())
                .map_or_else(bits::Bits::default, |key| state.fields().bits(&key)),
            _ => bits::Bits::default(),
        };
        let logical = operator.to_logical_operator().is_some();
        let before = logical.then(|| state.clone());
        let rhs = self.expr(value, state);
        let value_bits = self.last_bits;
        let rhs_ordered = self.last_ordered;
        // An exact compound division. Why only an effect-free right side: the classes of the old
        // local and of the right side are read here, after it ran.
        // A plain assignment already evaluated its complete right side, even if Write
        // recognizes it as a combination. Only a genuine compound has an implicit old read.
        let combined = (*operator != AssignmentOperator::Assign)
            .then(|| expr.write()?.combined())
            .flatten();
        let compound_quotient = (combined
            .is_some_and(|(operator, _)| operator == BinaryOperator::Division)
            && crate::effects::reads_only(value))
        .then(|| {
            let Place::Local(id) = target else {
                return None;
            };
            let dividend = state.stride_of(*id)?;
            let divisor = stride::of(value, state, &self.analysis)?;
            (divisor.modulus == 0)
                .then_some((dividend, divisor.residue))
                .and_then(|(class, divisor)| stride::quotient_range(old?, class, divisor))
        })
        .flatten();
        let result = if *operator == AssignmentOperator::Assign {
            rhs
        } else {
            combined.and_then(|(operator, operand)| {
                let Operand::Value(right) = operand else {
                    return None;
                };
                let operands = EvaluatedOperands {
                    left: None,
                    a: old,
                    left_coerced: old,
                    right,
                    b: rhs,
                    // Number bitwise operators accept two Numbers or two BigInts.
                    // The checked Number right side is enough for the old target.
                    number_pair: self.carriers.number_payloads.contains(&right.id),
                    bigint_pair: self.carriers.bigint_payloads.contains(&expr.id)
                        && self.carriers.bigint_payloads.contains(&right.id),
                };
                self.evaluated_binary_result(operator, operands, compound_quotient, state)
            })
        };
        if result.is_some_and(|range| range.kind == IntegerKind::Number)
            || (result.is_none() && self.carriers.number_payloads.contains(&expr.id))
        {
            *word = bits::assignment(*operator, old_bits, value_bits);
        }
        if let Place::Index { array, index } = target {
            // A logical assignment stores its right side or nothing.
            let (stored, above) = match operator.to_binary_operator() {
                _ if *operator == AssignmentOperator::Assign || logical => {
                    (rhs, self.above.get(&value.id).cloned())
                }
                operator => (result, self.above_old(array, operator, rhs)),
            };
            self.store_elems(array, stored, above, state);
            if *operator == AssignmentOperator::Assign {
                self.replace_next(array, index, value, state);
            }
        }
        // Why no step, congruence or multiple then: each relates the new value to what the target
        // holds now, and the write combined what it held before the right side ran.
        let rewritten = self.may_rewrite(target, value);
        let change = expr
            .write()
            .and_then(|write| write.combined())
            .filter(|_| !rewritten);
        let result = match (change, target) {
            (
                Some((BinaryOperator::Subtraction, Operand::Value(amount))),
                Place::Local(counter),
            ) if matches!(amount.kind, ExprKind::Local(_)) => {
                let ExprKind::Local(amount) = amount.kind else {
                    unreachable!()
                };
                Self::multiple_difference(state, *counter, amount, result)
            }
            _ => result,
        };
        if let Place::Field {
            target: FieldTarget::Object { shape, field },
            ..
        } = target
        {
            self.record_field_relations(expr, target, (*shape, *field), rewritten, state);
        }
        if *operator == AssignmentOperator::Assign
            && let Place::Index { array, index } = target
            && crate::effects::reads_only(value)
        {
            self.relate_store_room(array, index, state);
        }
        let result = if rewritten {
            result
        } else {
            self.narrowed_write(
                expr,
                target.direct_local().map_or(result, |id| {
                    self.carriers.bounded_updates.write(id, expr, result, true)
                }),
                state,
            )
        };
        if let Some(before) = before {
            *state = join(std::mem::take(state), &before);
        }
        if let Place::Local(id) = target {
            // The implicit left read precedes the RHS. Keep its joined range separate
            // from both the post-RHS state and the range of the stored result.
            if state.live && *operator == AssignmentOperator::ShiftRightZeroFill {
                self.analysis.old_stores.record(expr.id, old);
            }
            let defined = if *operator == AssignmentOperator::Assign {
                self.defined_expression(value)
            } else {
                calls::ResultRange::from(result)
            };
            // A proved range means the sum did not wrap, so the local moved by the amount.
            let steps = match change {
                Some((BinaryOperator::Addition, Operand::Value(value))) => vec![(1, value)],
                Some((BinaryOperator::Subtraction, Operand::Value(value))) => vec![(-1, value)],
                _ if *operator == AssignmentOperator::Assign && !rewritten => {
                    spine::steps(*id, value, &|operand| {
                        self.analysis.raw(operand.id).is_some_and(|range| {
                            range.kind != IntegerKind::BigInt && range.fits_int32()
                        })
                    })
                    .unwrap_or_default()
                }
                _ => Vec::new(),
            };
            let moved = if result.is_none() {
                None
            } else if !steps.is_empty() {
                self.moved_steps(*id, &steps, state)
            } else if *operator == AssignmentOperator::Assign && !rewritten {
                self.moved_by_assignment(*id, value, state)
            } else {
                None
            }
            .or_else(|| {
                let Some((
                    operator @ (BinaryOperator::ShiftLeft | BinaryOperator::BitwiseOR),
                    Operand::Value(amount),
                )) = change
                else {
                    return None;
                };
                self.rewritten_local(*id, operator, amount, old, state)
            });
            let points = (*operator == AssignmentOperator::Assign)
                .then(|| points::of(value, state, &self.piece_results()))
                .flatten();
            let stride = if *operator == AssignmentOperator::Assign {
                stride::of(value, state, &self.analysis)
            } else {
                change.and_then(|(operator, operand)| {
                    stride::after_compound(operator, *id, operand.value()?, state, &self.analysis)
                })
            };
            let multiple = multiples::stepped_by(expr)
                .filter(|amount| !rewritten && state.divisor_of(*id) == Some(*amount));
            let bounds = (*operator == AssignmentOperator::Assign && !rewritten)
                .then(|| self.bounds_of(value, result, state))
                .flatten();
            bind(state, *id, result);
            if *operator == AssignmentOperator::Assign {
                self.bind_array_coverage(*id, value, state);
            }
            if let Some(bounds) = bounds {
                state.values_mut().set_value(*id, bounds);
            } else if *operator == AssignmentOperator::Assign
                && let Some(ordered) = rhs_ordered
            {
                state.values_mut().set_ordered(*id, ordered);
            }
            if let (Some(points), Some(_)) = (points, result) {
                state.record_points(*id, points);
            }
            state.set_bits(*id, *word);
            if let (Some(stride), Some(_)) = (stride, result) {
                state.record_stride(*id, stride);
            }
            if let (Some(amount), Some(_)) = (multiple, result) {
                state.record_divisor(*id, amount);
            }
            if let Some(moved) = moved {
                state.relations = moved;
                self.tighten(*id, state);
            }
            state.defined.insert(*id, defined);
            if *operator == AssignmentOperator::Assign && !rewritten {
                self.relate_read(*id, value, state);
                self.relate_element_read(*id, value, state);
                if result.is_some() {
                    self.relate_alias(*id, value, state);
                    self.relate_cursor(*id, value, state);
                }
            }
        } else if matches!(
            target,
            Place::Field {
                target: FieldTarget::Object { .. },
                ..
            }
        ) && state.live
        {
            self.analysis.old_stores.record(expr.id, old);
            let shape = (*operator == AssignmentOperator::Assign)
                .then(|| self.shape_of_store(value, result, state))
                .flatten();
            self.analysis.stores.record_shaped(expr.id, result, shape);
        }
        result
    }
    fn update_range(
        &mut self,
        expr: &Expr,
        target: &Place,
        operator: &UpdateOperator,
        prefix: &bool,
        state: &mut State,
    ) -> Option<Range> {
        // Why read before the raise: the element it counts is the one the store found.
        let mut counted = None;
        if let Place::Index { array, index } = target {
            self.place_index(array, index, state, |_, _| StoreExtent::Room);
            counted = self.element_range(array, index, state);
        } else {
            self.place(target, state);
        }
        let old = match target {
            Place::Local(id) => self.carriers.bounded_updates.write(
                *id,
                expr,
                state.values().get(id).copied(),
                false,
            ),
            Place::Field { target, receiver } => {
                self.field_value(*target, receiver.as_deref(), state)
            }
            // The expression has `old + 1` also where the store wraps it.
            Place::Index { .. } => counted,
            _ => None,
        };
        let delta = Range {
            min: 1,
            max: 1,
            kind: old.map_or(IntegerKind::Number, |r| r.kind),
        };
        let sign = if *operator == UpdateOperator::Increment {
            1
        } else {
            -1
        };
        let new = old.and_then(|old| old.displaced(sign));
        let new = self.narrowed_write(
            expr,
            target.direct_local().map_or(new, |id| {
                self.carriers.bounded_updates.write(id, expr, new, true)
            }),
            state,
        );
        if let Place::Index { array, .. } = target {
            let operator = if *operator == UpdateOperator::Increment {
                BinaryOperator::Addition
            } else {
                BinaryOperator::Subtraction
            };
            let above = self.above_old(array, Some(operator), Some(delta));
            self.store_elems(array, new, above, state);
        }
        // Why the cap: the element stored at the old count makes the array that long, and an
        // array is never longer than Int32 holds, so the count after the store is below it too.
        let new = new.map(|range| {
            if self.carriers.appends.contains_key(&expr.id) {
                Range {
                    max: range.max.min(i64::from(i32::MAX)).max(range.min),
                    ..range
                }
            } else {
                range
            }
        });
        if let Place::Field {
            target: FieldTarget::Object { shape, field },
            ..
        } = target
        {
            self.record_field_relations(expr, target, (*shape, *field), false, state);
        }
        if let Place::Local(id) = target {
            let stride = state
                .stride_of(*id)
                .and_then(|class| class.shifted(stride::Congruence::exact(sign), 1));
            let moved = new.and_then(|_| self.moved_local(*id, sign, None, state));
            bind(state, *id, new);
            if let (Some(stride), Some(_)) = (stride, new) {
                state.record_stride(*id, stride);
            }
            if let Some(moved) = moved {
                state.relations = moved;
                self.tighten(*id, state);
            }
        } else if matches!(
            target,
            Place::Field {
                target: FieldTarget::Object { .. },
                ..
            }
        ) && state.live
        {
            self.analysis.old_stores.record(expr.id, old);
            self.analysis.stores.record(expr.id, new);
        }
        if *prefix { new } else { old }
    }
    fn expr(&mut self, expr: &Expr, state: &mut State) -> Option<Range> {
        let mut word = bits::Bits::default();
        self.last_ordered = None;
        let range = self.expr_with_bits(expr, state, &mut word);
        if state.live {
            // Capture the actual result at this call, before the shared
            // conservative host effect ends facts about the source collection.
            if let Some(minimum) = self.carriers.collections.snapshot_minimum(expr, state) {
                self.analysis.local_length.record(expr.id, Some(-minimum));
            }
            self.carriers.collections.observe(expr, state);
        }
        // Why only the reads the extents bound: those are the reads of arrays, and the bound is
        // what the solve adds to.
        if state.live
            && let ExprKind::Local(local) = expr.kind
            && self.extents.minimum(expr.id, |_| 0).is_some()
        {
            let least = self.local_length(local, state);
            self.analysis.local_length.record(expr.id, Some(-least));
        }
        self.last_bits = match range {
            Some(range) if range.kind == IntegerKind::Number => {
                word.meet(bits::Bits::from_range(range))
            }
            None if self.carriers.number_payloads.contains(&expr.id) => word,
            _ => bits::Bits::default(),
        };
        self.note_above(expr, range, state);
        range
    }
    fn expr_with_bits(
        &mut self,
        expr: &Expr,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        if !state.live {
            self.defined_expressions
                .insert(expr.id, calls::ResultRange::Top);
            self.skip_dead(expr);
            return None;
        }
        let value = match &expr.kind {
            ExprKind::SetCaughtScalar { value, .. }
            | ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::ViewIs { value, .. } => {
                self.expr(value, state);
                None
            }
            // A read of the Number arm of a union holds the range the walk has for the value
            // under it: a range is only there for a value that is a Number.
            ExprKind::MixedNarrow { value, to } => {
                let range = self.expr(value, state);
                range.filter(|range| {
                    range.kind != IntegerKind::BigInt && *to == ValueType::plain(ScalarKind::Number)
                })
            }

            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. } => self.operator_range(expr, state, word),
            ExprKind::Call { .. } | ExprKind::New { .. } => self.call_range(expr, state, word),
            ExprKind::NumberText { value, .. } => {
                self.number_text_range(expr.id, value, state, word)
            }
            ExprKind::Get { .. } => self.field_range(expr, state, word),
            ExprKind::Await(argument) => {
                self.expr(argument, state);
                // Only heap-derived facts can change while suspended; locals
                // are not writable by the callee or by a handler (handlers
                // capture immutable scalars only), so their intervals stay.
                // Why only the lengths of stable arrays survive beside the locals: no event
                // shortens an array nothing shortens, and any other fact is about the heap.
                let suspended = write_effects::Effects {
                    unknown: true,
                    ..Default::default()
                };
                state.relations.effect_except(&suspended, self.extents, &|reference| {
                    matches!(reference, lengths::Reference::Local(id) if self.carriers.read_only.contains(id))
                });
                state.lengths_mut().clear();
                state.fields_mut().clear();
                // Why the elements too: a handler that captured a private array stores into it
                // while the function is suspended.
                state.drop_hulls(|_| true);
                // Awaiting a call of an async function that never completes normally throws
                // here, so nothing after it in this path runs. A promise that a handler may
                // recover (`await p.then(..)`) or one held in a variable is not that call.
                if self.awaits_a_throwing_async_call(argument) {
                    state.live = false;
                }
                None
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                // Registering a handler does not suspend the caller.
                self.expr(promise, state);
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    self.handler(handler, state);
                }
                None
            }
            ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::This
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => self.children_range(expr, state),
        };
        let defined = self.expression_when_defined(expr, value, state);
        self.defined_expressions.insert(expr.id, defined);
        if value.is_none()
            && matches!(
                expr.kind,
                ExprKind::Index(_) | ExprKind::Local(_) | ExprKind::Call { .. }
            )
        {
            let known = match defined {
                calls::ResultRange::Known(range) => Some(range),
                _ => None,
            };
            self.analysis.when_defined.upsert(expr.id, known, |slot| {
                *slot = match (*slot, known) {
                    (Some(old), Some(next)) => old.typed_join(next),
                    _ => None,
                };
            });
        }
        self.invalidate_relations(expr, value, state);
        let mut copy_range = None;
        if let ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            target,
            value: stored,
        } = &expr.kind
        {
            let reference = match target {
                Place::Local(id) => Some(lengths::Reference::Local(*id)),
                Place::Field { target, receiver } => {
                    field_values::key(*target, receiver.as_deref())
                }
                _ => None,
            };
            if let Some(reference) = reference {
                copy_range = self.relate_array_store(&reference, stored, state);
                if matches!(reference, lengths::Reference::Field(..)) {
                    self.relate_field_store(&reference, stored, state);
                }
            }
            if let Place::Index { array, index } = target {
                if crate::effects::reads_only(stored) {
                    self.relate_store_extension(array, index, state);
                } else if self.room_survives(array, index, stored, state) {
                    // Why also an impure value: a call that moves neither the index nor the
                    // length leaves the appended position as certain as a literal does.
                    self.relate_store_extension(array, index, state);
                }
            }
        }
        // What this node changes is asked once, and every fact below is dropped by it.
        let footprint = self.carriers.write_effects.node(expr);
        // A footprint names no local, so the paths through an assigned one are dropped here.
        let assigned = crate::effects::assigned_local(expr);
        let change = crate::effects::array_change(expr);
        // Why not for a store: `store_elems` has joined the value it wrote. Why before the
        // coverage: a `fill` starts a hull there (`replace_all`).
        if let Some(named) = change.named
            && named.kind != ChangeKind::Store
        {
            self.forget_elems(named.array, state);
        }
        self.apply_coverage(expr, state, &footprint, assigned);
        let rebound =
            |reference: &lengths::Reference| assigned.is_some_and(|id| reference.uses_binding(id));
        // Why the lengths of arrays no call resizes stay: only a push or a store to the array
        // itself changes one.
        let resized = lengths::resized(change.named);
        let fixed = &self.carriers.fixed_arrays;
        state.lengths_mut().retain(|reference, _| {
            if matches!(reference, lengths::Reference::Local(id) if fixed.contains(id)) {
                return resized.as_ref() != Some(reference);
            }
            !footprint.touches(reference)
                && !footprint.resizes.may(reference)
                && !rebound(reference)
        });
        if let Some(copy) = copy_range {
            lengths::record_copy_range(copy, state);
        }
        // Why a change that names its array ends no other hull: an array with a hull is written
        // through its own name alone (`Names::holds_only`). Why a local's stays whatever else
        // runs: no other code reaches it.
        if self.carriers.has_owned_fields && change.others {
            state.drop_hulls(|reference| !matches!(reference, lengths::Reference::Local(_)));
        }
        if change.others && !state.replaced.is_empty() {
            let replaced = state.replaced.clone();
            state.drop_hulls(|reference| replaced.contains_key(reference));
        }
        state
            .fields_mut()
            .retain_keys(|field| !footprint.touches(field) && !rebound(field));
        if let ExprKind::Call {
            target: CallTarget::Project { function, kind, .. },
            receiver,
            ..
        } = &expr.kind
        {
            // Why the fields the callee leaves behind are known after a call on `this`: they are
            // the ranges its walk found at every return, under what it assumed where it started,
            // which this call has just checked. Why not after an async call: it returns before
            // the body ends.
            if matches!(
                kind,
                CallableKind::ObjectMethod | CallableKind::InstanceMethod
            ) && receiver
                .as_deref()
                .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
                && !self.is_async(*function)
                && state.live
                && let Some(summary) = self.observed.summary(function)
            {
                for (key, range, bits) in summary.exit_fields() {
                    if !state.fields().contains_key(key)
                        && let Some(range) = range
                    {
                        state.fields_mut().insert(key.clone(), range);
                    }
                    let word = state.fields().bits(key).meet(bits);
                    state.fields_mut().set_bits(key, word);
                }
            }
        } else {
            self.remember_stored_field(expr, value, *word, state);
        }
        let value = match (&expr.kind, value) {
            (
                ExprKind::Binary { .. } | ExprKind::Unary { .. } | ExprKind::Call { .. },
                Some(range),
            ) => Some(points::tighten(expr, range, state, &self.piece_results())),
            _ => value,
        };
        let value = value.map(|range| word.restrict(range));
        self.last_ordered = if !state.live || value.is_some() {
            None
        } else if matches!(expr.kind, ExprKind::Conditional { .. }) {
            self.last_ordered
        } else {
            self.ordered_at(expr, state, value)
        };
        self.record_range(expr, value, state);
        self.record_array_read(expr, state);
        value
    }
    /// The range of a literal, a variable or an operator expression, part of [`Self::expr_with_bits`].
    fn operator_range(
        &mut self,
        expr: &Expr,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        match &expr.kind {
            ExprKind::Literal(Literal::Number(n)) => {
                use oxc_ecmascript::ToInt32;
                *word = bits::Bits::exact(n.to_int_32() as u32);
                Range::number(*n)
            }
            ExprKind::Literal(Literal::Int32(n)) => {
                Range::number(f64::from(*n)).and_then(|r| r.cast(IntegerKind::Int32))
            }
            ExprKind::Literal(Literal::BigInt(n)) => bigint_literal(n.as_str()),
            ExprKind::Local(id) => {
                *word = state.bits(*id);
                self.narrowed_local(
                    *id,
                    self.carriers
                        .bounded_updates
                        .read(*id, state.values().get(id).copied()),
                    state,
                )
            }
            ExprKind::Module(id) => self.carriers.constants.get(id).copied(),
            ExprKind::Unary { operator, argument } => {
                let value = self.expr(argument, state);
                match operator {
                    UnaryOperator::BitwiseNot => *word = self.last_bits.not(),
                    UnaryOperator::UnaryPlus => *word = self.last_bits,
                    _ => {}
                }
                value.and_then(|value| value.unary(*operator)).or_else(|| {
                    // `~` of any Number is an Int32, whatever is known of the operand.
                    (*operator == UnaryOperator::BitwiseNot
                        && self.carriers.number_payloads.contains(&argument.id))
                    .then(|| Range::new(i32::MIN.into(), i32::MAX.into()))
                    .flatten()
                })
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.binary_range(expr.id, operator, left, right, state, word),
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                if *operator != LogicalOperator::Coalesce && boolean_form(left) {
                    // The right operand runs only where the left answers true (`&&`) or false
                    // (`||`), so it is walked under what that answer says, like a condition.
                    let (yes, no) = self.condition(left, std::mem::take(state));
                    let (mut run, skip) = if *operator == LogicalOperator::And {
                        (yes, no)
                    } else {
                        (no, yes)
                    };
                    self.expr(right, &mut run);
                    *state = join(skip, &run);
                    None
                } else {
                    let value = self.expr(left, state);
                    // The present path takes the value already evaluated on the left. Looking
                    // through a saved read to its operands here would see later stores.
                    let left_value = match (*operator, value) {
                        (LogicalOperator::Coalesce, None)
                            if self.carriers.number_payloads.contains(&left.id) =>
                        {
                            match self.defined_expression(left) {
                                calls::ResultRange::Known(range) => Some(range),
                                _ => None,
                            }
                        }
                        (LogicalOperator::Coalesce, None) => self.element_when_defined(left, state),
                        _ => value,
                    };
                    // The fallback of a `??` never answers for a read that is proved to find an
                    // element, or for a number literal (a constant written in for the read).
                    // Why not the covered length: `element_inside` is the proof that drops the
                    // emitted presence check, so the two must agree.
                    let present = left_value.filter(|_| {
                        *operator == LogicalOperator::Coalesce
                            && match &left.kind {
                                ExprKind::Index(typeudon_hir::IndexRead {
                                    array, index, ..
                                }) => self.element_inside(array, index),
                                ExprKind::Literal(Literal::Number(_)) => true,
                                _ => false,
                            }
                    });
                    let mut branch = state.clone();
                    let right = self.expr(right, &mut branch);
                    *state = join(std::mem::take(state), &branch);
                    // Why the join still has to exist: the unreached fallback is emitted into
                    // the same cell.
                    let joined = left_value.zip(right).and_then(|(a, b)| a.typed_join(b));
                    joined.map(|joined| present.unwrap_or(joined))
                }
            }
            ExprKind::Conditional { test, yes, no } => {
                let (mut yes_state, mut no_state) = self.condition(test, state.clone());
                let yes_value = self.expr(yes, &mut yes_state);
                let yes_bits = self.last_bits;
                let yes_ordered = yes_value
                    .and_then(real_bounds::Ordered::from_range)
                    .or(self.last_ordered);
                let no_value = self.expr(no, &mut no_state);
                let no_ordered = no_value
                    .and_then(real_bounds::Ordered::from_range)
                    .or(self.last_ordered);
                self.last_ordered = match (yes_state.live, no_state.live) {
                    (true, true) => yes_ordered.zip(no_ordered).and_then(|(a, b)| a.join(b)),
                    (true, false) => yes_ordered,
                    (false, true) => no_ordered,
                    _ => None,
                };
                *word = match (yes_state.live, no_state.live) {
                    (true, true) => yes_bits.join(self.last_bits),
                    (true, false) => yes_bits,
                    (false, true) => self.last_bits,
                    _ => bits::Bits::default(),
                };
                let value = match (yes_state.live, no_state.live) {
                    (true, true) => yes_value.zip(no_value).and_then(|(a, b)| a.typed_join(b)),
                    (true, false) => yes_value,
                    (false, true) => no_value,
                    _ => None,
                };
                *state = join(yes_state, &no_state);
                value
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => self.assign_range(expr, operator, target, value, state, word),
            ExprKind::Update {
                target,
                operator,
                prefix,
            } => self.update_range(expr, target, operator, prefix, state),
            _ => self.children_range(expr, state),
        }
    }
    /// The range of a call or a construction, part of [`Self::expr_with_bits`].
    fn call_range(
        &mut self,
        expr: &Expr,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                // A method called on `this` runs on the object whose fields the caller's
                // relations name.
                let same_receiver = matches!(
                    expr.kind,
                    ExprKind::Call {
                        target: CallTarget::Project {
                            kind: CallableKind::ObjectMethod | CallableKind::InstanceMethod,
                            ..
                        },
                        ..
                    }
                ) && receiver
                    .as_deref()
                    .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
                self.project(expr.id, *function, arguments, same_receiver, state, word)
            }
            ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
            } => {
                self.project(expr.id, *function, arguments, false, state, word);
                None
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::BigInt(representation)),
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                let mut values = arguments.iter().map(|argument| self.expr(argument, state));
                let input = values.next().flatten();
                for _ in values {}
                input.and_then(|r| {
                    r.cast(match representation {
                        BigIntRepresentation::NativeInt32 => IntegerKind::Int32,
                        _ => IntegerKind::BigInt,
                    })
                })
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::BigIntAsUdonInt),
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                let mut values = arguments.iter().map(|argument| self.expr(argument, state));
                let input = values.next().flatten();
                for _ in values {}
                // The assertion keeps the value, and the emitter admits it only inside Int32.
                input.and_then(|r| r.cast(IntegerKind::Int32))
            }
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::UdonConvert(
                        UdonConverter::ToUdonInt | UdonConverter::TruncToUdonInt,
                    )),
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                let mut values = arguments.iter().map(|argument| self.expr(argument, state));
                let input = values.next().flatten();
                for _ in values {}
                Some(
                    input
                        .and_then(|r| r.cast(IntegerKind::Int32))
                        .unwrap_or(Range {
                            kind: IntegerKind::Int32,
                            min: i64::from(i32::MIN),
                            max: i64::from(i32::MAX),
                        }),
                )
            }
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::Math(
                        intrinsic @ (MathIntrinsic::Abs
                        | MathIntrinsic::Floor
                        | MathIntrinsic::Ceil
                        | MathIntrinsic::Trunc
                        | MathIntrinsic::Round),
                    )),
                arguments,
                ..
            } if arguments.len() == 1 => self.math_call_range(*intrinsic, &arguments[0], state),
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::Math(
                        extremum @ (MathIntrinsic::Max | MathIntrinsic::Min),
                    )),
                arguments,
                ..
            } if arguments.len() == 2 => {
                let first = self.expr(&arguments[0], state);
                let second = self.expr(&arguments[1], state);
                let (first, second) = (first?, second?);
                let (first, second) = if first.kind == second.kind {
                    (first, second)
                } else {
                    (
                        first.cast(IntegerKind::Number)?,
                        second.cast(IntegerKind::Number)?,
                    )
                };
                // Every range denotes finite integers, so there is no `NaN` to propagate.
                let (min, max) = if *extremum == MathIntrinsic::Max {
                    (first.min.max(second.min), first.max.max(second.max))
                } else {
                    (first.min.min(second.min), first.max.min(second.max))
                };
                Range::new(i128::from(min), i128::from(max))
                    .and_then(|range| range.cast(first.kind))
            }
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::Convert(ConvertCall {
                        input: ScalarKind::UdonByte,
                        output: ScalarKind::UdonInt,
                    })),
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                for argument in arguments {
                    self.expr(argument, state);
                }
                Some(Range {
                    kind: IntegerKind::Int32,
                    min: 0,
                    max: 255,
                })
            }
            // An array's length is a nonnegative Int32.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::SystemByteArray(ByteArrayCall::Length)),
                receiver,
                arguments,
            } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                for argument in arguments {
                    self.expr(argument, state);
                }
                Some(Range {
                    kind: IntegerKind::Int32,
                    min: 0,
                    max: i64::from(i32::MAX),
                })
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Number),
                arguments,
                ..
            } if arguments.len() == 1 => self.number_call_range(&arguments[0], state),
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::StringSearch(
                        StringSearch::CharCodeAt | StringSearch::CharAt,
                    )),
                receiver: Some(text),
                arguments,
            } if arguments.len() == 1 => {
                self.text_position_room(text, &arguments[0], state);
                None
            }
            // The clock is a DateTime, whose tick count spans years 1 through 9999.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::DateNow),
                ..
            } => Range::new(-62_135_596_800_000, 253_402_300_799_999),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayIndexOf | HostCall::ArrayLastIndexOf),
                ..
            } => {
                self.children_range(expr, state);
                Some(whole_numbers::found_index())
            }
            _ => self.children_range(expr, state),
        }
    }
    /// A method that reads a text at a position, `charCodeAt` or `charAt`: a text is indexed like
    /// an array, so the access records the same room. Why no range for the unit `charCodeAt`
    /// answers: the emitter keeps its check for some proven positions, and a range would tell
    /// consumers that such a read is never `NaN`.
    fn text_position_room(&mut self, text: &Expr, position: &Expr, state: &mut State) {
        self.expr(text, state);
        self.expr(position, state);
        // Why: the call reads the text it had before the position ran, so a position that can
        // assign it must not be proven against the length the text has afterwards.
        if !may_assign_texts(position) {
            let _ = self.record_room(text, position, state);
        }
    }
    /// The range of a field read, part of [`Self::expr_with_bits`].
    fn field_range(
        &mut self,
        expr: &Expr,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        match &expr.kind {
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                let value = self.field_value(
                    FieldTarget::Object {
                        shape: *shape,
                        field: *field,
                    },
                    receiver.as_deref(),
                    state,
                );
                if let Some(range) = value.filter(|r| r.kind == IntegerKind::Number)
                    && let Some(pieces) = self.observed.pieces((*shape, *field))
                {
                    *word = bits::from_pieces(range, pieces);
                }
                if let Some(key) = field_values::key(
                    FieldTarget::Object {
                        shape: *shape,
                        field: *field,
                    },
                    receiver.as_deref(),
                ) {
                    *word = word.meet(state.fields().bits(&key));
                }
                value
            }
            ExprKind::Get {
                target: FieldTarget::Behavior(id),
                ..
            } if self.initial_fields.contains_key(id) => self.initial_fields.get(id).copied(),
            ExprKind::Get {
                target: FieldTarget::StringLength,
                receiver: Some(receiver),
            } => {
                self.expr(receiver, state);
                // A target-native String's UTF-16 length is a nonnegative Int32. A V8
                // allocation limit does not constrain a native producer or unchecked concat.
                Some(Range {
                    kind: IntegerKind::Number,
                    min: 0,
                    max: i64::from(i32::MAX),
                })
            }
            ExprKind::Get {
                receiver: Some(receiver),
                ..
            } if native_collection_count_read(expr) => {
                self.expr(receiver, state);
                Some(native_collection_count_range())
            }
            ExprKind::Get {
                target: FieldTarget::MapSize(kind),
                receiver: Some(receiver),
            } => {
                self.expr(receiver, state);
                // Map.size widens the backing dictionary's nonnegative Int32
                // count to a Number. This bounds the current read, not a later one.
                Some(self.carriers.collections.size(receiver, *kind, state))
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } => self.array_length_range(expr, receiver, state),
            _ => self.children_range(expr, state),
        }
    }
    /// Walks the operands of an expression that has no range of its own, part of
    /// [`Self::expr_with_bits`].
    fn children_range(&mut self, expr: &Expr, state: &mut State) -> Option<Range> {
        if let ExprKind::Array { items, .. } = &expr.kind {
            for item in items {
                match item {
                    ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                        self.expr(value, state);
                    }
                    ArrayItem::Guarded {
                        test, when, value, ..
                    } => {
                        let (yes, no) = self.condition(test, state.clone());
                        let (mut run, skip) = if *when { (yes, no) } else { (no, yes) };
                        self.expr(value, &mut run);
                        *state = join(run, &skip);
                    }
                }
            }
        } else {
            struct Children<'a, 'b> {
                walk: &'a mut Walk<'b>,
                state: &'a mut State,
            }
            impl Visit for Children<'_, '_> {
                fn expr(&mut self, expr: &Expr) {
                    self.walk.expr(expr, self.state);
                }
            }
            visit::walk_expr(&mut Children { walk: self, state }, expr);
        }
        let proved =
            if let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &expr.kind {
                let _ = self.record_room(array, index, state);
                let inside = self.element_inside(array, index);
                self.analysis
                    .read_present
                    .record(expr.id, inside.then_some(0));
                let element = self.element_range(array, index, state);
                // Why only a range already proved present: the narrowing is a range of an
                // element that exists, and a read past the end is `undefined`.
                element
            } else {
                None
            };
        self.record_set(expr, state);
        self.record_view(expr, state);
        self.record_clamps(expr, state);
        self.record_removal(expr, state);
        proved
    }
    /// The field a plain or compound assignment has just written holds what the assignment
    /// evaluated to, on this path. Why only an assignment: the value of `f--` is the old one.
    /// Why only one value: a range that moves with the stored expression (`f = f + 1`, a call
    /// summary that returns it) keeps growing across the rounds of the call fixpoint, and the
    /// walk that states it does not widen.
    fn remember_stored_field(
        &self,
        expr: &Expr,
        value: Option<Range>,
        word: bits::Bits,
        state: &mut State,
    ) {
        let ExprKind::Assign {
            target:
                Place::Field {
                    target: target @ FieldTarget::Object { shape, field },
                    receiver,
                },
            value: rhs,
            ..
        } = &expr.kind
        else {
            return;
        };
        if !state.live {
            return;
        }
        // Inside a constructor the object is still being initialized, so only a store into
        // `this` of one exact Number is kept, and no invariant is consulted.
        if !self.ready_object_reads
            && !receiver
                .as_deref()
                .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
        {
            return;
        }
        let Some(key) = field_values::key(*target, receiver.as_deref()) else {
            return;
        };
        // A receiver is evaluated before its RHS. A rebind or a write through
        // an alias in the RHS can change a path, but not the identity of this.
        if receiver
            .as_deref()
            .is_some_and(|r| !matches!(r.kind, ExprKind::This))
            && !crate::effects::reads_only(rhs)
        {
            return;
        }
        let exact = value.filter(|range| range.min == range.max);
        // An exact store is a fact of this path whether or not an invariant of the field is
        // known yet; where one is, the value takes its kind.
        // Why the invariant is not asked for while constructing: the walk would depend on it.
        let base = self
            .ready_object_reads
            .then(|| self.observed.field(&(*shape, *field)))
            .flatten();
        if let Some(stored) = match base {
            Some(base) => exact.and_then(|range| range.cast(base.kind)),
            None => exact.filter(|range| range.kind == IntegerKind::Number),
        } {
            state.fields_mut().insert(key.clone(), stored);
        }
        // Word facts have finite height independently of the raw Number range.
        // They can describe a field even while the interval candidate is unknown.
        if self.carriers.number_payloads.contains(&expr.id) {
            state.fields_mut().set_bits(&key, word);
        }
    }
    fn number_call_range(&mut self, argument: &Expr, state: &mut State) -> Option<Range> {
        let input = self.expr(argument, state);
        if native_collection_count_read(argument) {
            Some(native_collection_count_range())
        } else {
            input.and_then(|r| r.cast(IntegerKind::Number)).or_else(|| {
                self.carriers
                    .plain_int32(argument, self.ready_object_reads)
                    .then_some(Range {
                        kind: IntegerKind::Number,
                        min: i64::from(i32::MIN),
                        max: i64::from(i32::MAX),
                    })
                    .or_else(|| self.int32_sum_range(argument))
            })
        }
    }
    /// The sum or difference of two plain Int32 values, widened to Number. The exact result lies
    /// within twice the Int32 magnitude (the difference of the two extremes is 2^32 - 1), and an Int32 result that wraps lies within Int32, so the
    /// wider interval holds under either carrier.
    fn int32_sum_range(&self, argument: &Expr) -> Option<Range> {
        let ExprKind::Binary {
            operator: BinaryOperator::Addition | BinaryOperator::Subtraction,
            left,
            right,
        } = &argument.kind
        else {
            return None;
        };
        [left, right]
            .iter()
            .all(|operand| self.carriers.plain_int32(operand, self.ready_object_reads))
            .then_some(Range {
                kind: IntegerKind::Number,
                min: 2 * i64::from(i32::MIN),
                max: -2 * i64::from(i32::MIN),
            })
    }
    fn array_length_range(
        &mut self,
        expr: &Expr,
        receiver: &Expr,
        state: &mut State,
    ) -> Option<Range> {
        self.expr(receiver, state);
        let exact = if let ExprKind::Local(id) | ExprKind::Module(id) = receiver.kind {
            self.observed.array_length(id)
        } else {
            None
        };
        let field = self
            .ready_object_reads
            .then(|| self.observed.array_field_length(receiver))
            .flatten();
        let minimum = exact
            .or_else(|| field.map(|bounds| bounds.0))
            .or_else(|| self.extents.minimum(receiver.id, |_| 0))
            .unwrap_or(0);
        let capped = match receiver.kind {
            ExprKind::Local(id) => self.array_cap(&id),
            _ => None,
        };
        let maximum = exact
            .or_else(|| field.map(|bounds| bounds.1))
            .or(capped)
            .unwrap_or(lengths::LONGEST_ARRAY);
        Some(lengths::read(
            expr,
            Range {
                kind: IntegerKind::Number,
                min: i64::from(minimum),
                max: i64::from(maximum),
            },
            state,
        ))
    }
    fn record_range(&mut self, expr: &Expr, value: Option<Range>, state: &State) {
        if state.live {
            let old = self.analysis.ranges.get(&expr.id).copied();
            let known = self
                .bounds_of(expr, value, state)
                .map(intervals::Value::Whole)
                .or_else(|| self.last_ordered.map(intervals::Value::Ordered))
                .filter(|_| !self.analysis.unknown.contains(&expr.id));
            if let Some(value) = known {
                if let Some(old) = old {
                    if let Some(value) = old.join(value) {
                        self.analysis.ranges.insert(expr.id, value);
                    } else {
                        self.analysis.ranges.remove(&expr.id);
                        self.analysis.unknown.insert(expr.id, ());
                    }
                } else {
                    self.analysis.ranges.insert(expr.id, value);
                }
            } else {
                self.analysis.ranges.remove(&expr.id);
                self.analysis.unknown.insert(expr.id, ());
            }
            self.record_parameter_form(expr);
        }
    }
    /// What is known of the value `expr` gives, where `range` is its interval: a read of a local
    /// or a field also has what the state knows of that place with an end open.
    fn bounds_of(&self, expr: &Expr, range: Option<Range>, state: &State) -> Option<Bounds> {
        let held = match &expr.kind {
            ExprKind::Local(id) => state.values().value(id),
            ExprKind::Get {
                target, receiver, ..
            } => field_values::key(*target, receiver.as_deref())
                .and_then(|key| state.fields().value(&key)),
            // Bitwise OR of two BigInts can be zero only if both operands are zero.
            // A literal's proof survives evaluation of the other operand and needs
            // no finite range for either operand or for the result.
            ExprKind::Binary {
                operator: BinaryOperator::BitwiseOR,
                left,
                right,
            } if self.carriers.bigint_payloads.contains(&left.id)
                && self.carriers.bigint_payloads.contains(&right.id)
                && [left.as_ref(), right.as_ref()].iter().any(|operand| {
                    typeudon_hir::literals::bigint_literal_sign(operand)
                        .is_some_and(|sign| sign != std::cmp::Ordering::Equal)
                }) =>
            {
                Bounds::open(IntegerKind::BigInt).without_zero()
            }
            _ => None,
        };
        match range {
            Some(range) => Bounds::from(range).and_nonzero(held),
            None => held,
        }
    }
    /// The kind a comparison with zero has for the place `expr` reads, where the state can hold
    /// what it says.
    fn place_kind(&self, expr: &Expr, state: &State) -> Option<IntegerKind> {
        let (held, bigint) = match &expr.kind {
            ExprKind::Local(id) => (state.values().value(id), self.carriers.bigints.contains(id)),
            ExprKind::Get {
                target, receiver, ..
            } => {
                let key = field_values::key(*target, receiver.as_deref())?;
                let bigint = field_values::declares_bigint(&key, &self.carriers.bigint_fields);
                (state.fields().value(&key), bigint)
            }
            _ => return None,
        };
        held.map(Bounds::kind)
            .or_else(|| bigint.then_some(IntegerKind::BigInt))
    }
    fn truncated_quotient(&self, expression: &Expr) -> Option<Range> {
        let range = self.rounded_quotient(expression, f64::trunc)?;
        // ToInt32 wraps outside Int32, and the monotone interval does not describe the wrap.
        range.fits_int32().then_some(range)
    }
    /// The integers `round` yields for `dividend / divisor` when the divisor is one known
    /// nonzero integer. Both operands are integers of at most 2^53 in magnitude, so the correctly
    /// rounded IEEE quotient is never closer to an integer than the exact one is (the exact one
    /// is a multiple of 1/divisor away from every integer it is not), and flooring, ceiling or
    /// truncating the double is flooring, ceiling or truncating the exact quotient. Rounding to
    /// nearest has no such margin at the largest magnitudes and is not given here.
    fn rounded_quotient(&self, expression: &Expr, round: fn(f64) -> f64) -> Option<Range> {
        let expression = self.computed_number(expression);
        let ExprKind::Binary {
            operator: BinaryOperator::Division,
            left,
            right,
        } = &expression.kind
        else {
            return None;
        };
        let dividend = self.analysis.get(left.id)?;
        let divisor = self.analysis.get(right.id)?;
        if divisor.min != divisor.max || divisor.min == 0 {
            return None;
        }
        // Division is rounded IEEE Number arithmetic before the rounding function applies.
        // Do not publish an integer fact for the fractional intermediate.
        let a = round(dividend.min as f64 / divisor.min as f64);
        let b = round(dividend.max as f64 / divisor.min as f64);
        Range::new(a.min(b) as i128, a.max(b) as i128)
    }
    /// The integers `round` yields for an argument that may be fractional, from its real bounds.
    /// Why only values from zero and within 32 bits: a negative one may round to negative zero,
    /// and a wider range makes an integer remainder of the result convert through `Int32`, which
    /// costs more than it saves.
    fn rounded_bounds(&self, argument: &Expr, round: fn(f64) -> f64) -> Option<Range> {
        let bounds = self
            .real_bounds(argument)
            .filter(|bounds| bounds.min >= 0.0 && bounds.max <= f64::from(i32::MAX))?;
        Range::new(round(bounds.min) as i128, round(bounds.max) as i128)
    }
    /// `Math.abs`, `Math.floor`, `Math.ceil`, `Math.trunc` and `Math.round` of an argument whose
    /// range is known. A range holds integers, which these rounding functions leave alone; the
    /// floor, ceiling and truncation of a quotient by a known integer are exact as well.
    fn math_call_range(
        &mut self,
        intrinsic: MathIntrinsic,
        argument: &Expr,
        state: &mut State,
    ) -> Option<Range> {
        let input = self
            .expr(argument, state)
            .and_then(|range| range.cast(IntegerKind::Number));
        match intrinsic {
            MathIntrinsic::Abs => input.and_then(|range| {
                let (low, high) = (i128::from(range.min), i128::from(range.max));
                let nearest = if low <= 0 && high >= 0 {
                    0
                } else {
                    low.abs().min(high.abs())
                };
                Range::new(nearest, low.abs().max(high.abs()))
            }),
            MathIntrinsic::Floor => input
                .or_else(|| self.rounded_quotient(argument, f64::floor))
                .or_else(|| self.rounded_bounds(argument, f64::floor)),
            MathIntrinsic::Ceil => input
                .or_else(|| self.rounded_quotient(argument, f64::ceil))
                .or_else(|| self.rounded_bounds(argument, f64::ceil)),
            MathIntrinsic::Trunc => input
                .or_else(|| self.rounded_quotient(argument, f64::trunc))
                .or_else(|| self.rounded_bounds(argument, f64::trunc)),
            MathIntrinsic::Round => input,
            _ => None,
        }
    }
    /// The values the project function `function` returns, where they are few and not a range.
    fn piece_results(&self) -> PieceOracle<'_, '_> {
        PieceOracle(self)
    }
    /// The pieces a store of `value` leaves in the field, when they have a gap. Why they may lie
    /// inside a narrower hull than `result`: they are a superset of what the store writes, and a
    /// reader cuts them to the range it has.
    fn shape_of_store(
        &self,
        value: &Expr,
        result: Option<Range>,
        state: &State,
    ) -> Option<points::Shape> {
        let result = result.filter(|range| range.kind == IntegerKind::Number)?;
        let pieces = match &value.kind {
            ExprKind::Local(local) => state.pieces_of(*local)?,
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } => points::clip(self.observed.pieces((*shape, *field)), result),
            _ => points::pieces_of_values(&points::of(value, state, &self.piece_results())?),
        };
        (pieces.len() > 1).then(|| pieces.into())
    }
    fn is_async(&self, function: FunctionId) -> bool {
        self.program
            .is_some_and(|program| program.functions.get(&function).is_some_and(|f| f.is_async))
    }
    /// Whether `expr` is a direct call of an async function whose every path throws.
    fn awaits_a_throwing_async_call(&self, expr: &Expr) -> bool {
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } = &expr.kind
        else {
            return false;
        };
        self.is_async(*function)
            && self.observed.summary(function).is_some_and(|summary| {
                summary.result == calls::ResultRange::Bottom && !summary.unanalysed_void()
            })
    }
    /// The most elements the array held by `id` has: the smaller of what is known of the local
    /// and of what every call passes the parameter.
    fn array_cap(&self, id: &BindingId) -> Option<u32> {
        let known = self.observed.cap(id);
        let passed = self.parameter_caps.get(id).copied();
        known
            .zip(passed)
            .map(|(a, b)| a.min(b))
            .or(known)
            .or(passed)
    }
    /// The most elements an argument holds: the count of an expression that makes a new array of
    /// a size the source states, or of an array some bound names (a local, a parameter whose
    /// callers all pass a bounded array, or a `slice` of either, which never has more elements
    /// than its receiver).
    fn argument_length(&self, argument: &Expr) -> Option<u32> {
        match &argument.kind {
            ExprKind::Local(id) => self.array_cap(id),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArraySlice | HostCall::TypedArraySubarray),
                receiver: Some(receiver),
                ..
            } => self.argument_length(receiver),
            _ => crate::array_arguments::fresh_length(argument),
        }
    }
    /// The operand of a Number-to-text conversion reaches the printer's parameter as it would
    /// through a call of the printer; the text has no integer range.
    fn number_text_range(
        &mut self,
        site: ExprId,
        value: &Expr,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        match self.program.and_then(|program| program.number_text) {
            Some(printer) => {
                self.project(
                    site,
                    printer,
                    std::slice::from_ref(value),
                    false,
                    state,
                    word,
                );
            }
            None => {
                self.expr(value, state);
            }
        }
        None
    }
    fn project(
        &mut self,
        site: ExprId,
        function: FunctionId,
        arguments: &[Expr],
        same_receiver: bool,
        state: &mut State,
        word: &mut bits::Bits,
    ) -> Option<Range> {
        let mut values = Vec::new();
        let mut pieces = Vec::new();
        // Only a callee whose shared shape consumes an exact array receipt asks
        // for it. Later arguments may mutate the already captured receiver value.
        let coverage_parameters = self
            .carriers
            .shapes
            .get(&function)
            .map_or(&[][..], |shape| shape.coverage_parameters.as_slice());
        let presence_index = coverage_parameters.first().map(|(index, _)| *index);
        let last_effect = presence_index.and_then(|_| {
            arguments
                .iter()
                .rposition(|arg| !crate::effects::reads_only(arg))
        });
        for (index, argument) in arguments.iter().enumerate() {
            let value = self.expr(argument, state);
            let argument_bits = self.last_bits;
            let same_group = coverage_parameters.len() > 1
                && presence_index == Some(index)
                && last_effect.is_none_or(|last| index > last)
                && self.same_array_arguments(arguments, coverage_parameters, state);
            let presence = if presence_index == Some(index)
                && last_effect.is_none_or(|last| index >= last)
                && (coverage_parameters.len() == 1 || same_group)
            {
                self.array_presence_at(argument, state)
            } else {
                coverage::Presence::Unknown
            };
            pieces.push(points::argument_pieces(
                argument,
                value,
                state,
                &self.piece_results(),
            ));
            values.push(
                if matches!(argument.kind, ExprKind::Literal(Literal::Undefined)) {
                    calls::Argument::UNDEFINED
                } else if value.is_none()
                    && let ExprKind::Local(id) = argument.kind
                    && let Some(&defined) = state.defined.get(&id)
                    && defined != calls::ResultRange::Top
                {
                    calls::Argument::maybe_undefined(defined)
                } else {
                    calls::Argument::conditional(value, self.defined_expression(argument))
                        .with_length(self.argument_length(argument))
                        .with_bits(argument_bits)
                }
                .with_presence(presence, same_group),
            );
        }
        if !state.live {
            self.dead_calls.insert(site);
            return None;
        }
        let provisional_arguments = values.clone();
        let incoming = calls::Site {
            function,
            arguments: values,
            pieces,
            relations: self.call_relations(function, arguments, same_receiver, state),
            fields: if !same_receiver {
                Some(Vec::new())
            } else if self.provisional_fields {
                None
            } else {
                Some(statements::this_fields(state))
            },
        };
        // Why the calls after this one state nothing yet: a callee that nobody has walked has no
        // fields to give back, and the fields the caller knew before it may be gone.
        if same_receiver
            && self
                .observed
                .summary(&function)
                .is_none_or(|summary| !summary.seeded())
        {
            self.provisional_fields = true;
        }
        if self.calls.contains(&site) {
            self.calls.update(&site, |old| old.merge(&incoming));
        } else {
            self.calls.insert(site, incoming);
        }
        let summary = self.observed.summary(&function);
        // A call of an async function returns a promise at once: the callee's completion, whether
        // it returns, throws or never ends, is not the caller's, and the value of the call is the
        // promise, not what the callee resolves to. Only an `await` of the call waits for it.
        if self.is_async(function) {
            return None;
        }
        let mut result = summary.map(|summary| summary.result).unwrap_or_default();
        *word = summary.map_or_else(bits::Bits::default, calls::Summary::result_bits);
        if let Some(program) = self.program {
            if result == calls::ResultRange::Bottom
                && summary.is_some_and(|summary| !summary.seeded())
            {
                let (provisional, provisional_bits, _) = calls::provisional_result(
                    self,
                    &program.functions[&function],
                    &provisional_arguments,
                );
                result = provisional;
                *word = provisional_bits;
            } else if let calls::ResultRange::Known(joined) = result
                && summary.is_some_and(|summary| {
                    summary.narrows(
                        &provisional_arguments,
                        arguments
                            .iter()
                            .all(|argument| matches!(argument.kind, ExprKind::Literal(_))),
                    )
                })
            {
                // Why the callee is walked again for this call: its summary joins the arguments
                // of every call, and a result that depends on an argument (`readBits(3)` against
                // `readBits(13)`) is no narrower than the widest of them without it. The walk is
                // as sound as the summary's own, and monotone in the arguments, so the fixed point
                // stays the least one. Why the callees of that walk are read: this walk is
                // scheduled again when their results change, as for a call of its own.
                let (specialised, specialised_bits, callees) = calls::provisional_result(
                    self,
                    &program.functions[&function],
                    &provisional_arguments,
                );
                if let calls::ResultRange::Known(narrow) = specialised
                    && narrow.kind == joined.kind
                    && narrow.min >= joined.min
                    && narrow.max <= joined.max
                {
                    result = specialised;
                    *word = word.meet(specialised_bits);
                }
                self.reads.extend(callees);
            }
        }
        match result {
            calls::ResultRange::Known(value) => {
                Some(self.bounded_by_arguments(function, arguments, value, state))
            }
            calls::ResultRange::Top => None,
            // Nothing is computed from a void callee's result, so the rest of the caller stays
            // reachable and every later call site is found in this walk rather than one per round.
            calls::ResultRange::Bottom if summary.is_some_and(calls::Summary::unanalysed_void) => {
                None
            }
            // The text of a Number always completes. Why the printer's summary cannot say so: it
            // writes integers with text nodes of its own, which the backend emits as host calls
            // and this walk reads as calls of the printer, so a solve that decides every other
            // return dead takes the printer for one that only calls itself.
            calls::ResultRange::Bottom
                if self.program.and_then(|program| program.number_text) == Some(function) =>
            {
                None
            }
            calls::ResultRange::Bottom => {
                state.live = false;
                None
            }
        }
    }
    /// `result` cut at the length of each array argument that the callee's result never exceeds.
    /// The callee does not resize arrays, and the argument is a local that no argument writes, so
    /// its length at the call is the one the callee saw.
    fn bounded_by_arguments(
        &self,
        function: FunctionId,
        arguments: &[Expr],
        mut result: Range,
        state: &State,
    ) -> Range {
        let Some(summary) = self.observed.summary(&function) else {
            return result;
        };
        let mut writes = Writes::default();
        arguments.iter().for_each(|argument| writes.expr(argument));
        let steady = self
            .carriers
            .write_effects
            .get(function)
            .is_some_and(|effects| !effects.resizes.any() && !effects.unknown);
        if !steady || !writes.0.is_empty() {
            return result;
        }
        for (index, bound) in summary.bounds() {
            let Some(ExprKind::Local(array)) = arguments.get(*index).map(|argument| &argument.kind)
            else {
                continue;
            };
            let Some(length) = self.term_range(
                &relations::Term::Length(lengths::Reference::Local(*array)),
                state,
            ) else {
                continue;
            };
            let limit = i128::from(length.max) + i128::from(*bound);
            if let Ok(limit) = i64::try_from(limit)
                && limit >= result.min
            {
                result.max = result.max.min(limit);
            }
        }
        result
    }
    /// The caller's relations in the callee's terms. An argument that some argument writes is not
    /// the value its local holds at the call, so such a call exports nothing.
    fn call_relations(
        &self,
        function: FunctionId,
        arguments: &[Expr],
        same_receiver: bool,
        state: &State,
    ) -> relations::Facts {
        let Some(callee) = self
            .program
            .and_then(|program| program.functions.get(&function))
        else {
            return relations::Facts::default();
        };
        let mut writes = Writes::default();
        for argument in arguments {
            writes.expr(argument);
        }
        let masked = arguments.iter().any(|argument| {
            matches!(
                argument.kind,
                ExprKind::Binary {
                    operator: BinaryOperator::BitwiseAnd,
                    ..
                }
            )
        });
        if (state.relations.is_empty() && !masked) || !writes.0.is_empty() {
            return relations::Facts::default();
        }
        let mut parameters = HashMap::default();
        for (argument, parameter) in arguments.iter().zip(&callee.parameters) {
            if let ExprKind::Local(id) = argument.kind {
                parameters.entry(id).or_insert(parameter.binding);
            }
        }
        let mut exported = self.exported(&parameters, same_receiver, state);
        let bindings: Vec<_> = callee
            .parameters
            .iter()
            .map(|parameter| parameter.binding)
            .collect();
        exported.merge(&self.exported_arguments(arguments, &bindings, same_receiver, state));
        exported
    }
    /// Records the project calls of a subtree the walk does not visit because its state is dead.
    fn skip_dead(&mut self, expr: &Expr) {
        struct Sites<'a>(&'a mut HashSet<ExprId>);
        impl Visit for Sites<'_> {
            fn expr(&mut self, expr: &Expr) {
                if let ExprKind::Call {
                    target: CallTarget::Project { .. },
                    ..
                }
                | ExprKind::New {
                    target: NewTarget::Constructor { .. },
                    ..
                } = &expr.kind
                {
                    self.0.insert(expr.id);
                }
                visit::walk_expr(self, expr);
            }
        }
        Sites(&mut self.dead_calls).expr(expr);
    }
    /// The states where `left operator right` holds and where it does not.
    fn comparison(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        mut state: State,
        known_left: Option<Option<Range>>,
    ) -> (State, State) {
        // Why the type stands in for a missing range: an operand that is a plain Int32 lies
        // inside Int32 whatever the walk knows of it, which is what a limit without a
        // literal gives a counter of the same kind.
        let whole = |walk: &Self, operand: &Expr, range: Option<Range>| {
            range.or_else(|| {
                walk.carriers
                    .plain_int32(operand, walk.ready_object_reads)
                    .then(|| Range {
                        min: i64::from(i32::MIN),
                        max: i64::from(i32::MAX),
                        kind: IntegerKind::Int32,
                    })
            })
        };
        let a = match known_left {
            Some(range) => range,
            None => self.expr(left, &mut state),
        };
        let a = whole(self, left, a);
        let a_ordered = a
            .and_then(real_bounds::Ordered::from_range)
            .or(self.last_ordered);
        let b = self.expr(right, &mut state);
        let b = whole(self, right, b);
        let b_ordered = b
            .and_then(real_bounds::Ordered::from_range)
            .or(self.last_ordered);
        let truth = a.zip(b).and_then(|(a, b)| a.compare(operator, b));
        let mut yes = state.clone();
        let mut no = state;
        if truth == Some(true) {
            no.live = false;
        }
        if truth == Some(false) {
            yes.live = false;
        }
        // A captured old operand must never constrain its post-write binding. Why the right
        // operand's calls too: they run after the left one was read, and may write its field.
        let mut writes = Writes::default();
        writes.expr(left);
        writes.expr(right);
        if writes.0.is_empty() && !self.writes_shared_state(right) {
            defined_values::promote(left, operator, right, &mut yes, &mut no);
            relations::resolve_outcome(left, operator, right, &mut yes, &mut no);
            self.narrow_read(left, operator, right, &mut yes, &mut no);
            self.narrow_compared_read(left, operator, b, &mut yes, &mut no);
            if let Some(reversed) = operator.mirrored() {
                self.narrow_compared_read(right, reversed, a, &mut yes, &mut no);
            }
            if crate::effects::reads_only(left) && crate::effects::reads_only(right) {
                self.relate_comparison(left, operator, right, &mut yes, &mut no);
            }
            let length_guard =
                crate::effects::reads_only(left) && crate::effects::reads_only(right);
            if length_guard {
                self.narrow_difference(left, operator, a, b, &mut yes, &mut no);
                if let Some(reversed) = operator.mirrored() {
                    self.narrow_difference(right, reversed, b, a, &mut yes, &mut no);
                }
                self.narrow_sum(left, operator, b, &mut yes, &mut no);
                if let Some(reversed) = operator.mirrored() {
                    self.narrow_sum(right, reversed, a, &mut yes, &mut no);
                }
            }
            // Where the two sides are equal, a field that skips an interval gives each side
            // only the values of the other that it can take.
            let (a_equal, b_equal) = if length_guard {
                (
                    self.without_gap(left, a, b).flatten().or(a),
                    self.without_gap(right, b, a).flatten().or(b),
                )
            } else {
                (a, b)
            };
            let equal_yes = matches!(
                operator,
                BinaryOperator::Equality | BinaryOperator::StrictEquality
            );
            let equal_no = matches!(
                operator,
                BinaryOperator::Inequality | BinaryOperator::StrictInequality
            );
            if length_guard && known_left.is_none() && (equal_yes || equal_no) {
                let branch = if equal_yes { &mut yes } else { &mut no };
                for (operand, own, other) in [(left, a, b), (right, b, a)] {
                    if own.is_some_and(|r| r.kind == IntegerKind::Number)
                        && let Some(expected) =
                            other.filter(|r| r.kind == IntegerKind::Number && r.min == r.max)
                    {
                        bitwise::narrow_word(operand, expected.min, branch);
                    }
                }
            }
            Self::narrow(
                left,
                operator,
                if equal_yes { b_equal } else { b },
                true,
                length_guard,
                self.carriers,
                &mut yes,
            );
            Self::narrow(
                left,
                operator,
                if equal_no { b_equal } else { b },
                false,
                length_guard,
                self.carriers,
                &mut no,
            );
            self.narrow_or_operands(left, operator, b, true, &mut yes);
            if length_guard {
                self.narrow_clear_form(left, operator, b, &mut yes);
            }
            self.narrow_or_operands(left, operator, b, false, &mut no);
            if let Some(reversed) = operator.mirrored() {
                self.narrow_or_operands(right, reversed, a, true, &mut yes);
                self.narrow_or_operands(right, reversed, a, false, &mut no);
                Self::narrow(
                    right,
                    reversed,
                    if equal_yes { a_equal } else { a },
                    true,
                    length_guard,
                    self.carriers,
                    &mut yes,
                );
                Self::narrow(
                    right,
                    reversed,
                    if equal_no { a_equal } else { a },
                    false,
                    length_guard,
                    self.carriers,
                    &mut no,
                );
            }
            // A strict comparison can prove a fact about the uncoerced Number; the
            // arithmetic transfer alone proves facts only about the bitwise result.
            if known_left.is_none()
                && self.carriers.number_payloads.contains(&left.id)
                && self.carriers.number_payloads.contains(&right.id)
            {
                let equal = match operator {
                    BinaryOperator::StrictEquality => Some(&mut yes),
                    BinaryOperator::StrictInequality => Some(&mut no),
                    _ => None,
                };
                if let Some(equal) = equal {
                    bitwise::assume_int32_equal(left, self.extents.value_present(right), b, equal);
                    bitwise::assume_int32_equal(right, self.extents.value_present(left), a, equal);
                }
            }
            // Preserve the relation that a half-open whole operand contributes
            // before the new endpoint can close it. Only a genuinely real
            // opposite endpoint needs additional whole-value narrowing.
            if known_left.is_none() && (a.is_none() || b.is_none()) {
                self.narrow_ordered(
                    left,
                    operator,
                    real_bounds::ComparisonBound::of(right, b, b_ordered),
                    &mut yes,
                    &mut no,
                );
                if let Some(reversed) = operator.mirrored() {
                    self.narrow_ordered(
                        right,
                        reversed,
                        real_bounds::ComparisonBound::of(left, a, a_ordered),
                        &mut yes,
                        &mut no,
                    );
                }
            }
        }
        (yes, no)
    }
    fn condition(&mut self, test: &Expr, mut state: State) -> (State, State) {
        if !state.live {
            self.skip_dead(test);
            return (state.clone(), state);
        }
        if let ExprKind::Local(flag) = &test.kind
            && !self.flags.contains_key(flag)
            && let Some(replay) = self.predicate_test(*flag, &state)
        {
            self.expr(test, &mut state);
            return self.condition(&replay, state);
        }
        match &test.kind {
            ExprKind::Logical {
                operator: LogicalOperator::And,
                left,
                right,
            } => {
                let (yes, no) = self.condition(left, state);
                let (yes, other_no) = self.condition(right, yes);
                (yes, join(no, &other_no))
            }
            ExprKind::Logical {
                operator: LogicalOperator::Or,
                left,
                right,
            } => {
                let (yes, no) = self.condition(left, state);
                let (other_yes, no) = self.condition(right, no);
                (join(yes, &other_yes), no)
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => {
                let (yes, no) = self.condition(argument, state);
                (no, yes)
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if operator.mirrored().is_some() => {
                self.comparison(*operator, left, right, state, None)
            }
            ExprKind::Local(flag) if self.flags.contains_key(flag) => {
                self.expr(test, &mut state);
                let comparison = self.flags[flag].clone();
                self.condition(&comparison, state)
            }
            ExprKind::Binary {
                operator:
                    BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOR
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight
                    | BinaryOperator::ShiftRightZeroFill,
                ..
            } => self.word_test(test, state),
            _ => {
                self.expr(test, &mut state);
                let mut no = state.clone();
                // A read that is truthy is not zero, and one that is falsy and whole is zero.
                if let Some(kind) = self.place_kind(test, &state) {
                    let zero = Range {
                        min: 0,
                        max: 0,
                        kind,
                    };
                    for (operator, branch) in [
                        (BinaryOperator::StrictInequality, &mut state),
                        (BinaryOperator::StrictEquality, &mut no),
                    ] {
                        Self::narrow(
                            test,
                            operator,
                            Some(zero),
                            true,
                            true,
                            self.carriers,
                            branch,
                        );
                    }
                }
                self.narrow_truthy_read(test, &mut state);
                // Before `narrow_predicate`, which gives the passing branch the range that the
                // predicate proves: asked after it, `isSafeInteger` would decide itself.
                let predicate = whole_numbers::decided(test, &state);
                whole_numbers::narrow_predicate(test, &mut state);
                self.narrow_call(test, true, &mut state);
                self.narrow_call(test, false, &mut no);
                let answer = match test.kind {
                    ExprKind::Literal(Literal::Boolean(value)) => Some(value),
                    _ => predicate,
                };
                if let Some(value) = answer {
                    if value {
                        no.live = false;
                    } else {
                        state.live = false;
                    }
                }
                (state, no)
            }
        }
    }
    /// The states where the bitwise result `test` is truthy and falsy, which are those of
    /// `test !== 0` and `test === 0`. Why only a bitwise result: it is never `NaN` or `-0`, so
    /// falsy means zero; another number may be falsy without any bit of an operand being clear.
    fn word_test(&mut self, test: &Expr, mut state: State) -> (State, State) {
        let range = self.expr(test, &mut state);
        let mut yes = state.clone();
        let mut no = state;
        let mut writes = Writes::default();
        writes.expr(test);
        // Why not BigInt: `0n` is compared by rules of its own, and no index is one.
        let Some(kind) = range
            .map(|range| range.kind)
            .filter(|kind| *kind != IntegerKind::BigInt && writes.0.is_empty())
        else {
            return (yes, no);
        };
        let zero = Some(Range {
            min: 0,
            max: 0,
            kind,
        });
        let pure = crate::effects::reads_only(test);
        for (operator, branch) in [
            (BinaryOperator::StrictInequality, &mut yes),
            (BinaryOperator::StrictEquality, &mut no),
        ] {
            Self::narrow(test, operator, zero, true, pure, self.carriers, branch);
        }
        if pure {
            bitwise::narrow_word(test, 0, &mut no);
            self.narrow_clear_form(test, BinaryOperator::StrictEquality, zero, &mut no);
        }
        (yes, no)
    }
    /// `if (callee(x))` where the callee returns a Boolean: when it answers `truth`, each argument
    /// that is a local lies in the range its parameter had at every return that may answer so.
    /// Why the summary of a callee not yet analysed is empty and not unknown: like a result that
    /// is still `Bottom`, the branch then waits for the callee, so the arguments it would pass
    /// before the narrowing are never joined into the contracts of the functions it calls.
    fn narrow_call(&self, test: &Expr, truth: bool, state: &mut State) {
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            receiver,
            arguments,
        } = &test.kind
        else {
            return;
        };
        let Some(program) = self.program else {
            return;
        };
        let callee = &program.functions[function];
        if callee.is_async
            || !matches!(&callee.return_kind, ReturnKind::Value(ty) if *ty == ValueType::plain(ScalarKind::Boolean))
        {
            return;
        }
        let Some(summary) = self.observed.summary(function) else {
            return;
        };
        let answers = if truth {
            summary.true_returns()
        } else {
            summary.false_returns()
        };
        let Some(ranges) = answers else {
            state.live = false;
            return;
        };
        let mut writes = Writes::default();
        writes.expr(test);
        let footprint = self.carriers.write_effects.get(*function);
        if truth {
            self.import_true_facts(
                summary,
                receiver.as_deref(),
                arguments,
                &writes,
                footprint,
                state,
            );
        }
        for (argument, range) in arguments.iter().zip(ranges) {
            let (ExprKind::Local(binding), calls::ResultRange::Known(known)) =
                (&argument.kind, range)
            else {
                // A sum of locals is narrowed through the relations it takes part in, which a
                // later use of the same sum reads.
                if let calls::ResultRange::Known(known) = range
                    && writes.0.is_empty()
                    && crate::effects::reads_only(argument)
                {
                    self.relate_range(argument, *known, state);
                }
                continue;
            };
            if writes.0.contains(binding) {
                continue;
            }
            let Some(mut old) = state.values().get(binding).copied() else {
                continue;
            };
            if old.kind != known.kind {
                continue;
            }
            old.min = old.min.max(known.min);
            old.max = old.max.min(known.max);
            if old.min > old.max {
                state.live = false;
            } else {
                state.values_mut().insert(*binding, old);
            }
        }
    }
    /// The values of the field read `expression`, whose range is `own`, that can equal a value in
    /// `other`: its range without the interval no store leaves it in. `None` for any other
    /// expression, and where nothing is left the range is kept for the guard to rule out.
    fn without_gap(
        &self,
        expression: &Expr,
        own: Option<Range>,
        other: Option<Range>,
    ) -> Option<Option<Range>> {
        let ExprKind::Get {
            target: FieldTarget::Object { shape, field },
            ..
        } = &expression.kind
        else {
            return None;
        };
        let (own, other) = (own?, other?);
        let held = self.observed.pieces((*shape, *field))?;
        if own.kind != IntegerKind::Number || other.kind != IntegerKind::Number {
            return None;
        }
        let mut result: Option<Range> = None;
        for (min, max) in points::clip(Some(held), own) {
            let (min, max) = (min.max(other.min), max.min(other.max));
            if min <= max {
                let piece = Range {
                    min,
                    max,
                    kind: own.kind,
                };
                result = Some(result.map_or(piece, |joined| joined.join(piece)));
            }
        }
        Some(result)
    }
    /// `left_sum <op> threshold` where the sum is `x + y`: each operand lies on its side of the
    /// threshold less the other operand. Why only the four orderings: an equality or inequality
    /// of a sum with a range says nothing about either operand that an interval can hold.
    fn narrow_sum(
        &self,
        sum: &Expr,
        operator: BinaryOperator,
        threshold: Option<Range>,
        yes: &mut State,
        no: &mut State,
    ) {
        let ExprKind::Binary {
            operator: BinaryOperator::Addition,
            left,
            right,
        } = &sum.kind
        else {
            return;
        };
        if !matches!(
            operator,
            BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
        ) {
            return;
        }
        let (Some(threshold), Some(first), Some(second)) = (
            threshold,
            self.analysis.get(left.id),
            self.analysis.get(right.id),
        ) else {
            return;
        };
        if [threshold, first, second]
            .iter()
            .any(|range| range.kind != IntegerKind::Number)
        {
            return;
        }
        for (operand, other) in [(left, second), (right, first)] {
            let Some(bound) = threshold.binary(BinaryOperator::Subtraction, other) else {
                continue;
            };
            for (truth, state) in [(true, &mut *yes), (false, &mut *no)] {
                Self::narrow(
                    operand,
                    operator,
                    Some(bound),
                    truth,
                    true,
                    self.carriers,
                    state,
                );
            }
        }
    }
    fn narrow_difference(
        &self,
        expression: &Expr,
        operator: BinaryOperator,
        difference: Option<Range>,
        threshold: Option<Range>,
        yes: &mut State,
        no: &mut State,
    ) {
        let ExprKind::Binary {
            operator: BinaryOperator::Subtraction,
            left,
            right,
        } = &expression.kind
        else {
            return;
        };
        if !matches!(
            operator,
            BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
                | BinaryOperator::Equality
                | BinaryOperator::StrictEquality
        ) {
            return;
        }
        let (Some(difference), Some(threshold), Some(minuend)) =
            (difference, threshold, self.analysis.get(left.id))
        else {
            return;
        };
        if difference.kind != IntegerKind::Number
            || threshold.kind != IntegerKind::Number
            || minuend.kind != IntegerKind::Number
        {
            return;
        }
        let Some(bound) = minuend.binary(BinaryOperator::Subtraction, threshold) else {
            return;
        };
        let Some(reversed) = operator.mirrored() else {
            return;
        };
        Self::narrow(right, reversed, Some(bound), true, true, self.carriers, yes);
        Self::narrow(right, reversed, Some(bound), false, true, self.carriers, no);
        // Why only equality: `left - right === t` also pins `left` to `right + t`, while an
        // inequality between a difference and a threshold bounds just one operand per side.
        if matches!(
            operator,
            BinaryOperator::Equality | BinaryOperator::StrictEquality
        ) && let Some(subtrahend) = self.analysis.get(right.id)
            && subtrahend.kind == IntegerKind::Number
            && let Some(bound) = subtrahend.binary(BinaryOperator::Addition, threshold)
        {
            for (truth, state) in [(true, &mut *yes), (false, &mut *no)] {
                Self::narrow(
                    left,
                    operator,
                    Some(bound),
                    truth,
                    true,
                    self.carriers,
                    state,
                );
            }
        }
    }
    fn narrow(
        left: &Expr,
        operator: BinaryOperator,
        right: Option<Range>,
        truth: bool,
        length_guard: bool,
        carriers: &Carriers<'_>,
        state: &mut State,
    ) {
        if !state.live {
            return;
        }
        let Some(right) = right else {
            return;
        };
        use BinaryOperator as Op;
        let operator = if truth {
            operator
        } else {
            let Some(negated) = operator.negated() else {
                return;
            };
            negated
        };
        if length_guard {
            lengths::narrow(left, operator, right, state);
            field_values::narrow(left, operator, right, &carriers.bigint_fields, state);
        }
        bitwise::narrow_shifted(left, operator, right, state);
        if let ExprKind::Local(binding) = left.kind {
            // Why the other locals too: a local at a fixed distance from the tested one, such as
            // an unwritten copy of it, holds the value the test is about.
            let copies = state.relations.offsets_of(binding);
            Self::narrow_local(binding, operator, right, truth, &carriers.bigints, state);
            for (other, distance) in copies {
                let distance = i128::from(distance);
                if let Some(shifted) = Range::new(
                    i128::from(right.min) + distance,
                    i128::from(right.max) + distance,
                )
                .and_then(|shifted| shifted.cast(right.kind))
                {
                    Self::narrow_local(other, operator, shifted, truth, &carriers.bigints, state);
                }
            }
        } else if matches!(operator, Op::Equality | Op::StrictEquality)
            && right.min == 0
            && right.max == 0
        {
            bitwise::narrow_clear_bits(left, right.kind, state);
        } else if matches!(operator, Op::Equality | Op::StrictEquality)
            && right.min == right.max
            && let ExprKind::Binary {
                operator: Op::Remainder,
                left: dividend,
                right: divisor,
            } = &left.kind
            && let ExprKind::Local(binding) = dividend.kind
            && let Some(mut old) = state.values().get(&binding).copied()
            && old.kind == right.kind
            && old.min >= 0
            && let Some(modulus) = literal_range(divisor)
            && modulus.kind == old.kind
            && modulus.min == modulus.max
            && modulus.min > 0
        {
            if right.min < 0 || right.min >= modulus.min {
                state.live = false;
            } else {
                old.min = old.min.max(right.min);
                if old.min > old.max {
                    state.live = false;
                } else {
                    state.values_mut().insert(binding, old);
                }
            }
        }
    }
    /// The bounds `<operator> right` puts on the local `binding` where it holds.
    fn narrow_local(
        binding: BindingId,
        operator: BinaryOperator,
        right: Range,
        truth: bool,
        bigints: &HashSet<BindingId>,
        state: &mut State,
    ) {
        if !state.live {
            return;
        }
        let held = state.values().value(&binding);
        let Some(old) = held
            .and_then(|held| held.closed().copied())
            .filter(|old| old.kind == right.kind)
        else {
            match narrow_bounds(held, bigints.contains(&binding), operator, right) {
                Narrowed::Unreachable => state.live = false,
                Narrowed::To(value) => state.values_mut().set_value(binding, value),
                Narrowed::Unchanged => {}
            }
            if truth && state.values().get(&binding).is_none() {
                defined_values::narrow_defined(binding, operator, right, state);
            }
            return;
        };
        let Some(next) = held.and_then(|held| held.restrict(operator, right)) else {
            state.live = false;
            return;
        };
        match old.restrict(operator, right) {
            Some(narrowed) => {
                // Why the class is re-recorded: a guard only narrows, and every value it
                // keeps stays in the local's congruence class, so the class survives
                // against the narrowed hull.
                let stride = state.stride_of(binding);
                if !points::narrow(state, binding, narrowed, operator, right) {
                    state.live = false;
                    return;
                }
                if narrowed.min == narrowed.max && narrowed != old {
                    state.relations.gather_constant(binding, narrowed.min);
                }
                if let Some(stride) = stride {
                    state.record_stride(binding, stride);
                }
                // Why apart from the interval: it cannot show a zero left out from inside it.
                if next.excludes_zero()
                    && let Some(value) = state.values().value(&binding)
                {
                    match value.and_nonzero(Some(next)) {
                        Some(value) => state.values_mut().set_value(binding, value),
                        None => state.live = false,
                    }
                }
            }
            None => state.live = false,
        }
    }
    /// A handler runs after the caller's synchronous code, so it starts from
    /// a fresh state seeded only with the intervals of its captures (immutable
    /// scalars, which no other code can rewrite). Input snapshots are
    /// heap-derived, so they are not carried over. Its `return` is not the caller's result.
    fn handler(&mut self, handler: &PromiseHandler, caller: &State) {
        let mut isolated = State::default();
        for id in &handler.captures {
            if let Some(value) = caller.values().value(id) {
                isolated.values_mut().set_value(*id, value);
                isolated.values_mut().set_bits(id, caller.bits(*id));
            }
            if let Some(defined) = caller.defined.get(id) {
                isolated.defined.insert(*id, *defined);
            }
        }
        let returns = std::mem::take(&mut self.return_facts);
        match &handler.body {
            PromiseHandlerBody::Expression(value) => {
                self.expr(value, &mut isolated);
            }
            PromiseHandlerBody::Block(block) => {
                for statement in &block.statements {
                    self.stmt(statement, &mut isolated);
                }
            }
        }
        self.return_facts = returns;
    }
}
/// What a comparison leaves of a value whose interval alone does not take it.
enum Narrowed {
    Unreachable,
    To(Bounds),
    Unchanged,
}
/// Narrows `held`, what the state knows of a place, by `<operator> right`. A place declared
/// `bigint` is whole though nothing is held of it; any other one only where something is.
fn narrow_bounds(
    held: Option<Bounds>,
    bigint: bool,
    operator: BinaryOperator,
    right: Range,
) -> Narrowed {
    let Some(start) = held.or_else(|| bigint.then(|| Bounds::open(IntegerKind::BigInt))) else {
        return Narrowed::Unchanged;
    };
    // Why not a number against a bigint: it may be fractional, which no bound proves away.
    if start.kind() != IntegerKind::BigInt && right.kind == IntegerKind::BigInt {
        return Narrowed::Unchanged;
    }
    match start.restrict(operator, right) {
        None => Narrowed::Unreachable,
        // Nothing is learnt of a bigint with no end and no zero left out.
        Some(next) if next == Bounds::open(next.kind()) && held.is_none() => Narrowed::Unchanged,
        Some(next) => Narrowed::To(next),
    }
}
fn bigint_literal(text: &str) -> Option<Range> {
    let value = i128::from(text.parse::<i64>().ok()?);
    Range::new(value, value)?.cast(IntegerKind::BigInt)
}
pub(crate) fn literal_range(expr: &Expr) -> Option<Range> {
    match &expr.kind {
        ExprKind::Unary { operator, argument } => literal_range(argument)?.unary(*operator),
        ExprKind::Literal(Literal::Number(n)) => Range::number(*n),
        ExprKind::Literal(Literal::Int32(n)) => {
            Range::number(f64::from(*n)).and_then(|r| r.cast(IntegerKind::Int32))
        }
        ExprKind::Literal(Literal::BigInt(n)) => bigint_literal(n.as_str()),
        // Why only sums, differences and products: the interval arithmetic of two single values is
        // exact for them, so `256 * 1024 * 1024` is the constant its operands spell.
        ExprKind::Binary {
            operator:
                operator @ (BinaryOperator::Addition
                | BinaryOperator::Subtraction
                | BinaryOperator::Multiplication),
            left,
            right,
        } => literal_range(left)?.binary(*operator, literal_range(right)?),
        // The bitwise operators of two single integers are exact: each operand is reduced
        // modulo 2^32 as ECMAScript does, and the shift count is taken modulo 32.
        ExprKind::Binary {
            operator:
                operator @ (BinaryOperator::BitwiseOR
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseXor
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
                | BinaryOperator::ShiftRightZeroFill),
            left,
            right,
        } => {
            let (left, right) = (literal_range(left)?, literal_range(right)?);
            if left.min != left.max || right.min != right.max {
                return None;
            }
            // The wrap is exact: a Number constant here is an integer below 2^53.
            let (x, y) = (left.min as i32, right.min as i32);
            let count = (right.min as u32) & 31;
            let value = match operator {
                BinaryOperator::BitwiseOR => f64::from(x | y),
                BinaryOperator::BitwiseAnd => f64::from(x & y),
                BinaryOperator::BitwiseXor => f64::from(x ^ y),
                BinaryOperator::ShiftLeft => f64::from(x << count),
                BinaryOperator::ShiftRight => f64::from(x >> count),
                _ => f64::from((left.min as u32) >> count),
            };
            Range::number(value)
        }
        _ => None,
    }
}
/// Whether the expression yields a Boolean from a comparison or a negation, or a conjunction or
/// disjunction of such, so that `condition` says everything its value does.
fn boolean_form(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary { operator, .. } => operator.mirrored().is_some(),
        ExprKind::Unary {
            operator: UnaryOperator::LogicalNot,
            ..
        } => true,
        ExprKind::Logical {
            operator: LogicalOperator::And | LogicalOperator::Or,
            left,
            right,
        } => boolean_form(left) && boolean_form(right),
        _ => false,
    }
}
// Constructor domains depend only on the heap-blind first solve, never on a
// readonly value established by this collector or the enriched second solve.
#[derive(Default)]
pub struct IntegerFieldFacts {
    pub mutable_numbers: HashSet<(ShapeId, FieldId)>,
    /// The mutable bigint fields of the same objects, candidates for an Int64 cell.
    pub mutable_bigints: HashSet<(ShapeId, FieldId)>,
    /// What a mutable Number field of an object without a constructor starts as: the literal of
    /// its declaration, which every `new` of the shape writes.
    pub ready_starts: HashMap<(ShapeId, FieldId), Range>,
    pub numbers: HashMap<(ShapeId, FieldId), Range>,
    pub array_lengths: HashMap<(ShapeId, FieldId), (u32, u32)>,
}
/// Integer facts about constructor fields, supplied by the proof engine's field collector so
/// that this analysis does not depend on it.
pub type FieldRanges<'f> = &'f dyn Fn(&Analysis, &HashSet<ExprId>) -> IntegerFieldFacts;

/// The range facts of the program, and what was proved about arrays of Numbers while solving them.
pub struct Solution {
    pub ranges: Analysis,
    pub array_families: array_families::Analysis,
    pub negative_zero: negative_zero::Analysis,
    /// What the readers of every local, parameter, return value and field observe of it.
    pub demands: crate::numeric_demand::Demands,
    pub storage: crate::numeric_storage::Storage,
    /// Whether the effort kept a loop from searching its relations. Where it did not, a solve of
    /// the same program that searches every loop gives this solution.
    pub narrowed: bool,
}

/// The hypotheses a solve may assume until a later solve has proved them.
struct Hypotheses<'f> {
    invariants: field_invariants::Store<'f>,
    /// What the first solve continues from, where an earlier analysis left something.
    carried: Option<Carried>,
}

/// What every solve of one analysis reads and none changes.
struct Fixed<'a> {
    carriers: &'a Carriers<'a>,
    zeros: &'a negative_zero::Inventory,
    statics: &'a calls::Static,
}

/// Solves again with the assumptions of the candidates until every one that is left has been
/// proved by the solve that used it.
#[allow(clippy::too_many_arguments)]
fn solve_assumed(
    program: &Program,
    extents: &array_extents::Analysis,
    arrays: &super::array_lengths::Analysis,
    given: &mut Given,
    fields: &HashMap<(ShapeId, FieldId), Range>,
    hypotheses: &mut Hypotheses<'_>,
    fixed: &Fixed<'_>,
    memo: &mut calls::Memo,
) -> (calls::Solved, Option<(Assumed, calls::Fixpoint, Inputs)>) {
    let Hypotheses {
        invariants,
        carried,
    } = hypotheses;
    // Counts the solves in which the families settled, which bound how long they may take.
    let mut round = 0;
    // The assumptions and fixpoint of the solve before.
    let mut pending = carried.take();
    let mut earlier = None;
    let mut retracted = HashSet::default();
    let mut zero_before: Option<negative_zero::Analysis> = None;
    // The assumptions and fixpoint of the first solve, the one a retracted length restarts from.
    let mut opening = None;
    let mut first_round = true;
    loop {
        let mut assumptions = fields.clone();
        // Why `or_insert`: a read-only field whose range is proved keeps that range, not the
        // hypothesis that only admits it to Int32 storage.
        for (key, range) in invariants.intervals.ranges() {
            assumptions.entry(key).or_insert(range);
        }
        given.assumed = invariants.assumed();
        given.elements = invariants.elements.assumptions();
        given.cells = invariants.elements.cell_assumptions();
        given.dense = invariants.elements.dense_operands();
        given.prefixes = invariants.elements.prefix_operands();
        // Why dropped: such a store can leave a hole inside the elements the array started with.
        if extents.stores_unproven_read() {
            given.prefixes.clear();
        }
        let assumed = Assumed {
            fields: assumptions,
            invariants: given.assumed.clone(),
            elements: given.elements.clone(),
            cells: given.cells.clone(),
            dense: given.dense.clone(),
            prefixes: given.prefixes.clone(),
        };
        let inputs = Inputs::of(arrays);
        if let Some(Carried {
            inputs: before,
            assumed: first,
            state,
            dirty,
        }) = pending.take()
            && before == inputs
        {
            earlier = Some((first, state));
            retracted = dirty;
        }
        let restart = earlier
            .take()
            .and_then(|(before, state)| before.restart(&assumed, state, program))
            .map(|mut restart| {
                restart.dirty.extend(std::mem::take(&mut retracted));
                restart
            });
        // Why the seed needs the restart: only where every assumption has widened (the field
        // ranges included) can a range not narrow, so a binding the round before dropped is still
        // dropped by a fresh analysis. A narrower range could keep it.
        let seeded = restart.is_some();
        let (watched_fields, watched_stores) = invariants.intervals.watched();
        let mut check = |partial: &Analysis| invariants.intervals.remove_failed(partial);
        let solved = solve_recalling(
            memo,
            program,
            extents,
            arrays,
            fixed.carriers,
            given,
            &assumed.fields,
            fixed.statics,
            restart,
            Some(calls::Watch {
                fields: &watched_fields,
                stores: &watched_stores,
                fails: &mut check,
            }),
        );
        // Why nothing else is checked: the solve stopped before its fixpoint, and the bounds it
        // moved are the ones the next solve walks under.
        if solved.stopped {
            earlier = Some((assumed, solved.state));
            continue;
        }
        let entries_moved = invariants.intervals.verify_entries(
            program,
            &solved.analysis,
            &fixed.carriers.write_effects,
            &solved.state.field_deltas(),
        );
        let moved = invariants
            .intervals
            .remove_unproved(program, &solved.analysis, false);
        let mut changed = moved || entries_moved;
        changed |= invariants.remove_unproved(&solved.analysis, !moved);
        changed |= invariants.intervals.tighten(&solved.analysis);
        if !changed {
            changed = invariants.propose_gaps(&solved.analysis);
        }
        if !changed {
            changed = invariants.shrink_to_gaps(&solved.analysis);
        }
        if !invariants.elements.is_empty() {
            let zero = negative_zero::analyze_after(
                program,
                fixed.zeros,
                &solved.analysis,
                given.elements.keys().copied().collect(),
                invariants.intervals.keys(),
                &invariants.elements.stores(),
                zero_before.as_ref().filter(|_| seeded),
            );
            // Why the families wait while a field hypothesis moves: a store that reads such a
            // field saw its widest hypothesis, and a family settled on it assumes a range
            // that holds the field wide in turn. The solve ends only on a round where nothing
            // changed, which is a round that settled them, so every published solve was checked.
            if !changed {
                changed |= invariants.elements.settle(&solved.analysis, &zero, round);
                round += 1;
            }
            zero_before = Some(zero);
        }
        if !changed {
            changed = invariants
                .intervals
                .remove_unproved(program, &solved.analysis, true);
            if !changed {
                changed = invariants.intervals.confirm_caps(
                    program,
                    &solved.analysis,
                    &fixed.carriers.write_effects,
                    &solved.state.field_deltas(),
                );
            }
            if !changed {
                changed = invariants.remove_unproved_gaps(&solved.analysis);
            }
        }
        if !changed {
            if first_round {
                opening = Some((assumed, solved.state.clone(), inputs));
            }
            return (solved, opening);
        }
        if first_round {
            opening = Some((assumed.clone(), solved.state.clone(), inputs));
            first_round = false;
        }
        earlier = Some((assumed, solved.state));
    }
}

/// The last hypothesis solve of an analysis whose literal array lengths were then retracted, for
/// the next one to continue from. Why it may: a retracted length only widens what a walk reads,
/// so a fixpoint under the longer list is a post-fixpoint of the walks under the shorter one (at
/// worst less precise, never unsound), and the functions that read a retracted array are walked
/// again.
struct Carried {
    /// What the walks read besides the assumptions, which the solve it came from must have read
    /// equal: a difference here is not one of the widenings the restart accounts for.
    inputs: Inputs,
    assumed: Assumed,
    state: calls::Fixpoint,
    dirty: HashSet<FunctionId>,
}

/// Solves cold or from `restart`, replaying the walks of `memo` whose reads still hold, and adds
/// the walks it takes. Why the earlier walks stay: a seeded solve walks few functions, and the
/// cold solve after it repeats the walks of the cold solve before it wherever the assumption
/// that moved is not read.
#[allow(clippy::too_many_arguments)]
fn solve_recalling(
    memo: &mut calls::Memo,
    program: &Program,
    extents: &array_extents::Analysis,
    arrays: &super::array_lengths::Analysis,
    carriers: &Carriers<'_>,
    given: &Given,
    fields: &HashMap<(ShapeId, FieldId), Range>,
    statics: &calls::Static,
    restart: Option<calls::Restart>,
    watch: Option<calls::Watch<'_>>,
) -> calls::Solved {
    let earlier = Some(&*memo);
    let mut solved = match (restart, watch) {
        (restart, Some(watch)) => calls::solve_watched(
            program, extents, arrays, carriers, given, fields, statics, restart, earlier, watch,
        ),
        (Some(restart), None) => calls::solve_from(
            program, extents, arrays, carriers, given, fields, statics, restart, earlier,
        ),
        (None, None) => calls::solve(
            program, extents, arrays, carriers, given, fields, statics, earlier,
        ),
    };
    memo.absorb(std::mem::take(&mut solved.memo));
    solved
}

/// What a walk reads that each pass of the loop in `solve` derives from its first walk.
#[derive(Clone, PartialEq)]
struct Inputs {
    caps: HashMap<BindingId, u32>,
    fields: HashMap<(ShapeId, FieldId), (u32, u32)>,
}

impl Inputs {
    fn of(arrays: &super::array_lengths::Analysis) -> Self {
        Self {
            caps: arrays.caps.clone(),
            fields: arrays.fields.clone(),
        }
    }
}

/// What a solve assumed.
#[derive(Clone)]
struct Assumed {
    fields: HashMap<(ShapeId, FieldId), Range>,
    invariants: field_invariants::Assumed,
    elements: HashMap<ExprId, Range>,
    cells: HashMap<ExprId, element_cells::Ranges>,
    dense: HashSet<ExprId>,
    prefixes: HashMap<ExprId, u32>,
}

impl Assumed {
    /// The solve of `next` continued from the fixpoint `state` of the solve of `self`, or `None`
    /// where that is not sound. Why it needs every assumption to have only widened: a join never
    /// narrows, so the summaries of a solve under a narrower assumption would stay wider than a
    /// fresh solve finds and the published facts would lose precision. A function whose walk reads
    /// no assumption that changed gives the same walk under the same summaries, so only the
    /// others start dirty. Why a field assumption may widen though it fixes a threshold of the
    /// widening: a summary kept from the earlier solve stopped at a threshold the wider range no
    /// longer names, which can leave it coarser than a fresh solve, never unsound; the functions
    /// that asked the range of the field are walked again.
    fn restart(
        &self,
        next: &Self,
        state: calls::Fixpoint,
        program: &Program,
    ) -> Option<calls::Restart> {
        // Why a prefix may not grow: a longer known prefix proves reads in range that the
        // earlier fixpoint reached through the unproved path, so its summaries cannot be reused.
        if self.invariants != next.invariants {
            return None;
        }
        // Why a field may widen: a walk of a function that never asked for the field reads the
        // same range, and the others start dirty. Why a new one or a narrower one may not: the
        // summaries of the earlier solve would stay wider than a fresh solve finds.
        let mut widened_fields = HashSet::default();
        for (key, range) in &self.fields {
            match next.fields.get(key) {
                None => {}
                Some(wider) if wider == range => continue,
                Some(wider) if range.join(*wider) == *wider => {}
                Some(_) => return None,
            }
            widened_fields.insert(*key);
        }
        if next.fields.keys().any(|key| !self.fields.contains_key(key)) {
            return None;
        }
        let mut moved = HashSet::default();
        // A shorter known prefix only widens what a walk can prove, so the earlier fixpoint stays
        // below the new one and the functions that read the operand are walked again.
        for (key, length) in &self.prefixes {
            match next.prefixes.get(key) {
                Some(next) if next > length => return None,
                Some(next) if next == length => {}
                _ => {
                    moved.insert(*key);
                }
            }
        }
        if next
            .prefixes
            .keys()
            .any(|key| !self.prefixes.contains_key(key))
        {
            return None;
        }
        for (key, range) in &self.elements {
            match next.elements.get(key) {
                None => {}
                Some(wider) if wider == range => continue,
                Some(wider) if range.join(*wider) == *wider => {}
                Some(_) => return None,
            }
            moved.insert(*key);
        }
        if next
            .elements
            .keys()
            .any(|key| !self.elements.contains_key(key))
        {
            return None;
        }
        moved.extend(element_cells::widened(&self.cells, &next.cells)?);
        if !next.dense.is_subset(&self.dense) {
            return None;
        }
        moved.extend(self.dense.difference(&next.dense));
        let mut dirty = containing(program, &moved);
        dirty.extend(state.readers(&widened_fields));
        Some(calls::Restart { state, dirty })
    }
}

/// The functions that contain one of the expressions.
fn containing(program: &Program, keys: &HashSet<ExprId>) -> HashSet<FunctionId> {
    struct Find<'k> {
        keys: &'k HashSet<ExprId>,
        found: bool,
    }
    impl Visit for Find<'_> {
        fn expr(&mut self, expr: &Expr) {
            self.found |= self.keys.contains(&expr.id);
            visit::walk_expr(self, expr);
        }
    }
    program
        .functions
        .iter()
        .filter(|(_, function)| {
            let mut find = Find { keys, found: false };
            visit::function(&mut find, function);
            find.found
        })
        .map(|(id, _)| *id)
        .collect()
}

/// What the solve reads of the program alone, built while the array extents are solved.
pub struct Prepared<'a> {
    carriers: Carriers<'a>,
    arrays: super::array_lengths::Analysis,
    families: array_families::Families,
    zeros: negative_zero::Inventory,
    statics: calls::Static,
}

/// Both closures side by side when called from a rayon pool, one after the other otherwise.
/// Why not `rayon::join` alone: outside a pool it would start on the global pool, whose threads
/// have too small a stack for an analysis that recurses as deep as the program nests.
fn side_by_side<A: Send, B: Send>(
    a: impl FnOnce() -> A + Send,
    b: impl FnOnce() -> B + Send,
) -> (A, B) {
    if rayon::current_thread_index().is_some() {
        rayon::join(a, b)
    } else {
        (a(), b())
    }
}

pub fn prepare<'p>(program: &'p Program, diagnostics: &Diagnostics) -> Prepared<'p> {
    prepare_with_budget(
        program,
        diagnostics,
        typeudon_hir::budget::CompilationBudget::unlimited(),
    )
}

pub fn prepare_with_budget<'p>(
    program: &'p Program,
    diagnostics: &Diagnostics,
    budget: &typeudon_hir::budget::CompilationBudget,
) -> Prepared<'p> {
    let (mut carriers, (arrays, (zeros, (families, statics)))) = side_by_side(
        || Carriers::new_with_budget(program, budget),
        || {
            side_by_side(
                || super::array_lengths::analyze(program),
                || {
                    side_by_side(
                        || negative_zero::Inventory::collect(program),
                        || {
                            let families = array_families::collect(program, diagnostics);
                            let statics = calls::Static::new(program);
                            (families, statics)
                        },
                    )
                },
            )
        },
    );
    let typed = &carriers.typed_elements;
    let containers = &carriers.reference_arrays;
    carriers.replaceable = overwrites::operands(
        program,
        &families,
        &carriers.elements_of,
        &carriers.write_effects,
        |array| typed.contains_key(&array) || containers.contains(&array),
    );
    Prepared {
        carriers,
        arrays,
        families,
        zeros,
        statics,
    }
}

pub fn analyze(
    program: &Program,
    extents: &array_extents::Analysis,
    field_ranges: FieldRanges<'_>,
) -> Solution {
    let diagnostics = Diagnostics::disabled();
    solve(
        program,
        prepare(program, diagnostics),
        extents,
        field_ranges,
        diagnostics,
    )
}

/// What a solve keeps for the next solve of the same program: the walks it took, with what they
/// read, so that a solve at another `Effort` takes again only the walks that read what changed.
#[derive(Default, Clone)]
pub struct Retained {
    memo: calls::Memo,
}

pub fn solve(
    program: &Program,
    prepared: Prepared<'_>,
    extents: &array_extents::Analysis,
    field_ranges: FieldRanges<'_>,
    diagnostics: &Diagnostics,
) -> Solution {
    solve_with_effort(
        program,
        prepared,
        extents,
        field_ranges,
        diagnostics,
        Effort::Full,
        None,
    )
    .0
}

/// Forgets the length caps and what was assumed under them, for a solve that starts over because
/// the walks they came from no longer hold.
fn drop_caps(
    arrays: &mut super::array_lengths::Analysis,
    families: &mut array_families::Families,
    given: &mut Given,
) {
    arrays.caps.clear();
    arrays.lowered.clear();
    families.set_caps(HashMap::default());
    given.assumed = Default::default();
}

/// `solve` with the loops searching as `effort` says.
pub fn solve_with_effort<'p>(
    program: &Program,
    prepared: Prepared<'p>,
    extents: &array_extents::Analysis,
    field_ranges: FieldRanges<'_>,
    diagnostics: &Diagnostics,
    effort: Effort,
    retained: Option<Retained>,
) -> (Solution, Retained) {
    // Parameter/module storage uses allocate(declared) + copy_value; ordinary
    // locals and for-of bindings may instead join an absent actual value, so
    // their declared annotations are deliberately not carrier certificates.
    let Prepared {
        carriers,
        mut arrays,
        mut families,
        zeros,
        statics,
    } = prepared;
    let mut given = Given {
        effort,
        ..Given::default()
    };
    let fixed = Fixed {
        carriers: &carriers,
        zeros: &zeros,
        statics: &statics,
    };
    let mut dropped = HashSet::default();
    let mut seed: Option<calls::Restart> = None;
    let mut carried: Option<Carried> = None;
    let mut memo = retained.unwrap_or_default().memo;
    loop {
        given.assumed.pieces.clear();
        given.elements.clear();
        given.cells.clear();
        given.dense.clear();
        given.prefixes.clear();
        arrays.fields.clear();
        let first = solve_recalling(
            &mut memo,
            program,
            extents,
            &arrays,
            &carriers,
            &given,
            &HashMap::default(),
            fixed.statics,
            seed.take(),
            None,
        );
        // The caps are sound for any sound walk, so the cheap first walk settles them before
        // the assumption solves, which would otherwise start over for each change.
        let early =
            super::length_peaks::extend(program, &first.analysis, &mut arrays, &carriers.read_only);
        // Why the parameters' bounds stay out of `arrays.caps`: they come from the call sites the
        // solve reached under the length assumptions of this pass, and a retracted assumption
        // may have hidden a call that passes a longer array. Each pass reads them anew.
        let mut known = early.clone();
        super::length_peaks::tighten(&mut known, first.state.parameter_caps(&carriers.shapes));
        families.set_caps(known.clone());
        let restart = early != arrays.caps;
        arrays.caps = early;
        if restart {
            dropped = HashSet::default();
            continue;
        }
        let fields = field_ranges(&first.analysis, &first.covered);
        families.resolve_prefixes(&first.analysis);
        arrays.fields = fields.array_lengths;
        let build = |carriers: &Carriers<'_>| {
            let relations = field_relations::candidates(
                program,
                &first.analysis,
                carriers,
                &fields.mutable_numbers,
                &fields.numbers,
            );
            let mut invariants = field_invariants::Store::new(
                element_hypotheses::Candidates::new(&families, &first.analysis, &relations),
                field_intervals::Intervals::new(
                    program,
                    &first.analysis,
                    fields.mutable_numbers.clone(),
                    fields.mutable_bigints.clone(),
                    &fields.ready_starts,
                ),
                relations,
            );
            invariants.assume_entries(program, &carriers.write_effects, &first.analysis);
            Hypotheses {
                invariants,
                carried: None,
            }
        };
        let mut hypotheses = build(&carriers);
        hypotheses.carried = carried.take();
        hypotheses.invariants.elements.drop_all(&dropped);
        let mut opening = None;
        let mut first_state = None;
        let walk = if fields.numbers.is_empty()
            && arrays.fields.is_empty()
            && hypotheses.invariants.is_empty()
        {
            first
        } else {
            first_state = Some(first.state);
            let (solved, assumed) = solve_assumed(
                program,
                extents,
                &arrays,
                &mut given,
                &fields.numbers,
                &mut hypotheses,
                &fixed,
                &mut memo,
            );
            opening = assumed;
            solved
        };
        // The caps that need ranges (the length of an array built by pushes) come from a solve,
        // and the solve that uses them starts over.
        let capped =
            super::length_peaks::extend(program, &walk.analysis, &mut arrays, &carriers.read_only);
        if capped != arrays.caps {
            // Why nothing stays dropped: a family fell for want of the bound the new caps give
            // (a histogram counts at most the length of the array it walks), and a bound only
            // ever helps. The caps change finitely often, so the restarts still end.
            dropped = HashSet::default();
            families.set_caps(capped.clone());
            arrays.caps = capped;
            continue;
        }
        // The literal length is an inductive invariant only if every possible
        // store preserves it. Removing failed assumptions and reanalyzing also
        // removes certificates derived through another rejected array.
        let before = arrays.lengths.len();
        let lengths_before = arrays.lengths.clone();
        arrays.lengths.retain(|id, length| {
            arrays.stores.get(id).is_none_or(|stores| {
                stores.iter().all(|index| {
                    walk.analysis
                        .get(*index)
                        .is_some_and(|range| range.min >= 0 && range.max < i64::from(*length))
                })
            })
        });
        if arrays.lengths.len() == before {
            let (negative_zero, demands, storage, elements) = settled_storage(
                program,
                &walk.analysis,
                hypotheses.invariants,
                &given,
                &carriers,
                extents,
                &fields.mutable_numbers,
                &zeros,
                &families,
                diagnostics,
            );
            let array_families =
                array_families::Analysis::new(families, elements, &walk.analysis, diagnostics);
            let mut ranges = walk.analysis;
            ranges.cover_wrapped_reads(program, storage.wrapped());
            let solution = Solution {
                ranges,
                array_families,
                negative_zero,
                demands,
                storage,
                narrowed: given.narrowed.into_inner(),
            };
            return (solution, Retained { memo });
        }
        dropped = hypotheses.invariants.elements.dropped();
        let retracted: HashSet<BindingId> = lengths_before
            .keys()
            .filter(|id| !arrays.lengths.contains_key(id))
            .copied()
            .collect();
        // Why the caps start over, and every walk with them: they only ever grow, and the ones a
        // walk under a retracted length found still hold it, as the length of an array built
        // from that one does.
        if !arrays.caps.is_empty() {
            drop_caps(&mut arrays, &mut families, &mut given);
            dropped = HashSet::default();
            continue;
        }
        let dirty = reading(program, &retracted);
        match first_state {
            Some(first) => {
                carried = opening.map(|(assumed, state, inputs)| Carried {
                    inputs,
                    assumed,
                    state,
                    dirty: dirty.clone(),
                });
                seed = Some(calls::Restart {
                    state: first,
                    dirty,
                });
            }
            None => {
                seed = Some(calls::Restart {
                    state: walk.state,
                    dirty,
                })
            }
        }
    }
}

/// What the solve that proved its assumptions decides about how its numbers are stored.
#[allow(clippy::too_many_arguments)]
fn settled_storage(
    program: &Program,
    analysis: &Analysis,
    invariants: field_invariants::Store<'_>,
    given: &Given,
    carriers: &Carriers<'_>,
    extents: &array_extents::Analysis,
    mutable_numbers: &HashSet<(ShapeId, FieldId)>,
    zeros: &negative_zero::Inventory,
    families: &array_families::Families,
    diagnostics: &Diagnostics,
) -> (
    negative_zero::Analysis,
    crate::numeric_demand::Demands,
    crate::numeric_storage::Storage,
    Vec<Option<Range>>,
) {
    let negative_zero = negative_zero::analyze(
        program,
        zeros,
        analysis,
        // The elements of an integer typed array are whole numbers, and none is `-0`.
        given
            .elements
            .keys()
            .chain(carriers.typed_elements.keys())
            .copied()
            .collect(),
        invariants.intervals.keys(),
        &HashSet::default(),
    );
    let field_values = invariants.intervals.values(analysis, &negative_zero);
    let int64_fields = invariants.intervals.int64_fields();
    let elements = invariants.elements.ranges();
    let int32_array_operands = families.int32_operands(&elements);
    let unobserved_entries = carriers
        .absent_local_observations
        .iter()
        .filter_map(|(&binding, observations)| {
            extents
                .local_reads_defined(&observations.reads, &observations.compound_targets)
                .then_some(binding)
        })
        .collect();
    let (demands, storage) = crate::numeric_storage::analyze(
        program,
        &crate::numeric_storage::Measured {
            ranges: analysis,
            zeros: &negative_zero,
            fields: &field_values,
            int64_fields: &int64_fields,
            int32_array_operands: &int32_array_operands,
            unobserved_entries: &unobserved_entries,
        },
        mutable_numbers,
        carriers.statement_facts.as_ref(),
        diagnostics,
    );
    invariants.elements.report_dropped(analysis, diagnostics);
    if carriers
        .shapes
        .values()
        .any(|shape| shape.positions.dropped())
    {
        diagnostics.note_dropped_relations();
    }
    (negative_zero, demands, storage, elements)
}

/// The functions that mention one of the bindings.
fn reading(program: &Program, ids: &HashSet<BindingId>) -> HashSet<FunctionId> {
    struct Find<'k> {
        ids: &'k HashSet<BindingId>,
        found: bool,
    }
    impl Visit for Find<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Local(id) | ExprKind::Module(id) = expr.kind {
                self.found |= self.ids.contains(&id);
            }
            visit::walk_expr(self, expr);
        }
    }
    program
        .functions
        .iter()
        .filter(|(_, function)| {
            let mut find = Find { ids, found: false };
            visit::function(&mut find, function);
            find.found
        })
        .map(|(id, _)| *id)
        .collect()
}
