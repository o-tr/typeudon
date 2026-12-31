//! Whether the read of an array element finds an element, from the analyses alone.
//!
//! Why this is a separate query and not part of the emitter: the type of an `a[i]` read has
//! to be known before emission (admission, places and joined arms read it), and every proof
//! below is a fact about the program, not about the visit that emits it. The emitter keeps
//! its own proofs for the facts that exist only while emitting (the bounds a value carries,
//! the numbers a slot is known to hold, the call being emitted).
//!
//! The proofs that depend on arrays not shrinking are offered only where no array shrinks or
//! the read cannot run after the function suspended (`suspension`).
use crate::array_extents;
use crate::array_layout;
use crate::array_loops;
use crate::array_mutation;
use crate::grid_rows;
use crate::hir::literals::{NegativeZero, int32_value};
use crate::hir::{Expr, ExprKind, Literal};
use crate::integer_ranges;
use crate::suspension;
use typeudon_hir::flow::Index;
use typeudon_hir::{
    ArrayElementKind, BindingId, ExprId, ForOfBinding, FunctionId, HashMap, IterationObservation,
    ValueType, WalkPresence,
};

/// Whether the `count` positions from `start` lie inside an array of at least `length` elements,
/// each given as its least and greatest value.
pub fn span_inside(start: (i64, i64), count: (i64, i64), length: usize) -> bool {
    start.0 >= 0
        && count.0 >= 0
        && start.1 <= i64::from(i32::MAX)
        && count.1 <= i64::from(i32::MAX)
        // Host-side wide arithmetic cannot overflow the Int32 ABI.
        && start.1 + count.1 <= length as i64
}

/// A checked walk's element proof and the storage declaration it may use.
/// Keep the logical source binding unchanged: a const only needs the actual
/// value's absence state, while mutable storage must hold its declared domain.
#[derive(Clone, Copy)]
pub struct WalkBinding {
    pub requires_presence: bool,
    pub present: bool,
    pub storage_declaration: ValueType,
}

/// The analyses whose answers decide element presence.
#[derive(Clone, Copy)]
pub struct ElementPresence<'a> {
    pub loops: &'a array_loops::Analysis,
    pub grids: &'a grid_rows::Analysis,
    pub layout: &'a array_layout::Analysis,
    pub ranges: &'a integer_ranges::Analysis,
    pub mutation: &'a array_mutation::Analysis,
    pub extents: &'a array_extents::Analysis,
    pub fields: &'a crate::proof::FieldFacts,
    /// The prefix of an Int32 array family that holds at any time, by operand.
    pub family_prefixes: &'a HashMap<ExprId, u32>,
    /// The least length each array parameter holds at entry, over every call that can reach it.
    pub parameter_minima: &'a HashMap<BindingId, u32>,
    /// Whether any array in the program may shrink.
    pub arrays_may_shrink: bool,
    /// Where each function may have suspended, after which an array may have shrunk.
    pub suspension: &'a suspension::Analysis,
    pub index: &'a Index<'a>,
}

impl ElementPresence<'_> {
    /// The least length the array in the parameter `binding` has.
    fn parameter_minimum(&self, binding: BindingId) -> u32 {
        self.parameter_minima.get(&binding).copied().unwrap_or(0)
    }

    /// The least length of the array the read `read` gives, as far as the walk of the program's
    /// flow knows it.
    pub fn extent_minimum(&self, read: ExprId) -> Option<u32> {
        self.extents
            .minimum(read, |binding| self.parameter_minimum(binding))
    }

    /// Whether every `shift()` or `pop()` on the receiver runs on a non-empty array without
    /// holes, so the element it removes is present.
    pub fn removal_read(&self, array: &Expr) -> bool {
        self.ranges.removal_nonempty(array.id)
            && (self.layout.hole_free_at(array) || self.layout.dense_at(array))
    }

    /// The rows promised by a read `grid[index]` of a grid, where the index stays inside them: a
    /// counted loop over the rows, or an index range below their count.
    pub fn grid_row_read(&self, array: &Expr, index: &Expr) -> Option<grid_rows::Rows> {
        let rows = self.grids.rows_of(array.id, index.id)?;
        (self.loops.contains(array.id, index.id)
            || self
                .ranges
                .get(index.id)
                .is_some_and(|range| range.array_index() && (range.max as usize) < rows.count))
        .then_some(rows)
    }

    /// Whether the read of `array[index]` in `function` finds an element at every visit.
    pub fn index_read(&self, function: Option<FunctionId>, array: &Expr, index: &Expr) -> bool {
        if self.initialized_index(function, array, index) {
            return true;
        }
        if self.grid_row_read(array, index).is_some() {
            return true;
        }
        if self.suspended_before_read(function, array, index) {
            return false;
        }
        let hole_free = self.hole_free(array);
        if hole_free && self.index_inside_within(function, array, index, self.ranges.get(index.id))
        {
            return true;
        }
        let below_length = self.below_length_inside(array.id, self.ranges.get(index.id));
        below_length && (hole_free || self.stored_below_cursor(array))
    }

    /// Whether the read is below a cursor of the array and the element it finds is present. The cursor
    /// shows that no position below it was skipped, and the layout that nothing stored was absent.
    pub fn stored_below_cursor(&self, array: &Expr) -> bool {
        self.ranges.below_cursor(array.id) && self.layout.given_only_present(array)
    }

    /// Whether no position below the length of the array is a hole, at every visit.
    /// Why public: a `for-of` over such an array binds elements that are all present, and the
    /// loop is the only reader of that fact.
    pub fn hole_free(&self, array: &Expr) -> bool {
        self.layout.hole_free_at(array)
    }

    /// A walk requiring present elements may use the checked semantic result
    /// contract, without reclassifying the array's physical backing.
    pub fn walk_elements_present(&self, array: &Expr, required: bool) -> bool {
        self.hole_free(array) || required && self.layout.never_lacks_an_element(array)
    }

    /// Project the immutable walk binding from the existing physical and
    /// semantic element proofs. Read coverage alone cannot exclude a stored
    /// undefined; the descriptor and the value-origin proof must agree.
    pub fn walk_binding(
        &self,
        array: &Expr,
        binding: &ForOfBinding,
        element: ArrayElementKind,
    ) -> WalkBinding {
        let requires_presence = if binding.observation() == Some(IterationObservation::ClosedLog) {
            !self.layout.closed_array_storage(array)
        } else {
            binding.presence() == WalkPresence::RequireNeverLacking
        };
        let present = !element.null_holes() && self.walk_elements_present(array, requires_presence);
        let mut storage_declaration = binding.declared;
        if present
            && binding.observation().is_some()
            && !binding.mutable
            && storage_declaration.undefined
            && !element.stores_undefined()
            && self.layout.never_given_undefined(array)
        {
            storage_declaration.undefined = false;
        }
        WalkBinding {
            requires_presence,
            present,
            storage_declaration,
        }
    }

    /// Whether an array may have shrunk since the function suspended, when the read runs.
    fn suspended_before_read(
        &self,
        function: Option<FunctionId>,
        array: &Expr,
        index: &Expr,
    ) -> bool {
        self.arrays_may_shrink
            // Why the index too: the emitter asks for the array operand after both operands are
            // emitted, so an await in the index operand has run by then.
            && function.is_none_or(|function| {
                self.suspension.after(self.index, function, array.id)
                    || self.suspension.after(self.index, function, index.id)
            })
    }

    /// Whether the index is a whole number below the least length the flow of the program shows
    /// the array to have, where nothing between that bound and the read can shorten the array.
    /// Why public and apart from presence: the emitter skips the length test on it, an array of
    /// references included, though only an array without holes also has the element there.
    /// Why the range is an argument: at the visit being emitted a call site may narrow the range
    /// the program-wide solve found.
    pub fn index_inside_within(
        &self,
        function: Option<FunctionId>,
        array: &Expr,
        index: &Expr,
        range: Option<crate::integer_range::Range>,
    ) -> bool {
        if self.suspended_before_read(function, array, index) {
            return false;
        }
        // Why the range of every visit, not `range`: the relation was found under it.
        if self.related_inside(array.id, index.id, self.ranges.get(index.id)) {
            return true;
        }
        let kept = self.mutation.stable_expr(array.id)
            || self.grids.is_row(array.id)
            || function.is_some_and(|function| self.mutation.function_shrink_free(function))
            // Why an isolated read counts: nothing but the operations the walk follows reaches the
            // array. Why the index is a literal or a local: any other index may run one of them,
            // a `shift` for one, after the read of the array was recorded.
            || (self.extents.isolated_read(array.id)
                && matches!(index.kind, ExprKind::Literal(_) | ExprKind::Local(_)))
            || self.extents.tuple_row(array.id);
        if !kept {
            return false;
        }
        let length = self
            .extent_minimum(array.id)
            .into_iter()
            .chain(self.fields.array_minimum(array.id))
            .chain(
                self.grids
                    .row_length_at(array.id)
                    .and_then(|n| u32::try_from(n).ok()),
            )
            .chain(
                self.grids
                    .row_variable_length(array.id)
                    .and_then(|n| u32::try_from(n).ok()),
            )
            .max()
            .unwrap_or(0) as usize;
        // Why the literal beside the range: the range solve leaves a literal operand of a read
        // that follows a call without a Number range, though its value is the same at every visit.
        let greatest = match &index.kind {
            ExprKind::Literal(Literal::Number(number)) => int32_value(*number, NegativeZero::Zero)
                .filter(|index| (0..i32::MAX).contains(index))
                .map(|index| index as usize),
            // Why both ranges: the one of a call site is narrower for a parameter and may be
            // wider for the rest, where the program-wide one holds at every visit.
            _ => range
                .into_iter()
                .chain(self.ranges.get(index.id))
                .filter(|range| range.array_index())
                .map(|range| range.max as usize)
                .min(),
        };
        greatest.is_some_and(|greatest| greatest < length)
    }

    /// Whether a relation found the index below the length of the array at every visit, and
    /// `range`, the index's, makes it a whole number from zero.
    /// Why `array_length` and not `array_index`: an index below the length of an array is below
    /// `i32::MAX`, so a range that reaches it only because the analysis could not exclude it
    /// needs nothing more than being a whole number from zero.
    pub fn below_length_inside(
        &self,
        array: ExprId,
        range: Option<crate::integer_range::Range>,
    ) -> bool {
        self.ranges.below_length(array) && range.is_some_and(|range| range.array_length())
    }

    /// Whether a counted loop or a relation to the length puts the index inside the array.
    /// Why no stability test: both hold at every visit.
    pub fn related_inside(
        &self,
        array: ExprId,
        index: ExprId,
        range: Option<crate::integer_range::Range>,
    ) -> bool {
        self.loops.contains(array, index) || self.below_length_inside(array, range)
    }

    /// Whether the index is inside an array of a fixed length (a `UdonArray` or an Inspector
    /// array) that holds at least `least` elements.
    /// Why no stability test, unlike `index_inside`: such an array never shrinks. That the program
    /// may hold another one by the read is for the ranges to see, which drop the relation; the
    /// suspension test is the one every kind asks of it.
    pub fn fixed_index_inside(
        &self,
        function: Option<FunctionId>,
        array: &Expr,
        index: &Expr,
        least: usize,
    ) -> bool {
        self.loops.contains(array.id, index.id)
            || (!self.suspended_before_read(function, array, index)
                && self.below_length_inside(array.id, self.ranges.get(index.id)))
            || self.range_below(index.id, least)
    }

    /// Whether every value of the index is a whole number from zero below `length`.
    fn range_below(&self, index: ExprId, length: usize) -> bool {
        self.ranges
            .get(index)
            .is_some_and(|range| range.array_index() && (range.max as usize) < length)
    }

    /// Whether the index of a typed array read is a whole number below the fewest elements the
    /// flow of the program shows the array to have.
    /// Why no stability or suspension test, unlike `index_inside`: the length of a typed array
    /// never changes.
    pub fn typed_index_inside(&self, array: &Expr, index: &Expr) -> bool {
        self.typed_index_inside_range(array, self.ranges.get(index.id))
    }

    /// `typed_index_inside` for a range already displaced to the index being read.
    fn typed_index_inside_range(
        &self,
        array: &Expr,
        range: Option<crate::integer_range::Range>,
    ) -> bool {
        let Some(range) = range else {
            return false;
        };
        let length = self
            .extent_minimum(array.id)
            .into_iter()
            .chain(self.ranges.view_length(array.id))
            .max()
            .unwrap_or(0) as usize;
        range.array_index() && (range.max as usize) < length
    }

    /// Whether the read of a typed array element finds an element at every visit.
    pub fn typed_index_read(
        &self,
        function: Option<FunctionId>,
        array: &Expr,
        index: &Expr,
    ) -> bool {
        self.typed_index_inside(array, index)
            // Why the suspension test: the relation to the length is offered under it where arrays
            // are read, and the emitter applies the same condition to a typed array.
            || (!self.suspended_before_read(function, array, index)
                && self.below_length_inside(array.id, self.ranges.get(index.id)))
    }

    /// Whether a typed array read at the program point where `array[index]` is evaluated finds
    /// an element at `index` displaced by `offset`, in exact integer arithmetic. Why a separate
    /// form: a joined load emitted at this point reads every offset there, so the ranges and
    /// length relation in force at this point must answer for each displaced index, not for the
    /// later read the offset was written at.
    pub fn typed_index_read_at(
        &self,
        function: Option<FunctionId>,
        array: &Expr,
        index: &Expr,
        offset: i64,
    ) -> bool {
        let range = self
            .ranges
            .get(index.id)
            .and_then(|range| range.displaced(offset));
        if self.typed_index_inside_range(array, range) {
            return true;
        }
        if self.suspended_before_read(function, array, index) {
            return false;
        }
        self.ranges.below_length_shifted(array.id, offset)
            && range.is_some_and(|range| range.array_length())
    }

    /// Whether the index is below a prefix of the array every element of which is present.
    /// Why the family and layout prefixes ask nothing of the bounds: they hold at any time. The
    /// prefixes the read-site extents give need the array kept, or an index that is a literal
    /// or a local, which no write between the prefix and the read changes.
    pub fn initialized_index(
        &self,
        function: Option<FunctionId>,
        array: &Expr,
        index: &Expr,
    ) -> bool {
        if self.ranges.store_after_removal_appends(array.id) {
            return false;
        }
        // An isolated array's exact stable prefix already excludes other writes. A store into
        // an unrelated array does not end it; a possibly effectful index is still checked below.
        let simple_index = matches!(index.kind, ExprKind::Literal(_) | ExprKind::Local(_));
        if simple_index
            && self.extents.isolated_read(array.id)
            && self
                .extents
                .stable_initialized_prefix(array.id)
                .is_some_and(|prefix| self.range_below(index.id, prefix as usize))
        {
            return true;
        }
        // Other prefixes count elements the array started with, and an unproved store can leave
        // a hole inside them.
        if self.mutation.stores_unproven_read() {
            return false;
        }
        let family = self.family_prefixes.get(&array.id).copied();
        let always = family
            .unwrap_or(0)
            .max(self.layout.initialized_prefix(array.id).unwrap_or(0))
            as usize;
        let stable_bounds = simple_index
            || (!self.suspended_before_read(function, array, index)
                && (self.mutation.stable_expr(array.id)
                    || self.grids.is_row(array.id)
                    || function.is_some_and(|function| self.mutation.function_stable(function))));
        let prefix = if stable_bounds {
            let stable = self
                .extents
                .stable_initialized_prefix(array.id)
                .unwrap_or(0);
            let read = if self.mutation.presence_preserved(array.id) {
                self.extents
                    .initialized_prefix(array.id)
                    .max(self.extents.gated_prefix(array.id))
                    .unwrap_or(0)
            } else {
                0
            };
            always.max(stable.max(read) as usize)
        } else {
            always
        };
        self.range_below(index.id, prefix)
    }
}
