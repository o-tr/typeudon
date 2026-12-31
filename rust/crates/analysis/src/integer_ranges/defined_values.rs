//! Numeric intervals conditional on a value not being undefined. This domain
//! does not establish presence and is never published as an unconditional fact.
use super::*;
use calls::ResultRange::{self, Bottom, Known, Top};

pub(super) fn join(left: &mut State, right: &State) {
    left.defined.retain(|id, value| {
        value.join(right.defined.get(id).copied().unwrap_or(Top), None);
        *value != Top
    });
}

pub(super) fn promote(
    left: &Expr,
    operator: BinaryOperator,
    right: &Expr,
    yes: &mut State,
    no: &mut State,
) {
    // The local, and whether the comparison holding shows it defined or `undefined`.
    let (local, equal_is_defined) = match (&left.kind, &right.kind) {
        (ExprKind::Local(id), ExprKind::Literal(Literal::Undefined))
        | (ExprKind::Literal(Literal::Undefined), ExprKind::Local(id)) => (*id, false),
        (ExprKind::Unary { .. }, ExprKind::Literal(Literal::String(text))) => {
            match typeof_local(left, text) {
                Some(id) => (id, true),
                None => return,
            }
        }
        (ExprKind::Literal(Literal::String(text)), ExprKind::Unary { .. }) => {
            match typeof_local(right, text) {
                Some(id) => (id, true),
                None => return,
            }
        }
        _ => return,
    };
    let equal = match operator {
        BinaryOperator::StrictEquality => true,
        BinaryOperator::StrictInequality => false,
        _ => return,
    };
    let defined = if equal == equal_is_defined { yes } else { no };
    // Why only a local with no range: one that a guard narrowed is inside the range it has where
    // defined, which would widen it again.
    if !defined.values().contains_key(&local)
        && let Some(&Known(value)) = defined.defined.get(&local)
    {
        defined.values_mut().insert(local, value);
    }
}

/// The local of `typeof local` compared with a text that only a defined value has.
fn typeof_local(operand: &Expr, text: &str) -> Option<BindingId> {
    match &operand.kind {
        ExprKind::Unary {
            operator: UnaryOperator::Typeof,
            argument,
        } if text != "undefined" => match argument.kind {
            ExprKind::Local(id) => Some(id),
            _ => None,
        },
        _ => None,
    }
}

/// A comparison that holds with a Number is false for `undefined`, which converts to `NaN`, so a
/// local that has a range only where it is defined has it narrowed by the comparison in the branch
/// where it held, and is defined there.
pub(super) fn narrow_defined(
    local: BindingId,
    operator: BinaryOperator,
    right: Range,
    state: &mut State,
) {
    use BinaryOperator as Op;
    if !matches!(
        operator,
        Op::LessThan
            | Op::LessEqualThan
            | Op::GreaterThan
            | Op::GreaterEqualThan
            | Op::Equality
            | Op::StrictEquality
    ) {
        return;
    }
    let Some(Known(old)) = state.defined.get(&local).copied() else {
        return;
    };
    if old.kind != right.kind {
        return;
    }
    match old.restrict(operator, right) {
        Some(narrowed) => {
            state.values_mut().insert(local, narrowed);
        }
        None => state.live = false,
    }
}

impl Walk<'_> {
    /// The range an element read has when it is defined, in an array the solve assumes to hold
    /// only elements of one range.
    pub(super) fn assumed_element(&self, expr: &Expr) -> Option<Range> {
        let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &expr.kind else {
            return None;
        };
        let family = self.array_elements(array)?;
        Some(self.cell_element(array, index, family))
    }
    /// `range` narrowed to what the cells `index` may name hold, where the array is split.
    pub(super) fn cell_element(&self, array: &Expr, index: &Expr, range: Range) -> Range {
        self.observed
            .cells(array.id)
            .zip(self.analysis.get(index.id))
            .and_then(|(cells, index)| {
                if self.analysis.below_cursor(array.id)
                    && index.array_length()
                    && let Some(written) = cells.written
                {
                    return Some(written);
                }
                element_cells::read(&cells.positions, index)
            })
            .filter(|cell| cell.kind == range.kind)
            .and_then(|cell| {
                let narrowed = Range::new(
                    i128::from(range.min.max(cell.min)),
                    i128::from(range.max.min(cell.max)),
                )?;
                Some(Range {
                    kind: range.kind,
                    ..narrowed
                })
            })
            .unwrap_or(range)
    }
    /// The range of the elements of the array `array` where it holds numbers the solve assumes
    /// one range for: a typed array keeps the range of the family, or of its element type.
    pub(super) fn array_elements(&self, array: &Expr) -> Option<Range> {
        // A family the solve assumes a narrower range for comes first.
        self.observed.element(array.id).or_else(|| {
            let (min, max) = *self.carriers.typed_elements.get(&array.id)?;
            Range::new(min.into(), max.into())
        })
    }
    /// The range of a Number operand of a bitwise operator or a shift, which the operator coerces
    /// with ToInt32: an element or a local that is `undefined` (a hole, a read past the end) is
    /// `0` there, so the range it has when defined, joined with zero, holds in both cases.
    pub(super) fn coerced_operand(
        &self,
        expr: &Expr,
        range: Option<Range>,
        state: &State,
    ) -> Option<Range> {
        if let Some(range) = range {
            return (range.kind == IntegerKind::Number).then_some(range);
        }
        let defined = match &expr.kind {
            ExprKind::Local(id) => match state.defined.get(id) {
                Some(Known(range)) => *range,
                _ => return None,
            },
            _ => self.assumed_element(expr)?,
        };
        (defined.kind == IntegerKind::Number).then_some(defined.join(Range::number(0.0)?))
    }
    /// Whether every position below the length of the array holds an element, so that a walk of it
    /// or a read inside it never finds a hole. An array that is only appended to has one at each,
    /// and so does an integer typed array, even as a parameter or a field of unknown length.
    /// Why not `stores_unproven_read` here: `dense` already drops an array that is given a value
    /// that may be `undefined`, and that flag answers for the whole program.
    pub(super) fn every_element_present(&self, array: &Expr) -> bool {
        self.observed.dense(array.id) || self.carriers.typed_elements.contains_key(&array.id)
    }
    /// The range of the element `array[index]` where the read is proved to find one: the index is
    /// inside the prefix of the array that is certain to be initialised.
    pub(super) fn element_inside(&self, array: &Expr, index: &Expr) -> bool {
        let prefix = self
            .extents
            .initialized_prefix(array.id)
            .into_iter()
            .chain(self.extents.stable_initialized_prefix(array.id))
            .chain(self.observed.prefix(array.id))
            .max()
            .filter(|_| !self.extents.stores_unproven_read());
        let Some(index) = self.analysis.get(index.id) else {
            return false;
        };
        let in_prefix =
            prefix.is_some_and(|prefix| index.min >= 0 && index.max < i64::from(prefix));
        // The room of this access puts the index below the length, whatever prefix is known.
        let below_length = (index.min >= 0
            || self.analysis.index_from_zero.get(array.id).is_some())
            && self.every_element_present(array)
            && (!self.extents.stores_unproven_read()
                || self.carriers.typed_elements.contains_key(&array.id))
            && self
                .analysis
                .room
                .get(array.id)
                .is_some_and(|room| room < 0);
        // Why not a cursor of the array: it shows that no position was skipped, not that what was
        // stored is present, and the layout that knows is solved from these ranges.
        in_prefix || below_length
    }
    /// The range a read of `array[index]` has where it finds an element, whether the read is
    /// written out or is the one a combining write makes.
    pub(super) fn element_range(&self, array: &Expr, index: &Expr, state: &State) -> Option<Range> {
        self.stored_element(array, index, state)
            .map(|hull| self.cell_element(array, index, hull))
            .or_else(|| {
                let elements = self
                    .element_inside(array, index)
                    .then(|| self.array_elements(array))??;
                Some(self.cell_element(array, index, elements))
            })
    }
    /// Records whether the store `array[index]` lands below the length the array certainly has, so
    /// that it leaves no hole below it.
    pub(super) fn record_store_room(
        &mut self,
        array: &Expr,
        index: &Expr,
        survives: StoreExtent,
        before: Option<i64>,
    ) {
        let length = self.extents.minimum(array.id, |_| 0);
        // Why the range an index has where it is defined also counts: a key that is `undefined`
        // is stored as the property of that name, so it leaves no hole.
        let exact_index = self.analysis.get(index.id);
        let index = exact_index.or_else(|| match self.defined_expression(index) {
            Known(range) => Some(range),
            _ => None,
        });
        let in_extent = length
            .zip(index)
            .is_some_and(|(length, index)| index.min >= 0 && index.max < i64::from(length));
        // The room of this access, which `place` recorded just before, is below the length where a
        // relation bounds the index under it (`at < cells.length`).
        let in_room =
            index.is_some_and(|index| index.min >= 0) && self.analysis.below_length(array.id);
        let inside = match survives {
            StoreExtent::Room => in_extent || in_room,
            StoreExtent::Extent => in_extent,
            StoreExtent::Removals(_) | StoreExtent::Unknown => false,
        };
        // One removal can turn a strict pre-RHS bound into an append at the
        // new logical length. This receipt never states the element existed.
        let post_append = match survives {
            StoreExtent::Removals(bound) => {
                before
                    .and_then(|room| room.checked_add(i64::from(bound)))
                    .is_some_and(|room| room <= 0)
                    // Zero is already at or below every array length; it needs no shifted receipt.
                    && exact_index.is_some_and(|range| range.min >= 0 && range.max > 0)
            }
            _ => false,
        };
        self.analysis.store_room.record(
            array.id,
            if post_append {
                Some(0)
            } else {
                inside.then_some(-1)
            },
        );
    }
    pub(super) fn defined_expression(&self, expr: &Expr) -> ResultRange {
        self.defined_expressions
            .get(&expr.id)
            .copied()
            .unwrap_or(Top)
    }
    /// The range an element read has when it finds an element: what the family or the counters
    /// assume of its array, narrowed by the hull the walk keeps of a private one.
    pub(super) fn element_when_defined(&self, expr: &Expr, state: &State) -> Option<Range> {
        let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &expr.kind else {
            return None;
        };
        self.element_hull_when_defined(expr, (array, index), state)
    }
    fn element_hull_when_defined(
        &self,
        expr: &Expr,
        (array, index): (&Expr, &Expr),
        state: &State,
    ) -> Option<Range> {
        let hull = self.defined_hull(array, index, state);
        match (self.assumed_element(expr), hull) {
            (Some(assumed), Some(hull)) if assumed.kind == hull.kind => Range::new(
                i128::from(assumed.min.max(hull.min)),
                i128::from(assumed.max.min(hull.max)),
            )
            .map(|range| Range {
                kind: assumed.kind,
                ..range
            }),
            (assumed, hull) => assumed.or(hull),
        }
    }
    pub(super) fn expression_when_defined(
        &self,
        expr: &Expr,
        range: Option<Range>,
        state: &State,
    ) -> ResultRange {
        if let Some(range) = range {
            return Known(range);
        }
        match &expr.kind {
            ExprKind::Literal(Literal::Undefined) => Bottom,
            ExprKind::Local(id) => state.defined.get(id).copied().unwrap_or(Top),
            ExprKind::Index(_) => self.element_when_defined(expr, state).map_or(Top, Known),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self
                .observed
                .summary(function)
                .map_or(Bottom, |summary| summary.defined_result),
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.defined_expression(value),
            ExprKind::Conditional { yes, no, .. } => {
                let mut value = self.defined_expression(yes);
                value.join(self.defined_expression(no), None);
                value
            }
            _ => Top,
        }
    }
}
