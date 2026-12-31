//! The header readers of a counted loop (counter, limit, step), shared by the extent and range
//! analyses and by `LoopSummary`.
use crate::effects::reads_only;
use crate::hir::literals::nonnegative_int32_value;
use crate::hir::*;
use crate::integer_range::Range;
use crate::loop_summary::Literals;
use typeudon_hir::write::Operand;

/// No immutable local is known to hold an integer.
fn no_literals(_: BindingId) -> Option<i64> {
    None
}

pub fn counted_counter<'a>(test: &'a Expr, update: &Expr) -> Option<(BindingId, &'a Expr)> {
    let (counter, limit, inclusive) = counted_bound(test, update)?;
    (!inclusive).then_some((counter, limit))
}

/// The counter and limit of `counter < limit` or, with the flag set, `counter <= limit`, over a
/// unit increment. Why apart from `counted_counter`: its other users read the limit as exclusive.
pub fn counted_bound<'a>(test: &'a Expr, update: &Expr) -> Option<(BindingId, &'a Expr, bool)> {
    counted_bound_with(test, update, &no_literals)
}

/// `counted_bound` reading a step that names an immutable integer local as that integer.
pub fn counted_bound_with<'a>(
    test: &'a Expr,
    update: &Expr,
    literals: &Literals,
) -> Option<(BindingId, &'a Expr, bool)> {
    let (counter, limit, inclusive, step) = stepped_bound_with(test, update, literals)?;
    (step == 1).then_some((counter, limit, inclusive))
}

/// The same over an increment by a positive integer literal, with that step.
fn stepped_bound<'a>(test: &'a Expr, update: &Expr) -> Option<(BindingId, &'a Expr, bool, i64)> {
    stepped_bound_with(test, update, &no_literals)
}

fn stepped_bound_with<'a>(
    test: &'a Expr,
    update: &Expr,
    literals: &Literals,
) -> Option<(BindingId, &'a Expr, bool, i64)> {
    let (counter, step) = increment_with(update, literals)?;
    if step < 1 {
        return None;
    }
    let (limit, inclusive) = ascending_test(test, counter)?;
    Some((counter, limit, inclusive, step))
}

/// `stepped_bound` of the first conjunct of an `&&` chain that bounds the counter. The body runs
/// only where every conjunct held, so the counter stays below that limit while it does; the chain
/// may leave the loop earlier, which is why this is not `stepped_bound`: a caller that needs the
/// loop to run until the counter reaches the limit (a table sink, an exit value) must not use it.
pub fn conjunct_stepped_bound<'a>(
    test: &'a Expr,
    update: &Expr,
) -> Option<(BindingId, &'a Expr, bool, i64)> {
    flow::find_conjunct(test, &|clause| stepped_bound(clause, update), &reads_only)
}

/// Whether evaluating `expr` writes nothing and cannot enter other code. A sibling conjunct
/// that writes the counter or the measured array (directly or through another call) could
/// change what the bound conjunct measured before the body runs.
/// `counter < limit` or `counter <= limit`, or the same with the operands swapped (`limit > counter`,
/// `limit >= counter`): the limit and whether it is inclusive.
pub fn ascending_test(test: &Expr, counter: BindingId) -> Option<(&Expr, bool)> {
    let (relation, limit) = compared(test, counter)?;
    match relation {
        Relation::Less => Some((limit, false)),
        Relation::LessEqual => Some((limit, true)),
        _ => None,
    }
}

pub use crate::hir::flow::OrderedRelation as Relation;

/// The other operand of an ordering test of `counter` and how the counter relates to it. A test
/// with the counter on the right reads the same after swapping, provided the other operand is
/// effect free: evaluation then reads the counter after it instead of before, and an operand that
/// writes the counter would change what the test sees.
pub fn compared(test: &Expr, counter: BindingId) -> Option<(Relation, &Expr)> {
    let compared = flow::ordered_comparison(test, counter)?;
    if compared.local_side == flow::LocalSide::Right && !reads_only(compared.other) {
        return None;
    }
    Some((compared.relation, compared.other))
}

/// The counter, its step expression, the limit and whether it is inclusive, for
/// `counter < limit` or `<=` over `counter += step` or `counter = counter + step`.
pub fn expression_stepped_bound<'a>(
    test: &'a Expr,
    update: &'a Expr,
) -> Option<(BindingId, &'a Expr, &'a Expr, bool)> {
    let write = update.write()?;
    let Place::Local(counter) = write.target else {
        return None;
    };
    let step = write.added()?;
    let (limit, inclusive) = ascending_test(test, *counter)?;
    Some((*counter, step, limit, inclusive))
}

/// The other operand of `counter !== other` or `other !== counter`. Why no effect-free condition
/// here, unlike `compared`: equality is symmetric, but the swapped spelling evaluates the other
/// operand first, so a caller that needs the counter read unchanged across the test must check
/// `reads_only` (or an equivalent write proof) itself.
pub fn unequal_counter(test: &Expr, counter: BindingId) -> Option<&Expr> {
    let (left, right) = test.binary_operands(BinaryOperator::StrictInequality)?;
    if left.direct_local() == Some(counter) {
        Some(right)
    } else if right.direct_local() == Some(counter) {
        Some(left)
    } else {
        None
    }
}

/// Whether a unit-step loop from `start` that exits on `counter !== limit` takes exactly the values
/// of the exclusive `counter < limit`: both are non-negative Int32 literals and the limit is not
/// below the start, so the counter reaches the limit and never passes it.
pub fn unequal_reaches_limit(start: &Expr, limit: &Expr) -> bool {
    let integer = |expr: &Expr| match expr.kind {
        ExprKind::Literal(Literal::Number(n)) => nonnegative_int32_value(n).map(f64::from),
        _ => None,
    };
    matches!((integer(start), integer(limit)), (Some(start), Some(limit)) if start <= limit)
}

pub fn increment(expr: &Expr) -> Option<(BindingId, i64)> {
    increment_with(expr, &no_literals)
}

/// `increment`, where a step that names an immutable local holding an integer literal steps as
/// that literal does.
pub fn increment_with(expr: &Expr, literals: &Literals) -> Option<(BindingId, i64)> {
    let (id, step) = local_step_with(expr, literals)?;
    Some((id, step?))
}

/// Classifies every explicit direct-local write using the canonical HIR write reading. The
/// outer option distinguishes no local write from a local write whose step is unknown (including
/// replacement, logical assignment and other operators). A consumer that accumulates facts
/// over every write can invalidate a previous step on the latter instead of silently skipping it.
pub(crate) fn local_step(expr: &Expr) -> Option<(BindingId, Option<i64>)> {
    local_step_with(expr, &no_literals)
}

fn local_step_with(expr: &Expr, literals: &Literals) -> Option<(BindingId, Option<i64>)> {
    let amount = |value: &Expr| match value.kind {
        ExprKind::Literal(Literal::Number(n)) => Some(Range::number(n)?.min),
        ExprKind::Local(id) => literals(id),
        _ => None,
    };
    let write = expr.write()?;
    let id = write.target.direct_local()?;
    let step = write.combined().and_then(|(operator, operand)| {
        let step = match operand {
            Operand::One => 1,
            Operand::Value(value) => amount(value)?,
        };
        match operator {
            BinaryOperator::Addition => Some(step),
            BinaryOperator::Subtraction => step.checked_neg(),
            _ => None,
        }
    });
    Some((id, step))
}

/// Whether a conjunct orders the counter towards its exit, with the counter
/// on either side. The settled range walk, not strictness, bounds the greatest
/// admitted body value and checks each exact continuing update.
pub(crate) fn directionally_bounds(test: &Expr, counter: BindingId, step: i64) -> bool {
    flow::find_conjunct(
        test,
        &|clause| {
            let order = flow::written_ordering(clause)?;
            let bound = if step > 0 { order.lower } else { order.upper };
            (bound.direct_local() == Some(counter)).then_some(())
        },
        &|_| true,
    )
    .is_some()
}
