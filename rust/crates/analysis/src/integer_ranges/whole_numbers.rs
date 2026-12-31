//! A Number that `Number.isInteger` has shown to be whole. Until a guard bounds it on both sides,
//! the state holds it with an open end (`Bounds`).
use super::lengths::Reference;
use super::relations::{Form, Term};
use super::*;

/// The range of `Number.isSafeInteger(x)` holding: both ends at once.
use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as SAFE;

/// `array.indexOf(x)` and `lastIndexOf`: `-1` or the index of an element, so a whole number below
/// the largest length. The relation with the length of this array is `relate_found_index`.
pub(super) fn found_index() -> Range {
    Range {
        kind: IntegerKind::Number,
        min: -1,
        max: i64::from(i32::MAX) - 1,
    }
}

/// The predicate and the local of a test such as `Number.isInteger(local)`.
fn predicate_of_local(test: &Expr) -> Option<(NumberPredicate, BindingId)> {
    let ExprKind::Call {
        target: CallTarget::Host(HostCall::NumberPredicate(predicate)),
        arguments,
        ..
    } = &test.kind
    else {
        return None;
    };
    let [argument] = arguments.as_slice() else {
        return None;
    };
    let ExprKind::Local(local) = argument.kind else {
        return None;
    };
    Some((*predicate, local))
}

/// `Number.isInteger(local)` or `isSafeInteger(local)` held. Why a local with no range only: one
/// that has a range is whole already.
pub(super) fn narrow_predicate(test: &Expr, yes: &mut State) {
    let Some((predicate, local)) = predicate_of_local(test) else {
        return;
    };
    if !yes.live || yes.values().contains_key(&local) {
        return;
    }
    match predicate {
        NumberPredicate::Integer => {
            if yes.values().value(&local).is_none() {
                yes.values_mut()
                    .set_value(local, Bounds::open(IntegerKind::Number));
            }
        }
        NumberPredicate::SafeInteger => {
            yes.values_mut().insert(
                local,
                Range {
                    kind: IntegerKind::Number,
                    min: -SAFE,
                    max: SAFE,
                },
            );
        }
        NumberPredicate::Nan | NumberPredicate::Finite => {}
    }
}

/// What `Number.isInteger`, `isSafeInteger`, `isFinite` or `isNaN` answers for a local whose
/// range is closed: it is a whole Number between the two ends, as a comparison already takes it.
pub(super) fn decided(test: &Expr, state: &State) -> Option<bool> {
    let (predicate, local) = predicate_of_local(test)?;
    let range = state.values().value(&local)?.closed().copied()?;
    // Why not BigInt: every one of them answers `false` for a BigInt, `isNaN` included.
    if range.kind == IntegerKind::BigInt {
        return None;
    }
    match predicate {
        NumberPredicate::Integer | NumberPredicate::Finite => Some(true),
        NumberPredicate::Nan => Some(false),
        NumberPredicate::SafeInteger => (range.min >= -SAFE && range.max <= SAFE).then_some(true),
    }
}

/// The term of a read of a whole local that has no range yet, so that the comparison which bounds
/// its second side is still recorded as a relation.
pub(super) fn term(expr: &Expr, state: &State, kind: &mut Option<IntegerKind>) -> Option<Form> {
    let ExprKind::Local(local) = expr.kind else {
        return None;
    };
    if !state
        .values()
        .value(&local)
        .is_some_and(|value| value.closed().is_none() && value.kind() == IntegerKind::Number)
        || *kind.get_or_insert(IntegerKind::Number) != IntegerKind::Number
    {
        return None;
    }
    Some(Form::term(Term::Value(Reference::Local(local))))
}
