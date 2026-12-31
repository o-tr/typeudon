//! Current receiver refinements are distinct from closed-world field invariants.
use super::*;
pub(super) fn key(target: FieldTarget, receiver: Option<&Expr>) -> Option<lengths::Reference> {
    let FieldTarget::Object { shape, field } = target else {
        return None;
    };
    let root = match receiver {
        Some(receiver) => lengths::Reference::array(receiver)?,
        None => lengths::Reference::This,
    };
    Some(lengths::Reference::Field(Box::new(root), shape, field))
}
impl Walk<'_> {
    pub(super) fn field_value(
        &self,
        target: FieldTarget,
        receiver: Option<&Expr>,
        state: &mut State,
    ) -> Option<Range> {
        let FieldTarget::Object { shape, field } = target else {
            return None;
        };
        let reference = key(target, receiver);
        // Independent successful-read observations may constrain the current
        // initialized field without assuming a closed-world field invariant.
        if let Some(value) = reference
            .as_ref()
            .and_then(|key| state.fields().get(key))
            .copied()
        {
            return Some(value);
        }
        // Inside a constructor only a store the walk itself made is known: the closed-world
        // invariant does not hold of an object still being initialized.
        if !self.ready_object_reads {
            return None;
        }
        let base = *self.observed.field(&(shape, field))?;
        let Some(key) = reference else {
            return Some(base);
        };
        let value = base;
        state.fields_mut().insert(key, value);
        Some(value)
    }
}
/// Whether the field the reference ends in is declared `bigint`.
pub(super) fn declares_bigint(
    reference: &lengths::Reference,
    bigints: &HashSet<(ShapeId, FieldId)>,
) -> bool {
    matches!(reference, lengths::Reference::Field(_, shape, field)
        if bigints.contains(&(*shape, *field)))
}
pub(super) fn narrow(
    left: &Expr,
    operator: BinaryOperator,
    right: Range,
    bigints: &HashSet<(ShapeId, FieldId)>,
    state: &mut State,
) {
    let ExprKind::Get { target, receiver } = &left.kind else {
        return;
    };
    let Some(key) = key(*target, receiver.as_deref()) else {
        return;
    };
    let bigint = declares_bigint(&key, bigints);
    let held = state.fields().value(&key);
    // Why a number field only with both ends: nothing shows one without them to be whole.
    if !bigint && held.is_none_or(|held| held.closed().is_none_or(|old| old.kind != right.kind)) {
        return;
    }
    match narrow_bounds(held, bigint, operator, right) {
        Narrowed::Unreachable => state.live = false,
        Narrowed::To(value) => state.fields_mut().set_value(key, value),
        Narrowed::Unchanged => {}
    }
}
