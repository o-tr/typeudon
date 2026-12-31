//! Correlate the two physical writes of an authored, checked record deletion.
use super::{FieldKey, Index, Repeated};
use crate::*;

/// A checked own-property deletion whose captured receiver and two writes remain together.
/// The existing payload write is still indexed as a normal field invalidation. The second
/// write is summarised as a write of the same field. Neither implies the other.
pub struct OwnedRecordDelete<'p> {
    pub field: FieldKey,
    pub payload: &'p Expr,
    pub receiver: BindingId,
    /// The exact operand evaluated once to initialize the captured receiver. This identifies
    /// the operand, not its allocation; consumers must follow its value in their own flow.
    pub captured_value: &'p Expr,
    pub(super) presence: &'p Expr,
}

impl<'p> OwnedRecordDelete<'p> {
    /// The authenticated presence write of the deletion pair.
    pub fn presence(&self) -> &'p Expr {
        self.presence
    }

    pub(super) fn of(block: &'p Block) -> Option<Self> {
        let [binding] = block.bindings.as_slice() else {
            return None;
        };
        let [capture, clear, presence] = block.statements.as_slice() else {
            return None;
        };
        let StmtKind::Declare(declarations) = &capture.kind else {
            return None;
        };
        let [declaration] = declarations.as_slice() else {
            return None;
        };
        if binding.id != declaration.binding.id || binding.mutable || declaration.binding.mutable {
            return None;
        }
        let (presence, flagged, present_on, flag) = write(presence)?;
        let FieldTarget::ObjectPresence {
            shape,
            field,
            effect: PropertyPresenceEffect::CheckedRecordDelete,
        } = flagged
        else {
            return None;
        };
        if !matches!(flag, Literal::Boolean(false))
            || binding.declared != ValueType::object(shape)
            || declaration.binding.declared != binding.declared
        {
            return None;
        }
        let (payload, cleared, clear_on, value) = write(clear)?;
        if cleared != (FieldTarget::Object { shape, field })
            || clear_on != binding.id
            || present_on != binding.id
            || !matches!(value, Literal::Undefined)
        {
            return None;
        }
        Some(Self {
            field: FieldKey::Object(shape, field),
            receiver: binding.id,
            captured_value: &declaration.initializer,
            payload,
            presence,
        })
    }
}

fn write(stmt: &Stmt) -> Option<(&Expr, FieldTarget, BindingId, &Literal)> {
    let StmtKind::Eval(expr) = &stmt.kind else {
        return None;
    };
    let ExprKind::Assign {
        operator: AssignmentOperator::Assign,
        target: Place::Field {
            target,
            receiver: Some(receiver),
        },
        value,
    } = &expr.kind
    else {
        return None;
    };
    let ExprKind::Local(binding) = receiver.kind else {
        return None;
    };
    let ExprKind::Literal(literal) = &value.kind else {
        return None;
    };
    Some((expr, *target, binding, literal))
}

impl<'p> Index<'p> {
    /// Keep these exact receiver snapshots explicit when forwarding ordinary
    /// aliases. Both writes of a checked deletion must still use the one
    /// captured binding when later consumers authenticate the operation.
    pub fn checked_record_delete_captures(&self) -> impl Iterator<Item = BindingId> + '_ {
        self.record_deletes.values().filter_map(|receipt| {
            self.owned_record_delete(receipt.presence)
                .map(|delete| delete.receiver)
        })
    }

    /// Authenticate the marked presence write in this exact indexed program. An ID from
    /// another node or a copied expression is not a receipt.
    pub fn owned_record_delete(&self, presence: &Expr) -> Option<&OwnedRecordDelete<'p>> {
        let receipt = self.record_deletes.get(&presence.id)?;
        (std::ptr::eq(presence, receipt.presence)
            && !self.repeated().iter().any(|repeated| match repeated {
                Repeated::Expr(id) => {
                    *id == presence.id
                        || *id == receipt.payload.id
                        || *id == receipt.captured_value.id
                }
                Repeated::Binding(id) => *id == receipt.receiver,
                Repeated::Stmt(_) => false,
            }))
        .then_some(receipt)
    }
}
