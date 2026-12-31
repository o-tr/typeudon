//! Current-read length facts are separate from scalar snapshots and allocation bounds.
use super::*;

/// The longest array the compiler supports, the largest documented maximum of `System.Array`.
/// A longer array is not supported: this is a limit of the compiler, not a guarantee of the
/// runtime, which allocates longer arrays. Why assume it: without a limit no cursor below a
/// length can step in Int32, and such an array takes 2 GiB or more. The length of a string has
/// the same bound in a relation; a .NET string is far shorter.
pub const LONGEST_ARRAY: u32 = 0x7FFF_FFC7;
use crate::effects::{ChangeKind, NamedChange};

pub(super) use crate::effects::Reference;
impl Reference {
    pub(crate) fn array(value: &Expr) -> Option<Self> {
        match &value.kind {
            ExprKind::Local(id) => Some(Self::Local(*id)),
            ExprKind::Module(id) => Some(Self::Module(*id)),
            ExprKind::This => Some(Self::This),
            ExprKind::Get {
                target: FieldTarget::Behavior(id),
                receiver: None,
            } => Some(Self::Behavior(*id)),
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => {
                let root = match receiver {
                    Some(value) => Self::array(value)?,
                    None => Self::This,
                };
                Some(Self::Field(Box::new(root), *shape, *field))
            }
            _ => None,
        }
    }
    /// The array an access names, rows of an array of arrays included (`grid[i]` for a local
    /// `i`). Why separate from `array`: the interval maps of lengths and elements keep no row.
    pub(super) fn operand(value: &Expr) -> Option<Self> {
        match &value.kind {
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => match index.kind {
                ExprKind::Local(row) => Some(Self::Row(Box::new(Self::operand(array)?), row)),
                _ => None,
            },
            _ => Self::array(value),
        }
    }
    /// The length of a row or of the array `length` reads, for a relation.
    pub(super) fn length_operand(value: &Expr) -> Option<Self> {
        let ExprKind::Get {
            target: FieldTarget::ArrayLength | FieldTarget::StringLength,
            receiver: Some(array),
        } = &value.kind
        else {
            return None;
        };
        Self::operand(array)
    }
    pub(super) fn length(value: &Expr) -> Option<Self> {
        let ExprKind::Get {
            target: FieldTarget::ArrayLength | FieldTarget::StringLength,
            receiver: Some(array),
        } = &value.kind
        else {
            return None;
        };
        Self::array(array)
    }
    pub(super) fn uses_binding(&self, id: BindingId) -> bool {
        match self {
            Self::Local(binding) | Self::Module(binding) => *binding == id,
            Self::Field(root, ..) => root.uses_binding(id),
            Self::Row(root, row) => *row == id || root.uses_binding(id),
            Self::This | Self::Behavior(_) | Self::Entry(_) => false,
        }
    }
    /// Whether the path passes through `field` of `shape`, so a store to that field of any object
    /// may change what the path reads.
    pub(super) fn through_field(&self, shape: ShapeId, field: FieldId) -> bool {
        match self {
            Self::Field(root, s, f) => {
                (*s, *f) == (shape, field) || root.through_field(shape, field)
            }
            Self::Row(root, _) => root.through_field(shape, field),
            _ => false,
        }
    }
}

/// The bounded length interval a slice or concat copy started with, held until the store that
/// made it has dropped the target's earlier facts.
pub(super) struct CopyRange {
    pub(super) target: Reference,
    pub(super) least: Option<i64>,
    pub(super) most: Option<i64>,
}

/// The length interval a copy started with, intersected by its later `length`
/// reads. Relations remain the owner of what the value equals; this stores the same copy bounds
/// where the existing length read intersects them.
pub(super) fn record_copy_range(copy: CopyRange, state: &mut State) {
    if copy.least.is_none() && copy.most.is_none() {
        return;
    }
    let min = copy.least.unwrap_or(0);
    let max = copy.most.unwrap_or(i64::from(i32::MAX));
    if min <= max {
        state.lengths_mut().insert(
            copy.target,
            Range {
                kind: IntegerKind::Number,
                min,
                max,
            },
        );
    }
}

pub(super) fn read(expression: &Expr, base: Range, state: &mut State) -> Range {
    let Some(reference) = Reference::length(expression) else {
        return base;
    };
    let range = state
        .lengths()
        .get(&reference)
        .and_then(|old| {
            Range::new(
                i128::from(old.min.max(base.min)),
                i128::from(old.max.min(base.max)),
            )
        })
        .unwrap_or(base);
    state.lengths_mut().insert(reference, range);
    range
}
pub(super) fn narrow(left: &Expr, operator: BinaryOperator, right: Range, state: &mut State) {
    let Some(reference) = Reference::length(left) else {
        return;
    };
    let Some(old) = state
        .lengths()
        .get(&reference)
        .copied()
        .filter(|old| old.kind == right.kind)
    else {
        return;
    };
    match old.restrict(operator, right) {
        Some(range) => {
            state.lengths_mut().insert(reference, range);
        }
        None => state.live = false,
    }
}
/// The array whose length the node behind `change` may change.
pub(super) fn resized(change: Option<NamedChange<'_>>) -> Option<Reference> {
    let change = change?;
    match change.kind {
        ChangeKind::Store | ChangeKind::Length => Reference::array(change.array),
        ChangeKind::Elements => None,
    }
}
/// The receiver and the arguments of a call.
pub(crate) fn call_operands(call: &Expr) -> (Option<&Expr>, &[Expr]) {
    let ExprKind::Call {
        receiver,
        arguments,
        ..
    } = &call.kind
    else {
        unreachable!("only a call enters or asks the host");
    };
    (receiver.as_deref(), arguments)
}
