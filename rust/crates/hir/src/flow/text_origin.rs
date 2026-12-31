use crate::{BindingId, Expr, ExprKind, NumberTextUsage};

/// Written inputs that may prove a scalar text value, not a claim about its
/// range, type, presence or the storage reached by a local read.
pub enum TextOrigin<'a> {
    Number(&'a Expr),
    Local(BindingId),
    Other,
}

/// A shared projection of the immutable HIR expression; the proof consumer must
/// still authenticate the Number operand or the local's actual initializer.
pub fn text_origin(expression: &Expr) -> TextOrigin<'_> {
    match &expression.kind {
        ExprKind::NumberText {
            value,
            usage: NumberTextUsage::Value,
            ..
        } => TextOrigin::Number(value),
        ExprKind::Local(binding) => TextOrigin::Local(*binding),
        ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::MixedNarrow { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Literal(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Conditional { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Call { .. }
        | ExprKind::New { .. }
        | ExprKind::Get { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => TextOrigin::Other,
    }
}
