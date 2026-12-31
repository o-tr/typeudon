//! A late authenticated entry carrier can expose a Number even when the
//! authored read was unknown. Materialize the ordinary NumberText operation
//! only where the actual HIR already consumes text, without changing the
//! source operand receipt or bypassing the printer's checked contract.
use super::split_entries::Next;
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::*;

pub(super) struct NumberTextEntry<'a> {
    binding: BindingId,
    checked: &'a HashMap<ExprId, ValueType>,
    next: &'a mut Next,
}

impl<'a> NumberTextEntry<'a> {
    pub(super) fn new(
        binding: BindingId,
        storage: ValueType,
        checked: &'a HashMap<ExprId, ValueType>,
        next: &'a mut Next,
    ) -> Option<Self> {
        // Mixed carriers have their own common text dispatch; absence on an
        // ordinary Number is handled by the existing NumberText operation.
        (storage.payload == Some(PayloadKind::Scalar(ScalarKind::Number))).then_some(Self {
            binding,
            checked,
            next,
        })
    }

    fn text(&mut self, operand: &mut Expr, usage: NumberTextUsage) {
        if operand.direct_local() != Some(self.binding) {
            return;
        }
        let origin = operand.origin;
        let id = self.next.expression().expect("expression identity");
        let value = std::mem::replace(
            operand,
            Expr {
                id,
                origin,
                kind: ExprKind::Literal(Literal::Undefined),
            },
        );
        operand.kind = ExprKind::NumberText {
            value: Box::new(value),
            present: false,
            usage,
        };
    }

    fn checked_string(&self, operand: &Expr) -> bool {
        typeudon_hir::flow::checked_expression_carrier(operand, self.checked)
            == Some(ValueType::plain(ScalarKind::String))
    }
}

impl VisitMut for NumberTextEntry<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Template { expressions, .. } => {
                for value in expressions {
                    self.text(value, NumberTextUsage::Value);
                }
            }
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } => {
                // The existing addition usage leaves both original operands
                // to the numeric/text decision and preserves their order.
                if self.checked_string(right) {
                    self.text(left, NumberTextUsage::AdditionOperand);
                }
                if self.checked_string(left) {
                    self.text(right, NumberTextUsage::AdditionOperand);
                }
            }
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
            | ExprKind::Local(_)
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
            | ExprKind::Array { .. } => {}
        }
        visit_mut::walk_expr(self, expr);
    }
}
