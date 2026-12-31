//! Admission of the rules that read the type of an operand: the type the source checker assigned
//! to it, recorded on the program (`Program::operand_types`, `Program::target_types`), or a fact of
//! the flow analysis that is keyed by the expression.
//!
//! Why a walk over every statement, branches included: see `admission_carriers`.
#![allow(clippy::disallowed_macros, clippy::disallowed_methods)]
use super::*;
use hir::visit::{self, Visit};

pub(super) fn check<'a>(program: &'a Program, facts: &'a ProgramFacts<'a>) -> Result<()> {
    let mut check = Check {
        program,
        facts,
        refusal: None,
    };
    visit::initializers(&mut check, program);
    for function in program.functions.values() {
        visit::function(&mut check, function);
    }
    check.refusal.map_or(Ok(()), Err)
}

struct Check<'a> {
    program: &'a Program,
    facts: &'a ProgramFacts<'a>,
    refusal: Option<anyhow::Error>,
}

impl Check<'_> {
    fn refuse(&mut self, error: anyhow::Error, origin: Origin) {
        self.refusal
            .get_or_insert_with(|| hir::in_construct(error, "expression", origin));
    }
    /// A caught value beside another operand of `+`: its type is not known when the program is
    /// compiled, so only the text it prints as can be joined to.
    fn caught_sum(&mut self, left: &Expr, right: &Expr, origin: Origin) {
        let other = match (&left.kind, &right.kind) {
            (ExprKind::Caught(_), ExprKind::Caught(_)) => return,
            (ExprKind::Caught(_), _) => right,
            (_, ExprKind::Caught(_)) => left,
            _ => return,
        };
        // Why a missing type refuses: a type with no representation is not a string.
        if self.program.operand_types.get(&other.id) != Some(&ValueType::plain(ScalarKind::String))
        {
            self.refuse(
                typeudon_hir::Unsupported::reject("a caught value can be added only to a string"),
                origin,
            );
        }
    }
    /// An Error member read or write whose receiver's pre-emission type is established:
    /// the emitter's check requires the present Error builtin. A caught receiver is handled by
    /// the emitter's packet path and is not checked here. A receiver whose refined type is not
    /// established stays with the emitter's live check (the expression-type residual).
    fn error_receiver(&mut self, receiver: &Expr, origin: Origin) {
        if matches!(receiver.kind, ExprKind::Caught(_)) {
            return;
        }
        let Some(ty) = self.facts.expr_types().semantic(receiver.id) else {
            return;
        };
        if let Err(error) = receivers::ErrorReceiver::require(ty) {
            self.refuse(error, origin);
        }
    }
    /// A compound assignment to a place of a Udon integer type that Udon cannot compute in.
    fn compound(&mut self, assignment: &Expr, operator: AssignmentOperator) {
        if operator == AssignmentOperator::Assign || operator.to_logical_operator().is_some() {
            return;
        }
        let Some(ty) = self.program.target_types.get(&assignment.id) else {
            return;
        };
        let reason = match ty.payload {
            Some(PayloadKind::Scalar(ScalarKind::UdonLong)) => {
                "UdonLong arithmetic compound assignments are unsupported"
            }
            Some(PayloadKind::Scalar(ScalarKind::UdonULong)) => {
                "UdonULong compound assignment is unsupported"
            }
            Some(PayloadKind::Scalar(ScalarKind::UdonUInt))
                if !matches!(
                    operator,
                    AssignmentOperator::BitwiseOR | AssignmentOperator::BitwiseAnd
                ) =>
            {
                "UdonUInt compound assignment only supports bitwise OR/AND"
            }
            Some(PayloadKind::Scalar(ScalarKind::UdonInt))
                if !matches!(
                    operator,
                    AssignmentOperator::BitwiseOR
                        | AssignmentOperator::BitwiseAnd
                        | AssignmentOperator::BitwiseXor
                ) =>
            {
                "UdonInt arithmetic compound assignments are unsupported"
            }
            _ => return,
        };
        self.refuse(typeudon_hir::Unsupported::reject(reason), assignment.origin);
    }
}

impl Visit for Check<'_> {
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } => self.caught_sum(left, right, expr.origin),
            ExprKind::Assign {
                operator, target, ..
            } => {
                self.compound(expr, *operator);
                if let Place::Field {
                    target: FieldTarget::Builtin(BuiltinMember::ErrorField(..)),
                    receiver: Some(receiver),
                } = target
                {
                    self.error_receiver(receiver, expr.origin);
                }
            }
            ExprKind::ViewUpcast {
                narrowing: true, ..
            } if !self.facts.local_presence.permits_projection(expr.id) => {
                self.refuse(
                    typeudon_hir::Unsupported::reject(
                        "view narrowing requires a control-flow certificate: the compiler does not prove that every path to this read leaves the value among the classes of the member TypeScript narrowed it to; assign the member's value to the variable on every path before the read",
                    ),
                    expr.origin,
                );
            }
            ExprKind::Get {
                target: FieldTarget::Builtin(_),
                receiver: Some(receiver),
            } => self.error_receiver(receiver, expr.origin),
            ExprKind::Update {
                target:
                    Place::Field {
                        target: FieldTarget::Builtin(BuiltinMember::ErrorField(..)),
                        receiver: Some(receiver),
                    },
                ..
            } => self.error_receiver(receiver, expr.origin),
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}
