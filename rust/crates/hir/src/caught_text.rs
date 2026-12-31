//! Whether a program makes a conversion that calls the general Number printer however the analyses
//! turn out, so the driver asks for the printer once the program is lowered.
//!
//! Why a scan and not the backend's refusal: the backend reaches its refusal only after the range,
//! array and call analyses, on an attempt that is then discarded. The scan also counts a
//! conversion that code emission never reaches, which only links a printer nothing calls.
use crate::visit::{self, Visit};
use crate::{BinaryOperator, CallTarget, Expr, ExprKind, HostCall, Program};

fn any_expression(program: &Program, found: fn(&Expr) -> bool) -> bool {
    struct Scan(fn(&Expr) -> bool, bool);
    impl Visit for Scan {
        fn expr(&mut self, expr: &Expr) {
            if self.1 {
                return;
            }
            self.1 = (self.0)(expr);
            visit::walk_expr(self, expr);
        }
    }
    let mut scan = Scan(found, false);
    visit::program(&mut scan, program);
    scan.1
}

/// Whether `program` has a template substitution or a `+` operand that is a caught value. Why
/// these two forms: a caught value has no static type, so its conversion reaches the printer
/// whatever the analyses proved.
pub fn converts_caught_value(program: &Program) -> bool {
    any_expression(program, |expr| match &expr.kind {
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ReasonPacketText),
            ..
        } => true,
        ExprKind::Template { expressions, .. } => expressions
            .iter()
            .any(|part| matches!(part.kind, ExprKind::Caught(_))),
        ExprKind::Binary {
            operator: BinaryOperator::Addition,
            left,
            right,
        } => matches!(left.kind, ExprKind::Caught(_)) != matches!(right.kind, ExprKind::Caught(_)),
        _ => false,
    })
}
