use crate::*;

/// A direct HIR call that the project async ABI can start.
pub type AsyncProjectCall<'e> = (CallTarget, FunctionId, Option<&'e Expr>, &'e [Expr]);

pub fn direct_async_project_call<'e>(
    program: &Program,
    expression: &'e Expr,
) -> Option<AsyncProjectCall<'e>> {
    let ExprKind::Call {
        target: target @ CallTarget::Project { function, .. },
        receiver,
        arguments,
    } = &expression.kind
    else {
        return None;
    };
    program.functions.get(function)?.is_async.then_some((
        *target,
        *function,
        receiver.as_deref(),
        arguments.as_slice(),
    ))
}

/// Whether evaluating this expression necessarily invokes a settlement of this exact cell, if it
/// completes normally. In particular a nested independently allocated executor proves nothing
/// about its enclosing executor.
pub fn settles_cell(expr: &Expr, cell: BindingId) -> bool {
    match &expr.kind {
        ExprKind::Call {
            target, receiver, ..
        } => match target {
            CallTarget::Host(HostCall::PromiseExecutorSettle { .. }) => {
                receiver.as_deref().and_then(Expr::direct_local) == Some(cell)
            }
            CallTarget::Host(_) | CallTarget::Project { .. } => false,
        },
        ExprKind::Conditional { test, yes, no } => {
            settles_cell(test, cell) || (settles_cell(yes, cell) && settles_cell(no, cell))
        }
        ExprKind::Logical { left, .. } => settles_cell(left, cell),
        // Why their operands are not searched: a settlement missed there leaves the cell taken as
        // one that may still be pending, which is always true to say.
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
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::New { .. }
        | ExprKind::Get { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => false,
    }
}
