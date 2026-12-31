use super::*;
use hir::visit::{self, Visit};

/// Promise cells have identity but are not user-mutable. A pending cell is settled by the
/// scheduler and its waiter registration is atomic with its pending-state check.
pub(super) fn promise_parameter(parameter: &Parameter) -> bool {
    parameter.ty == ValueType::builtin(BuiltinKind::Promise)
        && matches!(parameter.initialization, ParameterInit::Required)
}

/// A cell may be shared between jobs. Its scalar fulfillment is safe to copy, but an array
/// fulfillment exposes mutable shared state. Until the result has an ownership proof, do not
/// expose aggregate fulfillments in the call closure of a newly admitted Promise parameter.
fn validate_promise_inputs(
    program: &Program,
    facts: &ProgramFacts<'_>,
    roots: HashSet<FunctionId>,
) -> Result<()> {
    #[derive(Default)]
    struct Aggregate(bool);
    impl Visit for Aggregate {
        fn expr(&mut self, expr: &Expr) {
            match &expr.kind {
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseCellValue(ty, _)),
                    ..
                } => {
                    self.0 |= !matches!(ty.payload, None | Some(PayloadKind::Scalar(_)));
                }
                ExprKind::PromiseThen {
                    fulfilled: Some(handler),
                    ..
                } => {
                    self.0 |= handler.parameters.iter().any(|parameter| {
                        !matches!(
                            parameter.declared.payload,
                            None | Some(PayloadKind::Scalar(_))
                        )
                    });
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut scan = Aggregate::default();
    for id in facts.call_graph.reachable_from(roots) {
        visit::function(&mut scan, &program.functions[&id]);
    }
    if !(!scan.0) {
        return Err(crate::refusals::reject(
            crate::refusals::RuleId::AsyncBudgetPromiseArgumentsRequireScalarFulfillment,
            format_args!("async budget Promise arguments require scalar fulfillment values"),
        ));
    };
    Ok(())
}

/// Refuse the parameters a sliced async function cannot take. A reference must be one that only
/// this invocation reaches while it is paused.
pub(super) fn validate(
    program: &Program,
    facts: &ProgramFacts<'_>,
    answer: &async_budget_safety::Answer,
) -> Result<()> {
    let mut promise_roots = HashSet::default();
    for function in program
        .functions
        .values()
        .filter(|f| f.is_async && facts.call_graph.entry_reachable(f.id))
    {
        for parameter in &function.parameters {
            if matches!(parameter.ty.payload, None | Some(PayloadKind::Scalar(_))) {
                continue;
            }
            if promise_parameter(parameter) {
                promise_roots.insert(function.id);
            } else if !(async_budget_safety::flat_reference(
                program,
                &answer.inputs.shapes,
                parameter,
            ) && answer.escape.private_binding(parameter.binding))
            {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::AsyncBudgetSlicingRequiresIsolatedScalarArguments,
                    format_args!("async budget slicing requires isolated scalar arguments"),
                ));
            }
        }
    }
    validate_promise_inputs(program, facts, promise_roots)
}
