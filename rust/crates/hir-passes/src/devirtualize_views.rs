//! Remove a view method dispatch only where the receiver's concrete layout is proved.
//! The generic helper remains for callers that need its dynamic branch or signature adapters.
use super::split_entries::Next;
use anyhow::Result;
use typeudon_hir::{
    visit_mut::{self, VisitMut},
    *,
};

struct Direct {
    target: FunctionId,
    shape: ShapeId,
    arity: usize,
}

struct Rewrite<F> {
    next: Next,
    targets: HashMap<(FunctionId, ShapeId), Direct>,
    shape: F,
    error: Option<anyhow::Error>,
}
impl<F: Fn(ExprId) -> Option<ShapeId>> VisitMut for Rewrite<F> {
    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        if let ExprKind::Call {
            target: target @ CallTarget::Project { .. },
            receiver,
            arguments,
        } = &mut expr.kind
        {
            let CallTarget::Project { function, .. } = *target else {
                unreachable!()
            };
            if let Some(shape) = (self.shape)(expr.id)
                && let Some(direct) = self.targets.get(&(function, shape))
                && receiver.is_none()
                && arguments.len() == direct.arity + 1
            {
                let id = match self.next.expression() {
                    Ok(id) => id,
                    Err(error) => {
                        self.error = Some(error);
                        return;
                    }
                };
                let value = arguments.remove(0);
                *receiver = Some(Box::new(Expr {
                    id,
                    origin: value.origin,
                    kind: ExprKind::ViewDowncast {
                        value: Box::new(value),
                        shape: direct.shape,
                    },
                }));
                *target = CallTarget::Project {
                    function: direct.target,
                    kind: CallableKind::ObjectMethod,
                    shape: Some(direct.shape),
                };
            }
        }
    }
}

/// The existing control-flow analysis establishes the unique receiver layout; the view
/// contracts establish the implementation identity. Only identical argument and result
/// carriers bypass the helper, so argument dropping, defaults, and covariant returns
/// continue to be handled by the original dispatch.
pub fn specialize(program: &mut Program, shape: impl Fn(ExprId) -> Option<ShapeId>) -> Result<()> {
    let mut targets = HashMap::default();
    for view in program.objects.views.values() {
        if view.implementations.is_empty() {
            continue;
        }
        for (member, contract) in &view.members {
            let ViewMember::Method {
                function,
                function_value: false,
                present: None,
                ..
            } = contract
            else {
                continue;
            };
            let helper = &program.functions[function];
            for (layout, implementation) in &view.implementations {
                let Some(ViewTarget::Method(target)) = implementation.get(member) else {
                    continue;
                };
                let method = &program.functions[target];
                if method.return_kind == helper.return_kind
                    && method.parameters.len() + 1 == helper.parameters.len()
                    && method
                        .parameters
                        .iter()
                        .zip(&helper.parameters[1..])
                        .all(|(a, b)| {
                            a.ty == b.ty
                                && matches!(a.initialization, ParameterInit::Required)
                                && matches!(b.initialization, ParameterInit::Required)
                        })
                {
                    targets.insert(
                        (*function, *layout),
                        Direct {
                            target: *target,
                            shape: *layout,
                            arity: method.parameters.len(),
                        },
                    );
                }
            }
        }
    }
    let mut visitor = Rewrite {
        next: Next::after(program),
        targets,
        shape,
        error: None,
    };
    visit_mut::program(&mut visitor, program);
    if let Some(error) = visitor.error {
        return Err(error);
    }
    Ok(())
}
