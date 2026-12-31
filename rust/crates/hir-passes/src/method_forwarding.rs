//! The selected override may take fewer arguments than the declaration the
//! call was written against. Keep all the caller's evaluations, and forward
//! only the prefix the exact implementation accepts. Instance and static
//! receiver selection use the same layout and adapter owner.
use super::lower_views::{forwarded_prefix, forwarding_parameter, parameter_carrier};
use super::split_entries::Next;
use anyhow::{Result, anyhow, ensure};
use typeudon_hir::{HashMap, HashSet, *};

struct CallLayout {
    parameters: Vec<(ValueType, bool)>,
    fixed: bool,
    asynchronous: bool,
}

pub(super) struct CallLayouts(HashMap<FunctionId, CallLayout>);

impl CallLayouts {
    pub(super) fn of(
        program: &Program,
        functions: impl Iterator<Item = FunctionId>,
        rest_parameters: &HashSet<FunctionId>,
    ) -> Self {
        Self(
            functions
                .filter_map(|id| {
                    let function = program.functions.get(&id)?;
                    Some((
                        id,
                        CallLayout {
                            parameters: function.parameters.iter().map(parameter_carrier).collect(),
                            fixed: !rest_parameters.contains(&id),
                            asynchronous: function.is_async,
                        },
                    ))
                })
                .collect(),
        )
    }
}

#[derive(Clone, Copy)]
pub(super) struct Selection {
    pub class: ShapeId,
    pub declared: FunctionId,
    pub resolved: FunctionId,
    pub target: FunctionId,
    pub count: usize,
}

struct Forwarder {
    id: FunctionId,
    target: FunctionId,
    class: ShapeId,
    arguments: Vec<ValueType>,
}

#[derive(Default)]
pub(super) struct Forwarders {
    ids: HashMap<(ShapeId, FunctionId, FunctionId), FunctionId>,
    pending: Vec<Forwarder>,
}

impl Forwarders {
    /// Never drop an argument expression from its authored call. When the
    /// selected implementation needs an adapter, its layout must be exact.
    pub(super) fn select(
        &mut self,
        next: &mut Next,
        selection: Selection,
        layouts: &CallLayouts,
    ) -> Result<FunctionId> {
        let Selection {
            class,
            declared,
            resolved,
            target,
            count,
        } = selection;
        let (Some(source), Some(actual)) = (layouts.0.get(&declared), layouts.0.get(&resolved))
        else {
            return Ok(target);
        };
        if count <= actual.parameters.len() {
            return Ok(target);
        }
        // A rest-packing change or raw Promise forwarding needs its own
        // contract. Never send surplus arguments to an incompatible frame.
        let unsupported = || {
            Unsupported::reject(
                "the selected method override changes the argument layout beyond supported fixed synchronous forwarding",
            )
        };
        if count > source.parameters.len()
            || !source.fixed
            || !actual.fixed
            || source.asynchronous
            || actual.asynchronous
        {
            return Err(unsupported());
        }
        let key = (class, declared, target);
        if let Some(&id) = self.ids.get(&key) {
            return Ok(id);
        }
        let arguments: Vec<_> = source
            .parameters
            .iter()
            .map(|&(ty, required)| ValueType {
                undefined: ty.undefined || !required,
                ..ty
            })
            .collect();
        if forwarded_prefix(actual.parameters.iter().copied(), &arguments).is_none() {
            return Err(unsupported());
        }
        let id = next.reserve_function()?;
        self.ids.insert(key, id);
        self.pending.push(Forwarder {
            id,
            target,
            class,
            arguments,
        });
        Ok(id)
    }

    /// The concrete selected target (including a receiver-specific copy)
    /// has now been materialized. Its callable kind determines the receiver.
    pub(super) fn materialize(&mut self, program: &mut Program, next: &mut Next) -> Result<()> {
        for forwarder in std::mem::take(&mut self.pending) {
            let method = program
                .functions
                .get(&forwarder.target)
                .ok_or_else(|| anyhow!("method forwarding target missing"))?;
            let count = forwarded_prefix(
                method.parameters.iter().map(parameter_carrier),
                &forwarder.arguments,
            )
            .ok_or_else(|| anyhow!("method forwarding carrier mismatch"))?;
            let kind = method.kind;
            let shape = method.object_shape;
            ensure!(
                !method.is_async
                    && match kind {
                        CallableKind::ObjectMethod => shape == Some(forwarder.class),
                        CallableKind::StaticMethod => shape.is_none(),
                        _ => false,
                    },
                "method forwarding receiver mismatch"
            );
            let return_kind = method.return_kind;
            let never = method.never;
            let parameters = forwarder
                .arguments
                .iter()
                .enumerate()
                .map(|(index, ty)| {
                    Ok(forwarding_parameter(
                        BindingId(next.binding_id()?),
                        *ty,
                        format!("argument{index}"),
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            let arguments = parameters
                .iter()
                .take(count)
                .map(|parameter| next.local(parameter.binding))
                .collect::<Result<Vec<_>>>()?;
            let receiver = if kind == CallableKind::ObjectMethod {
                Some(Box::new(next.expr(ExprKind::This)?))
            } else {
                None
            };
            let call = next.expr(ExprKind::Call {
                target: CallTarget::Project {
                    function: forwarder.target,
                    kind,
                    shape,
                },
                receiver,
                arguments,
            })?;
            let statement = next.stmt(match return_kind {
                ReturnKind::Void => StmtKind::Eval(call),
                ReturnKind::Value(_) => StmtKind::Return(Some(call)),
            })?;
            program.functions.insert(
                forwarder.id,
                Function {
                    id: forwarder.id,
                    is_async: false,
                    kind,
                    parameters,
                    return_kind,
                    body: Block {
                        bindings: Vec::new(),
                        statements: vec![statement],
                    },
                    object_shape: shape,
                    object_fields: None,
                    default_locals: Vec::new(),
                    never,
                },
            );
        }
        Ok(())
    }
}
