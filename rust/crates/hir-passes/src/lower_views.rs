//! Materialize authenticated view members as ordinary direct-call HIR.
use super::split_entries::Next;
use anyhow::{Result, anyhow, bail, ensure};
use typeudon_hir::HashSet;
use typeudon_hir::*;

/// The identities the view helpers are given.
struct Ids {
    next: Next,
}
impl Ids {
    fn expr(&mut self, kind: ExprKind) -> Result<Expr> {
        Ok(Expr {
            id: self.next.expression()?,
            origin: Origin::default(),
            kind,
        })
    }
    fn stmt(&mut self, kind: StmtKind) -> Result<Stmt> {
        Ok(Stmt {
            id: self.next.statement_id()?,
            origin: Origin::default(),
            kind,
        })
    }
    fn local(&mut self, id: BindingId) -> Result<Expr> {
        self.expr(ExprKind::Local(id))
    }
    fn parameter(&mut self, ty: ValueType, name: String) -> Result<Parameter> {
        Ok(forwarding_parameter(
            BindingId(self.next.binding_id()?),
            ty,
            name,
        ))
    }
}

/// Receives an already-authored call's argument without running a default in the forwarder.
pub(super) fn forwarding_parameter(binding: BindingId, ty: ValueType, name: String) -> Parameter {
    Parameter {
        binding,
        name,
        ty,
        // TypeScript has checked the source arity. The target runs its own defaults.
        initialization: if ty.undefined {
            ParameterInit::Optional
        } else {
            ParameterInit::Required
        },
        stable_reference: false,
    }
}

/// A target parameter's carrier and whether its declaration requires the argument.
pub(super) fn parameter_carrier(parameter: &Parameter) -> (ValueType, bool) {
    (
        parameter.ty,
        matches!(parameter.initialization, ParameterInit::Required),
    )
}

/// Which prefix of evaluated arguments a target takes, if their carriers fit its parameters.
pub(super) fn forwarded_prefix(
    parameters: impl ExactSizeIterator<Item = (ValueType, bool)>,
    arguments: &[ValueType],
) -> Option<usize> {
    let count = parameters.len();
    (count <= arguments.len()
        && parameters.zip(arguments).all(|((ty, required), argument)| {
            if required {
                ty.accepts(*argument)
            } else {
                // The forwarded absent value is replaced by the implementation's own default.
                (ValueType {
                    undefined: true,
                    ..ty
                }) == *argument
            }
        }))
    .then_some(count)
}

#[derive(Clone, Copy)]
enum Operation {
    Get,
    Set,
    Call,
    /// Whether the receiver's class declares the optional member.
    Has,
}

fn concrete_field(program: &Program, shape: ShapeId, id: FieldId) -> Result<(ValueType, bool)> {
    program
        .objects
        .shapes
        .get(&shape)
        .and_then(|fields| {
            fields.iter().find_map(|field| match field {
                ReadyField::Scalar(field) if field.identity == id => {
                    Some((field.ty, field.mutable))
                }
                ReadyField::ConstructedValue {
                    identity,
                    ty,
                    mutable,
                } if *identity == id => Some((*ty, *mutable)),
                _ => None,
            })
        })
        .ok_or_else(|| anyhow!("view field target has no concrete value layout"))
}

struct Signature<'a> {
    function: FunctionId,
    arguments: &'a [ValueType],
    result: ReturnKind,
}

/// The view a method's result is converted to where a caller expects `expected`, the result of the
/// member it stands in for; `None` where the two have no such conversion.
pub(super) fn result_view(
    objects: &Objects,
    method: ValueType,
    expected: ValueType,
) -> Option<ViewId> {
    let Some(PayloadKind::View(view)) = expected.payload else {
        return None;
    };
    let reads_as_view = match method.payload {
        Some(PayloadKind::View(_)) => view_result(expected, method),
        Some(PayloadKind::Object(shape)) => {
            objects.views.get(&view).is_some_and(|facts| {
                facts
                    .implementations
                    .contains_key(&objects.copied_class(shape))
            }) && (!method.null || expected.null)
                && (!method.undefined || expected.undefined)
        }
        _ => false,
    };
    reads_as_view.then_some(view)
}

/// Whether the member's result is a view and the method's is another: a class lists the views it
/// answers for, and the helper reads the result as the member's.
fn view_result(member: ValueType, method: ValueType) -> bool {
    matches!(
        (member.payload, method.payload),
        (Some(PayloadKind::View(_)), Some(PayloadKind::View(_)))
    ) && (!method.null || member.null)
        && (!method.undefined || member.undefined)
}

/// The end of a path no call takes. A result still needs one, written as the lowering writes the
/// end of a path never taken.
fn never_entered(ids: &mut Ids, result: ReturnKind) -> Result<Stmt> {
    if !matches!(result, ReturnKind::Value(_)) {
        return ids.stmt(StmtKind::Return(None));
    }
    let undefined = ids.expr(ExprKind::Literal(Literal::Undefined))?;
    ids.stmt(StmtKind::Throw(undefined))
}

/// The branch of a target that dispatches to no member: the present test, and a call of an absent
/// method.
fn special_branch(
    ids: &mut Ids,
    operation: Operation,
    target: &ViewTarget,
    result: ReturnKind,
) -> Result<Option<Stmt>> {
    Ok(match (operation, target) {
        (Operation::Has, ViewTarget::Method(_) | ViewTarget::Absent) => {
            let present = ids.expr(ExprKind::Literal(Literal::Boolean(!matches!(
                target,
                ViewTarget::Absent
            ))))?;
            Some(ids.stmt(StmtKind::Return(Some(present)))?)
        }
        // A call of a member that a class lacks is admitted only where `stale_narrowings` shows
        // a test of it still holds, so that class's objects never enter.
        (Operation::Call, ViewTarget::Absent) => Some(never_entered(ids, result)?),
        _ => None,
    })
}

/// The branch that calls the target member on the downcast receiver.
#[allow(clippy::too_many_arguments)]
fn dispatch_branch(
    program: &Program,
    ids: &mut Ids,
    operation: Operation,
    target: &ViewTarget,
    shape: &ShapeId,
    concrete: Expr,
    result: ReturnKind,
    argument_types: &[ValueType],
    parameters: &[Parameter],
) -> Result<Stmt> {
    let mut through_setter = false;
    let value = match (operation, target) {
        (Operation::Get, ViewTarget::Field(field)) => {
            let (ty, _) = concrete_field(program, *shape, *field)?;
            // A concrete field of the member's type without `undefined` serves an optional member.
            ensure!(
                matches!(result, ReturnKind::Value(expected) if expected.accepts(ty)),
                "view getter carrier mismatch"
            );
            ids.expr(ExprKind::Get {
                target: FieldTarget::Object {
                    shape: *shape,
                    field: *field,
                },
                receiver: Some(Box::new(concrete)),
            })?
        }
        (Operation::Get, ViewTarget::Setter(_)) => setter_alone_read(ids, result)?,
        (Operation::Get, ViewTarget::Absent) => {
            typeudon_hir::ensure_supported!(
                matches!(result, ReturnKind::Value(expected) if expected.undefined),
                "an absent view member must admit undefined"
            );
            ids.expr(ExprKind::Literal(Literal::Undefined))?
        }
        (Operation::Set, ViewTarget::Field(field)) => {
            let (ty, mutable) = concrete_field(program, *shape, *field)?;
            ensure!(
                mutable
                    && argument_types.len() == 1
                    && ty.accepts(argument_types[0])
                    && matches!(result, ReturnKind::Value(expected) if expected == argument_types[0]),
                "view setter carrier or mutability mismatch"
            );
            let value = ids.local(parameters[1].binding)?;
            ids.expr(ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Field {
                    target: FieldTarget::Object {
                        shape: *shape,
                        field: *field,
                    },
                    receiver: Some(Box::new(concrete)),
                },
                value: Box::new(value),
            })?
        }
        (Operation::Set, ViewTarget::Accessors { setter, .. })
        | (Operation::Set, ViewTarget::Setter(setter)) => {
            let method = program
                .functions
                .get(setter)
                .ok_or_else(|| anyhow!("view setter target missing"))?;
            ensure!(
                method.kind == CallableKind::ObjectMethod
                    && method.object_shape == Some(*shape)
                    && method.return_kind == ReturnKind::Void
                    && matches!(&method.parameters[..], [parameter]
                                if parameter.ty.accepts(argument_types[0])
                                    && matches!(parameter.initialization, ParameterInit::Required))
                    && matches!(result, ReturnKind::Value(expected) if expected == argument_types[0]),
                "view setter carrier mismatch"
            );
            through_setter = true;
            let argument = ids.local(parameters[1].binding)?;
            ids.expr(ExprKind::Call {
                target: CallTarget::Project {
                    function: *setter,
                    kind: CallableKind::ObjectMethod,
                    shape: Some(*shape),
                },
                receiver: Some(Box::new(concrete)),
                arguments: vec![argument],
            })?
        }
        (Operation::Call, ViewTarget::Method(target))
        | (Operation::Get, ViewTarget::Getter(target))
        | (Operation::Get, ViewTarget::Accessors { getter: target, .. }) => {
            let method = program
                .functions
                .get(target)
                .ok_or_else(|| anyhow!("view method target missing"))?;
            ensure!(
                method.kind == CallableKind::ObjectMethod && method.object_shape == Some(*shape),
                "view method receiver mismatch"
            );
            // A method may take fewer parameters than the view's member: the extra arguments
            // are evaluated by the caller and ignored by the method, as in ECMAScript. Why not
            // more: the view's member would then promise an argument the method never reads.
            // The helper reads the target's result as the member's view when it is another view
            // the class lists or a concrete class object the view lists.
            let result_upcast = match (method.return_kind, result) {
                (ReturnKind::Value(method_result), ReturnKind::Value(member_result))
                    if member_result.accepts(method_result) =>
                {
                    None
                }
                (ReturnKind::Value(method_result), ReturnKind::Value(member_result)) => {
                    let Some(view) = result_view(&program.objects, method_result, member_result)
                    else {
                        bail!("view method carrier mismatch");
                    };
                    Some(view)
                }
                (method_result, member_result) => {
                    ensure!(
                        method_result == member_result,
                        "view method carrier mismatch"
                    );
                    None
                }
            };
            let count = forwarded_prefix(
                method.parameters.iter().map(parameter_carrier),
                argument_types,
            )
            .ok_or_else(|| anyhow!("view method carrier mismatch"))?;
            let arguments = parameters[1..]
                .iter()
                .take(count)
                .map(|p| ids.local(p.binding))
                .collect::<Result<Vec<_>>>()?;
            let call = ids.expr(ExprKind::Call {
                target: CallTarget::Project {
                    function: *target,
                    kind: CallableKind::ObjectMethod,
                    shape: Some(*shape),
                },
                receiver: Some(Box::new(concrete)),
                arguments,
            })?;
            // A result that is a view the member's own view lists is read as it.
            if let Some(view) = result_upcast {
                ids.expr(ExprKind::ViewUpcast {
                    value: Box::new(call),
                    view,
                    narrowing: false,
                })?
            } else {
                call
            }
        }
        (Operation::Call, ViewTarget::FieldCall(field)) => {
            let (ty, _) = concrete_field(program, *shape, *field)?;
            // Why a view that is present: an absent closure would be a call of `undefined`, and
            // the helper of the closure's view has nothing to run for it.
            typeudon_hir::ensure_supported!(
                !ty.undefined && !ty.null,
                "a function-valued field that may be absent is called through a view"
            );
            let Some(PayloadKind::View(closure)) = ty.payload else {
                typeudon_hir::bail_unsupported!(
                    "unsupported: a function-valued field whose closures capture nothing is called through a base view (the field is a tag, not a closure view)"
                );
            };
            let Some(ViewMember::Method {
                parameters: closure_parameters,
                result: held,
                function: callee,
                present: None,
                ..
            }) = program.objects.views[&closure].members.values().next()
            else {
                bail!("a function view has no call member");
            };
            ensure!(
                program.objects.views[&closure].members.len() == 1
                    && closure_parameters.len() == argument_types.len()
                    && closure_parameters
                        .iter()
                        .zip(argument_types)
                        .all(|(parameter, ty)| parameter.accepts(*ty))
                    && match (held, result) {
                        (ReturnKind::Value(held), ReturnKind::Value(member)) =>
                            member.accepts(*held),
                        (held, member) => *held == member,
                    },
                "view closure carrier mismatch"
            );
            let closure = ids.expr(ExprKind::Get {
                target: FieldTarget::Object {
                    shape: *shape,
                    field: *field,
                },
                receiver: Some(Box::new(concrete)),
            })?;
            let mut arguments = vec![closure];
            for parameter in &parameters[1..] {
                arguments.push(ids.local(parameter.binding)?);
            }
            ids.expr(ExprKind::Call {
                target: CallTarget::Project {
                    function: *callee,
                    kind: CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            })?
        }
        _ => return Err(anyhow!("view implementation member kind mismatch")),
    };
    if through_setter {
        // Why the given value and not the stored one: the value of `x.p = v` is `v`, whatever the
        // setter does with it.
        let call = ids.stmt(StmtKind::Eval(value))?;
        let given = ids.local(parameters[1].binding)?;
        let done = ids.stmt(StmtKind::Return(Some(given)))?;
        ids.stmt(StmtKind::Block(Block {
            bindings: vec![],
            statements: vec![call, done],
        }))
    } else if matches!(result, ReturnKind::Void) {
        let call = ids.stmt(StmtKind::Eval(value))?;
        let done = ids.stmt(StmtKind::Return(None))?;
        ids.stmt(StmtKind::Block(Block {
            bindings: vec![],
            statements: vec![call, done],
        }))
    } else {
        ids.stmt(StmtKind::Return(Some(value)))
    }
}

fn helper(
    program: &Program,
    ids: &mut Ids,
    view_id: ViewId,
    member_id: ViewMemberId,
    operation: Operation,
    signature: Signature<'_>,
) -> Result<Function> {
    let Signature {
        function,
        arguments: argument_types,
        result,
    } = signature;
    let view = &program.objects.views[&view_id];
    let selected = match &view.members[&member_id] {
        ViewMember::Field {
            selected_writes, ..
        } if matches!(operation, Operation::Set) && view.write_blocker(member_id).is_some() => {
            Some(selected_writes)
        }
        _ => None,
    };
    let mut candidates: Vec<_> = view.implementations.iter().collect();
    candidates.sort_by_key(|(shape, _)| (program.objects.declaration_order.get(shape), **shape));
    // The receiver is present by the types: a call site that cannot show that is refused where it
    // passes the value, and no test is written for it here.
    let receiver_type = ValueType::view(view_id);
    let mut parameters = vec![ids.parameter(receiver_type, "receiver".into())?];
    for (index, ty) in argument_types.iter().enumerate() {
        parameters.push(ids.parameter(*ty, format!("argument{index}"))?);
    }
    let receiver = parameters[0].binding;
    let mut dispatch = None;
    // A call that no class takes, of a function signature with no implementation, is never
    // entered.
    let unentered = candidates.is_empty() && matches!(operation, Operation::Call);
    // The final else is exhaustive because source ingress authenticates every
    // value entering this view. A fallback throw would invent a language effect.
    for (shape, members) in candidates.into_iter().rev() {
        let target = members
            .get(&member_id)
            .ok_or_else(|| anyhow!("view implementation lacks member"))?;
        let local = ids.local(receiver)?;
        let concrete = ids.expr(ExprKind::ViewDowncast {
            value: Box::new(local),
            shape: *shape,
        })?;
        // Why the present test and the absent call are built here: neither dispatches to a member.
        let special = if selected.is_some_and(|shapes| !shapes.contains(shape)) {
            // Every call of this setter authenticated the closed actual receiver set.
            // The remaining layouts have no write operation reachable from that call.
            Some(never_entered(ids, result)?)
        } else {
            special_branch(ids, operation, target, result)?
        };
        let branch = match special {
            Some(branch) => branch,
            None => dispatch_branch(
                program,
                ids,
                operation,
                target,
                shape,
                concrete,
                result,
                argument_types,
                &parameters,
            )?,
        };
        dispatch = Some(if let Some(other) = dispatch {
            let local = ids.local(receiver)?;
            let test = ids.expr(ExprKind::ViewIs {
                value: Box::new(local),
                headers: program.objects.layout_headers(*shape),
                member: true,
            })?;
            ids.stmt(StmtKind::If {
                test,
                yes: Box::new(branch),
                no: Some(Box::new(other)),
            })?
        } else {
            branch
        });
    }
    let mut statements = Vec::new();
    if unentered && matches!(result, ReturnKind::Value(_)) {
        statements.push(never_entered(ids, result)?);
    }
    if let Some(dispatch) = dispatch {
        statements.push(dispatch);
    }
    Ok(Function {
        is_async: false,
        id: function,
        kind: CallableKind::FreeFunction,
        parameters,
        return_kind: result,
        body: Block {
            bindings: vec![],
            statements,
        },
        object_shape: None,
        object_fields: None,
        default_locals: Vec::new(),
        never: false,
    })
}

/// The read of a property the class serves with a setter alone: `undefined`, which the member must
/// admit.
fn setter_alone_read(ids: &mut Ids, result: ReturnKind) -> Result<Expr> {
    typeudon_hir::ensure_supported!(
        matches!(result, ReturnKind::Value(expected) if expected.undefined),
        "a view member read from a setter-only property must admit undefined"
    );
    ids.expr(ExprKind::Literal(Literal::Undefined))
}
pub fn lower(program: &mut Program) -> Result<()> {
    let mut ids = Ids {
        next: Next::after(program),
    };
    let mut views: Vec<_> = program.objects.views.keys().copied().collect();
    views.sort();
    let mut generated = Vec::new();
    for view in views {
        // A view that no constructed class implements has no value. The frontend refuses a member
        // use of it, so nothing calls a helper of it, unless it is the view of a function
        // signature, whose values are all absent: its calls are never entered.
        let facts = &program.objects.views[&view];
        if facts.implementations.is_empty()
            && !facts.members.values().all(|member| {
                matches!(
                    member,
                    ViewMember::Method {
                        function_value: true,
                        present: None,
                        ..
                    }
                )
            })
        {
            continue;
        }
        let mut members: Vec<_> = program.objects.views[&view].members.iter().collect();
        members.sort_by_key(|(id, _)| **id);
        for (member, contract) in members {
            match contract {
                ViewMember::Field {
                    ty,
                    get,
                    set,
                    defined_writes,
                    written,
                    selected_writes,
                } => {
                    generated.push(helper(
                        program,
                        &mut ids,
                        view,
                        *member,
                        Operation::Get,
                        Signature {
                            function: *get,
                            arguments: &[],
                            result: ReturnKind::Value(*ty),
                        },
                    )?);
                    // The unrestricted operation is only available if every implementation
                    // serves it. Otherwise each admitted source site proved its actual target set.
                    if let Some(set) = set
                        && (facts.write_blocker(*member).is_none() || !selected_writes.is_empty())
                    {
                        let written = written.unwrap_or(ValueType {
                            undefined: ty.undefined && !defined_writes,
                            ..*ty
                        });
                        generated.push(helper(
                            program,
                            &mut ids,
                            view,
                            *member,
                            Operation::Set,
                            Signature {
                                function: *set,
                                arguments: &[written],
                                result: ReturnKind::Value(written),
                            },
                        )?);
                    }
                }
                ViewMember::Method {
                    parameters,
                    result,
                    function,
                    present,
                    ..
                } => {
                    if let Some(present) = present {
                        generated.push(helper(
                            program,
                            &mut ids,
                            view,
                            *member,
                            Operation::Has,
                            Signature {
                                function: *present,
                                arguments: &[],
                                result: ReturnKind::Value(ValueType::plain(ScalarKind::Boolean)),
                            },
                        )?);
                    }
                    generated.push(helper(
                        program,
                        &mut ids,
                        view,
                        *member,
                        Operation::Call,
                        Signature {
                            function: *function,
                            arguments: parameters,
                            result: *result,
                        },
                    )?);
                }
            }
        }
    }
    let mut occupied: HashSet<_> = program.functions.keys().copied().collect();
    for function in &generated {
        ensure!(
            occupied.insert(function.id),
            "view helper function identity collision"
        );
    }
    program.functions.extend(
        generated
            .into_iter()
            .map(|function| (function.id, function)),
    );
    Ok(())
}
