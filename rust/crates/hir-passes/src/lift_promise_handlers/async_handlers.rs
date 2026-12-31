//! An async arrow passed to `then` or `catch` becomes an async function that the handler calls and
//! returns: `p.then(async v => body)` is `p.then(v => f(v, ...caps))` with
//! `async function f(v, ...caps) { body }`, which the lifting of a handler that returns an async
//! call already runs in the jobs ECMAScript gives it.
//!
//! A rejection handler that reads its reason cannot be passed a caught value, so it is passed the
//! rejected receiver and catches the reason again, before its first wait:
//! `async function f(p, ...caps) { try { throw <reason of p> } catch (e) { body } }`.
use super::*;

/// Whether a handler of `expr`, a `then`, is still an async arrow.
pub(super) fn has_async_handler(expr: &Expr) -> bool {
    let ExprKind::PromiseThen {
        fulfilled,
        rejected,
        ..
    } = &expr.kind
    else {
        return false;
    };
    fulfilled
        .iter()
        .chain(rejected)
        .any(|handler| handler.asynchronous.is_some())
}

/// Refuses an async arrow the lifting could not reach: the backend runs a handler as a statement
/// of its dispatch routine, which neither awaits nor adopts.
pub(super) fn refuse_left(program: &Program) -> Result<()> {
    struct Left(bool);
    impl Visit for Left {
        fn expr(&mut self, expr: &Expr) {
            self.0 |= has_async_handler(expr);
            visit::walk_expr(self, expr);
        }
    }
    let mut left = Left(false);
    for function in program.functions.values() {
        visit::function(&mut left, function);
    }
    typeudon_hir::ensure_supported!(!left.0, "{}", UNREACHED);
    Ok(())
}

pub(super) const UNREACHED: &str = "an async Promise callback is supported only on the Promise of an async call, a held Promise or `Promise.resolve`, in a method or function (not one that reads `this` in a constructor), with a result that matches the other handler's";

impl Lifter<'_> {
    /// Turns each async arrow of `expr`, a `then`, into a function and leaves a handler that
    /// returns the call of it.
    /// `receiver` is the parameter of the lifted function that holds the receiver's cell.
    pub(super) fn hoist(
        &mut self,
        expr: &mut Expr,
        receiver: &Binding,
        callee: Callee,
    ) -> Result<()> {
        let origin = expr.origin;
        let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &mut expr.kind
        else {
            return Ok(());
        };
        if let Some(handler) = fulfilled {
            self.hoist_handler(handler, None, callee, origin)?;
        }
        if let Some(handler) = rejected {
            self.hoist_handler(handler, Some(receiver), callee, origin)?;
        }
        Ok(())
    }

    fn hoist_handler(
        &mut self,
        handler: &mut PromiseHandler,
        // The receiver's cell, for a rejection handler.
        rejected: Option<&Binding>,
        callee: Callee,
        origin: Origin,
    ) -> Result<()> {
        let Some(default_locals) = handler.asynchronous.take() else {
            return Ok(());
        };
        let mut parameters = Vec::new();
        let mut arguments = Vec::new();
        // The reason's binding and the cell the function catches it from again.
        let mut reason = None;
        let mut retained = None;
        let mut retained_result = None;
        let mut retained_adopts = None::<RetainedRejection>;
        if let Some(receiver) = rejected {
            let id = handler.parameters.first().map(|parameter| parameter.id);
            let annotated = handler
                .parameters
                .first()
                .is_some_and(|parameter| parameter.declared != ValueType::UNKNOWN);
            if typeudon_hir::catch_mutations::rejection_parameter_requires_storage(handler) {
                let Some(proof) = self.retained_rejection(handler) else {
                    typeudon_hir::bail_unsupported!(
                        "an async rejection handler that assigns its reason is unsupported"
                    );
                };
                retained_result = Some(proof.result);
                if let Some(storage) = &proof.packet {
                    packet_rejection::rewrite(self, &mut handler.body, storage);
                }
                let cell = proof.initial.needs_cell().then(|| {
                    let cell = self.binding("promise", receiver.declared);
                    arguments.push(self.local(receiver.id, origin));
                    parameters.push(required(cell.clone()));
                    cell
                });
                retained = Some(
                    self.retain_parameter(
                        handler
                            .parameters
                            .first()
                            .expect("proved rejection parameter"),
                        &proof,
                        cell.as_ref(),
                        origin,
                    ),
                );
                if proof.adopts {
                    retained_adopts = Some(proof);
                }
            } else if let Some(id) = id
                && reads(&mut handler.body, id)
            {
                let cell = self.binding("promise", receiver.declared);
                arguments.push(self.local(receiver.id, origin));
                parameters.push(required(cell.clone()));
                reason = Some((id, cell, annotated));
            }
            handler.parameters.clear();
        }
        if let Some(parameter) = handler.parameters.first_mut() {
            let mut passed = self.binding("value", parameter.declared);
            // `then(f, g)` assigns it inside the `try`.
            passed.mutable = true;
            let taken = std::mem::replace(parameter, passed);
            arguments.push(self.local(parameter.id, origin));
            parameters.push(required(taken));
        }
        let mut renames: HashMap<BindingId, BindingId> = HashMap::default();
        for capture in &handler.captures {
            let (ty, snapshot) = self.context.bindings.get(capture).copied().unzip();
            let ty = ty.filter(|ty| {
                matches!(
                    ty.payload,
                    None | Some(
                        PayloadKind::Scalar(_)
                            | PayloadKind::Object(_)
                            | PayloadKind::Builtin(BuiltinKind::Promise)
                    )
                )
            });
            let by_value = handler.snapshots.contains(capture);
            let (Some(ty), true) = (ty, by_value || snapshot == Some(true)) else {
                typeudon_hir::bail_unsupported!(
                    "Promise handlers currently capture only immutable scalar bindings"
                );
            };
            let binding = self.binding("capture", ty);
            renames.insert(*capture, binding.id);
            arguments.push(self.local(*capture, origin));
            parameters.push(required(binding));
        }
        let kind = retained_result.unwrap_or(handler.return_kind);
        let mut body = std::mem::replace(
            &mut handler.body,
            PromiseHandlerBody::Expression(Box::new(
                self.expr_of(ExprKind::Literal(Literal::Undefined), origin),
            )),
        );
        rename_captures(&mut body, &renames);
        if let Some(proof) = retained_adopts {
            body = self.adopt_retained_body(
                body,
                super::RetainedAdoption {
                    binding: proof.retained_binding,
                    packet_adoption: proof.packet.as_ref().and_then(|s| s.adoption),
                    settles: proof.settles,
                    result: kind,
                    defer_try: proof.defer_try,
                    independent_returns: proof.independent_returns,
                },
                origin,
            );
        }
        let mut body = match body {
            PromiseHandlerBody::Block(block) => block,
            PromiseHandlerBody::Expression(value) => {
                let mut bindings = Vec::new();
                let mut statements = Vec::new();
                // A `then` gets its result type where it is lifted, so it is left as a `return`
                // for that to adopt. A body inside the `try` that catches the reason again is
                // not lifted as a `return`.
                if is_then(&value) && reason.is_none() {
                    statements.push(self.stmt_of(StmtKind::Return(Some(*value)), origin));
                } else {
                    match self.returned_promise(*value, kind, origin) {
                        Ok(promise) => {
                            let settles = self.call_settles_with(&promise).unwrap_or(kind);
                            bindings.push(self.adopt(
                                promise,
                                (settles, kind),
                                &mut statements,
                                origin,
                            ));
                        }
                        // Why not a dropped value where nothing is returned: a Promise the
                        // body names some other way would be lost, and a `return` refuses it.
                        Err(value) => {
                            statements.push(self.stmt_of(StmtKind::Return(Some(value)), origin));
                        }
                    }
                }
                Block {
                    bindings,
                    statements,
                }
            }
        };
        if let Some((parameter, cell, annotated)) = reason {
            body = self.catching(body, parameter, &cell, origin, annotated);
        }
        if let Some((binding, declaration)) = retained {
            body.bindings.push(binding);
            body.statements.insert(0, declaration);
        }
        let id = self.next.reserve_function().expect("function identity");
        self.signatures.insert(id, (true, kind));
        self.created.push(Function {
            id,
            is_async: true,
            kind: callee.kind,
            parameters,
            return_kind: kind,
            body,
            object_shape: callee.shape,
            object_fields: None,
            default_locals,
            never: false,
        });
        let call = self.call_of(id, callee, arguments, origin);
        handler.body = PromiseHandlerBody::Expression(Box::new(call));
        handler.return_kind = ReturnKind::Value(ValueType::builtin(BuiltinKind::Promise));
        Ok(())
    }

    /// The Promise cell of an expression body that is a Promise, which the async function adopts
    /// as it does the one a `return` names; the expression itself otherwise.
    fn returned_promise(
        &mut self,
        mut value: Expr,
        kind: ReturnKind,
        origin: Origin,
    ) -> Result<Expr, Expr> {
        let is_async_call = match &mut value.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => matches!(self.signatures.get(function), Some(&(true, _))),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseStart),
                ..
            } => return Ok(value),
            // Lifted into a started call when the new function is visited.
            ExprKind::PromiseThen { .. } => return Ok(value),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseResolve(held)),
                ..
            } => {
                *held = Some(awaited(kind));
                return Ok(value);
            }
            _ => false,
        };
        if is_async_call {
            Ok(self.start(value, origin))
        } else {
            Err(value)
        }
    }

    /// `try { throw <reason of cell> } catch (e) { body }`, where `body` reads `e` for `parameter`.
    fn catching(
        &mut self,
        body: Block,
        parameter: BindingId,
        cell: &Binding,
        origin: Origin,
        annotated: bool,
    ) -> Block {
        let caught = CatchId(self.next.catch_id().expect("catch identity"));
        let mut body = PromiseHandlerBody::Block(body);
        substitute_caught(&mut body, parameter, caught, annotated);
        let PromiseHandlerBody::Block(body) = body else {
            unreachable!("substitution keeps the body a block")
        };
        let receiver = self.local(cell.id, origin);
        let reason = self.expr_of(
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCellReason),
                receiver: Some(Box::new(receiver)),
                arguments: Vec::new(),
            },
            origin,
        );
        let throw = self.stmt_of(StmtKind::Throw(reason), origin);
        let statement = self.stmt_of(
            StmtKind::Try {
                body: Block {
                    bindings: Vec::new(),
                    statements: vec![throw],
                },
                catch: Some(body),
                catch_binding: Some(caught),
                finalizer: None,
            },
            origin,
        );
        Block {
            bindings: Vec::new(),
            statements: vec![statement],
        }
    }
}

fn required(binding: Binding) -> Parameter {
    Parameter {
        binding: binding.id,
        name: binding.name,
        ty: binding.declared,
        initialization: ParameterInit::Required,
        stable_reference: false,
    }
}

/// Whether `body` reads `binding`.
fn reads(body: &mut PromiseHandlerBody, binding: BindingId) -> bool {
    struct Reads(BindingId, bool);
    impl VisitMut for Reads {
        fn expr(&mut self, expr: &mut Expr) {
            self.1 |= expr.direct_local() == Some(self.0);
            visit_mut::walk_expr(self, expr);
        }
    }
    let mut found = Reads(binding, false);
    walk_body(&mut found, body);
    found.1
}
