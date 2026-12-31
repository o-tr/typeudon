//! `UdonList` callback methods as an index loop over the list primitives. Why not the array loop:
//! a list has no hole or `undefined` to tell from a present element, and its length is read through
//! the descriptor, so the array's presence flags, hole pushes and live-length bound do not apply.
use super::*;
use crate::hir::ListOp;

/// The parts of a `UdonList` callback call that the loop is built from.
struct ListCallback<'e, 'a> {
    reduce: bool,
    initial: Option<&'e Argument<'a>>,
    arrow: &'e ArrowFunctionExpression<'a>,
    names: Vec<String>,
}

/// Checks that the call is a `UdonList` method with an arrow function written in place that
/// the loop can inline, and returns its parts.
fn list_callback<'e, 'a>(
    call: &'e CallExpression<'a>,
    member: &StaticMemberExpression<'a>,
    method: ArrayCallbackMethod,
) -> Result<ListCallback<'e, 'a>> {
    typeudon_hir::ensure_supported!(
        !call.optional && !member.optional && call.type_arguments.is_none(),
        "a UdonList method takes its callback directly"
    );
    let reduce = method == ArrayCallbackMethod::Reduce;
    let (argument, initial) = match call.arguments.as_slice() {
        [argument] => (argument, None),
        [argument, initial] if reduce => (argument, Some(initial)),
        _ => typeudon_hir::bail_unsupported!(
            "a UdonList method takes a callback, and `reduce` an initial value"
        ),
    };
    let Some(Expression::ArrowFunctionExpression(arrow)) = argument.as_expression() else {
        typeudon_hir::bail_unsupported!(
            "a UdonList method takes an arrow function written in place"
        );
    };
    let parameters = &arrow.params;
    typeudon_hir::ensure_supported!(
        !arrow.r#async
            && arrow.type_parameters.is_none()
            && parameters.rest.is_none()
            && (0..=3 + usize::from(reduce)).contains(&parameters.items.len()),
        "a UdonList callback takes the plain parameters of its method"
    );
    let mut names = Vec::new();
    for parameter in &parameters.items {
        let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
            typeudon_hir::bail_unsupported!("UdonList callback parameters must be plain names");
        };
        typeudon_hir::ensure_supported!(
            parameter.initializer.is_none() && !parameter.optional,
            "UdonList callback parameters must be plain names"
        );
        names.push(name.name.to_string());
    }
    typeudon_hir::ensure_supported!(
        !callback_body::uses_own_frame(arrow),
        "a UdonList callback cannot await, yield or read arguments"
    );
    Ok(ListCallback {
        reduce,
        initial,
        arrow,
        names,
    })
}

impl Builder<'_> {
    pub(super) fn list_loop(&mut self, found: &Found<'_, '_>) -> Result<CallbackLoop> {
        let Found { call, member, fact } = *found;
        let method = fact.method;
        let span = call.span;
        let ListCallback {
            reduce,
            initial,
            arrow,
            names,
        } = list_callback(call, member, method)?;
        let number = h::ValueType::plain(h::ScalarKind::Number);
        let list = self.binding("__array", fact.array, false);
        let length = self.binding("__length", number, false);
        let position = self.binding("__position", number, true);
        let receiver = self.expr(&member.object)?;
        let mut statements = vec![self.declare(&list, receiver, span)];
        let mut bindings = vec![list.clone(), length.clone(), position.clone()];
        // The initial value is an argument, so it is evaluated before the method reads the length.
        let seed = match initial {
            Some(initial) => {
                let kind = fact
                    .result
                    .ok_or_else(|| anyhow::anyhow!("reduce has a checked result type"))?;
                let binding = self.binding("__result", kind, true);
                let value = initial.as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject("reduce takes an initial value".to_string())
                })?;
                let value = self.expr(value)?;
                statements.push(self.declare(&binding, value, span));
                Some(binding)
            }
            None => None,
        };
        let size = self.list_length(&list, span);
        statements.push(self.declare(&length, size, span));
        let seedless = reduce && seed.is_none();
        let result = match method {
            ArrayCallbackMethod::Some | ArrayCallbackMethod::Every => {
                let result = self.binding(
                    "__result",
                    h::ValueType::plain(h::ScalarKind::Boolean),
                    true,
                );
                let initial = self.literal(
                    h::Literal::Boolean(method == ArrayCallbackMethod::Every),
                    span,
                );
                statements.push(self.declare(&result, initial, span));
                Some(result)
            }
            ArrayCallbackMethod::ForEach => None,
            ArrayCallbackMethod::Map | ArrayCallbackMethod::Filter => {
                let ty = fact
                    .result
                    .ok_or_else(|| anyhow::anyhow!("a list result has a checked type"))?;
                let Some(h::PayloadKind::List(kind)) = ty.payload else {
                    bail!("a map or filter result is a list");
                };
                let result = self.binding("__result", ty, true);
                // Why an empty slice for `filter`: the result keeps the source's element default
                // as the stub's `derive` does, which a fresh list would not know. A `map` result
                // is a fresh list, as the stub builds it without a default argument.
                let empty = if method == ArrayCallbackMethod::Filter {
                    let (from, to) = (
                        self.literal(h::Literal::Number(0.0), span),
                        self.literal(h::Literal::Number(0.0), span),
                    );
                    let held = self.read(&list, span);
                    self.list_call(ListOp::Slice, held, vec![from, to], span)
                } else {
                    self.synthetic(
                        h::ExprKind::New {
                            target: h::NewTarget::List(kind),
                            arguments: Vec::new(),
                        },
                        span,
                    )
                };
                statements.push(self.declare(&result, empty, span));
                Some(result)
            }
            ArrayCallbackMethod::Reduce => {
                if let Some(seed) = seed {
                    Some(seed)
                } else {
                    // Without a seed the first element is the accumulator, and the stub throws for
                    // an empty list.
                    let kind = fact
                        .result
                        .ok_or_else(|| anyhow::anyhow!("reduce has a checked result type"))?;
                    let result = self.binding("__result", kind, true);
                    let size = self.read(&length, span);
                    let zero = self.literal(h::Literal::Number(0.0), span);
                    let empty = self.synthetic(
                        h::ExprKind::Binary {
                            operator: h::BinaryOperator::StrictEquality,
                            left: Box::new(size),
                            right: Box::new(zero),
                        },
                        span,
                    );
                    let message = self.literal(
                        h::Literal::String(
                            "reduce of an empty list with no initial value".to_owned(),
                        ),
                        span,
                    );
                    let error = self.synthetic(
                        h::ExprKind::New {
                            target: h::NewTarget::Builtin(
                                h::BuiltinKind::Error,
                                h::ErrorName::TypeError,
                            ),
                            arguments: vec![message],
                        },
                        span,
                    );
                    let throw = self.synthetic_statement(h::StmtKind::Throw(error), span);
                    statements.push(self.synthetic_statement(
                        h::StmtKind::If {
                            test: empty,
                            yes: Box::new(throw),
                            no: None,
                        },
                        span,
                    ));
                    let first = self.list_get(&list, 0.0, span);
                    statements.push(self.declare(&result, first, span));
                    Some(result)
                }
            }
            _ => typeudon_hir::bail_unsupported!("this UdonList callback method is not lowered"),
        };
        if let Some(result) = &result {
            bindings.push(result.clone());
        }

        let first = self.literal(h::Literal::Number(if seedless { 1.0 } else { 0.0 }), span);
        let start = h::Declaration {
            binding: position.clone(),
            initializer: first,
        };
        let left = self.read(&position, span);
        let right = self.read(&length, span);
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        );
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(position.id),
                prefix: false,
            },
            span,
        );

        // The callback gets copies: it may assign its parameters.
        let mut scope = HashMap::default();
        let mut parameters = Vec::new();
        let mut copies = Vec::new();
        // `reduce` passes the accumulator first.
        if let (true, Some(result), Some(name)) = (reduce, &result, names.first()) {
            let accumulator = self.binding(name, result.declared, true);
            let current = self.read(result, span);
            copies.push(self.declare(&accumulator, current, span));
            parameters.push(accumulator.clone());
            scope.insert(name.clone(), accumulator);
        }
        let at = usize::from(reduce);
        // `filter` keeps the element as it was read, not the copy the callback may assign.
        let item = self.binding("__item", fact.element, false);
        if names.len() > at || method == ArrayCallbackMethod::Filter {
            let fetched = self.list_get_at(&list, &position, span);
            copies.push(self.declare(&item, fetched, span));
            parameters.push(item.clone());
        }
        if let Some(name) = names.get(at) {
            let element = self.binding(name, fact.element, true);
            scope.insert(name.clone(), element.clone());
            parameters.push(element.clone());
            let held = self.read(&item, span);
            copies.push(self.declare(&element, held, span));
        }
        if let Some(name) = names.get(at + 1) {
            let index = self.binding(name, number, true);
            let current = self.read(&position, span);
            copies.push(self.declare(&index, current, span));
            parameters.push(index.clone());
            scope.insert(name.clone(), index);
        }
        // The last parameter is the list itself: its writes reach the list the method walks.
        if let Some(name) = names.get(at + 2) {
            let receiver = self.binding(name, fact.array, true);
            let current = self.read(&list, span);
            copies.push(self.declare(&receiver, current, span));
            parameters.push(receiver.clone());
            scope.insert(name.clone(), receiver);
        }

        let returned = match method {
            ArrayCallbackMethod::ForEach => callback_body::CallbackResult::Discard,
            ArrayCallbackMethod::Reduce => callback_body::CallbackResult::Value(
                fact.result
                    .ok_or_else(|| anyhow::anyhow!("reduce has a checked result type"))?,
            ),
            ArrayCallbackMethod::Map => {
                let Some(h::PayloadKind::List(kind)) = fact.result.and_then(|ty| ty.payload) else {
                    bail!("a map result is a list");
                };
                let element =
                    self.callback_element_type(arrow, h::ValueType::plain(kind.element()));
                callback_body::CallbackResult::Value(element)
            }
            _ => callback_body::CallbackResult::Test,
        };
        self.scopes.push(scope);
        let lowered = self.callback_body(arrow, returned);
        self.scopes.pop();
        let (mut block, value) = lowered?;
        block.bindings.splice(0..0, parameters);
        block.statements.splice(0..0, copies);
        self.iteration_verdict(method, value, result.as_ref(), &item, &mut block, span)?;
        let body = self.synthetic_statement(h::StmtKind::Block(block), arrow.span);
        let walk = self.synthetic_statement(
            h::StmtKind::For {
                init: Some(h::ForInit::Declarations(vec![start])),
                test: Some(test),
                update: Some(update),
                body: Box::new(body),
            },
            span,
        );
        self.list_callback_loops.push((walk.id, list.id));
        statements.push(walk);
        Ok(CallbackLoop {
            bindings,
            statements,
            result,
        })
    }

    fn list_length(&mut self, list: &h::Binding, span: oxc_span::Span) -> h::Expr {
        let receiver = self.read(list, span);
        self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::List(ListOp::Length)),
                receiver: Some(Box::new(receiver)),
                arguments: Vec::new(),
            },
            span,
        )
    }

    fn list_get(&mut self, list: &h::Binding, index: f64, span: oxc_span::Span) -> h::Expr {
        let at = self.literal(h::Literal::Number(index), span);
        let held = self.read(list, span);
        self.list_call(ListOp::Get, held, vec![at], span)
    }

    fn list_get_at(
        &mut self,
        list: &h::Binding,
        position: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Expr {
        let at = self.read(position, span);
        let held = self.read(list, span);
        self.list_call(ListOp::Get, held, vec![at], span)
    }

    fn list_push(&mut self, list: &h::Binding, value: h::Expr, span: oxc_span::Span) -> h::Stmt {
        let held = self.read(list, span);
        let push = self.list_call(ListOp::Push, held, vec![value], span);
        self.synthetic_statement(h::StmtKind::Eval(push), span)
    }

    fn list_call(
        &mut self,
        operation: ListOp,
        receiver: h::Expr,
        arguments: Vec<h::Expr>,
        span: oxc_span::Span,
    ) -> h::Expr {
        self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::List(operation)),
                receiver: Some(Box::new(receiver)),
                arguments,
            },
            span,
        )
    }
    /// Ends the iteration body: stores or pushes what the callback produced into the result, and
    /// stops the loop when `some` or `every` is decided.
    fn iteration_verdict(
        &mut self,
        method: ArrayCallbackMethod,
        value: Option<h::Expr>,
        result: Option<&h::Binding>,
        item: &h::Binding,
        block: &mut h::Block,
        span: oxc_span::Span,
    ) -> Result<()> {
        let verdict = match (method, value) {
            (ArrayCallbackMethod::ForEach, value) => {
                if let Some(value) = value {
                    block
                        .statements
                        .push(self.synthetic_statement(h::StmtKind::Eval(value), span));
                }
                None
            }
            (_, Some(value)) => Some(value),
            (_, None) => bail!("a value-returning callback produces a value"),
        };
        let verdict = match (method, verdict, result) {
            (ArrayCallbackMethod::Reduce, Some(value), Some(result)) => {
                let store = self.assign(result, value, span);
                block.statements.push(store);
                None
            }
            (ArrayCallbackMethod::Map, Some(value), Some(result)) => {
                let push = self.list_push(result, value, span);
                block.statements.push(push);
                None
            }
            (ArrayCallbackMethod::Filter, Some(value), Some(result)) => {
                let kept = self.read(item, span);
                let push = self.list_push(result, kept, span);
                block.statements.push(self.synthetic_statement(
                    h::StmtKind::If {
                        test: value,
                        yes: Box::new(push),
                        no: None,
                    },
                    span,
                ));
                None
            }
            (_, verdict, _) => verdict,
        };
        if let (Some(verdict), Some(result)) = (verdict, result) {
            let stops = method == ArrayCallbackMethod::Some;
            let test = if stops {
                verdict
            } else {
                self.synthetic(
                    h::ExprKind::Unary {
                        operator: h::UnaryOperator::LogicalNot,
                        argument: Box::new(verdict),
                    },
                    span,
                )
            };
            let answer = self.literal(h::Literal::Boolean(stops), span);
            let set = self.assign(result, answer, span);
            let stop = self.synthetic_statement(h::StmtKind::Break, span);
            let both = self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: Vec::new(),
                    statements: vec![set, stop],
                }),
                span,
            );
            block.statements.push(self.synthetic_statement(
                h::StmtKind::If {
                    test,
                    yes: Box::new(both),
                    no: None,
                },
                span,
            ));
        }
        Ok(())
    }
}
