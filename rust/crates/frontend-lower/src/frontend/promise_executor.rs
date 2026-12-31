//! A synchronous executor with nonescaping resolving functions is an inline block. The cell
//! is private until that block has completed, so its first settlement can use the existing
//! Promise representation without exposing a resolver as a general function value. A block
//! that can complete without settling leaves a pending cell, which its readers wait for.
use super::{callbacks::CallbackLoop, *};
use anyhow::Context;

impl Builder<'_> {
    pub(super) fn is_promise_executor(&self, expression: &Expression<'_>) -> bool {
        matches!(expression.get_inner_expression(), Expression::NewExpression(new)
            if self.checked.host_calls.promise_executors.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_new(new)))
    }

    pub(super) fn hoist_promise_executor(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<CallbackLoop>> {
        let Expression::NewExpression(new) = expression.get_inner_expression() else {
            return Ok(None);
        };
        let Some(calls) = self
            .checked
            .host_calls
            .promise_executors
            .get(&typeudon_frontend_registration::site::Site::of_oxc_new(new))
        else {
            return Ok(None);
        };
        if calls.is_none() {
            typeudon_hir::bail_unsupported!(
                "Promise executor requires a synchronous inline function and nonescaping resolving functions"
            );
        }
        let [argument] = new.arguments.as_slice() else {
            typeudon_hir::bail_unsupported!("Promise constructor requires exactly one executor");
        };
        let Some(executor) = argument
            .as_expression()
            .map(Expression::get_inner_expression)
        else {
            typeudon_hir::bail_unsupported!("Promise constructor requires an inline executor");
        };
        let params = match executor {
            Expression::ArrowFunctionExpression(arrow)
                if !arrow.r#async && arrow.type_parameters.is_none() =>
            {
                &arrow.params
            }
            Expression::FunctionExpression(function)
                if !function.r#async
                    && !function.generator
                    && function.id.is_none()
                    && function.this_param.is_none()
                    && function.type_parameters.is_none() =>
            {
                &function.params
            }
            _ => typeudon_hir::bail_unsupported!(
                "Promise constructor requires a synchronous inline executor"
            ),
        };
        typeudon_hir::ensure_supported!(
            params.rest.is_none()
                && params.items.len() <= 2
                && params.items.iter().all(|p| matches!(
                    p.pattern,
                    BindingPattern::BindingIdentifier(_)
                ) && p.initializer.is_none()
                    && !p.optional
                    && p.decorators.is_empty()),
            "Promise executor requires plain resolving parameters"
        );

        let span = new.span;
        let cell = self.binding(
            "promise executor cell#",
            h::ValueType::builtin(h::BuiltinKind::Promise),
            false,
        );
        let resolvers = params
            .items
            .iter()
            .filter_map(|parameter| match &parameter.pattern {
                BindingPattern::BindingIdentifier(name) => {
                    Some((name.name.to_string(), cell.clone()))
                }
                _ => None,
            })
            .collect();
        self.scopes.push(resolvers);
        // Returns of the executor are not returns of its containing function.
        let saved_return = std::mem::replace(&mut self.body_return, h::ReturnKind::Void);
        let saved_callback = self.callback_return.take();
        let lowered = match executor {
            Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => self.executor_block(body),
                expression => {
                    let expression = expression.to_expression();
                    self.discards(expression);
                    self.block_with_tail(&[], Some(expression))
                        .map(|(mut block, value)| {
                            block.statements.extend(value.map(|value| {
                                self.synthetic_statement(h::StmtKind::Eval(value), span)
                            }));
                            block
                        })
                }
            },
            Expression::FunctionExpression(function) => {
                let body = function
                    .body
                    .as_ref()
                    .context("Promise executor requires a body")?;
                self.executor_block(body)
            }
            _ => unreachable!("validated executor"),
        };
        self.body_return = saved_return;
        self.callback_return = saved_callback;
        self.scopes.pop();
        let adopts = calls.iter().flatten().any(|call| {
            self.checked
                .host_calls
                .executor_adoptions
                .contains_key(&call.offset)
        });
        let mut body = lowered?;
        // Every resolver reference was authenticated against its parameter. The ordinary
        // lowering may still refuse a body that cannot be executed inline.
        // Why only the statements' ends: an escaping throw is caught by the constructor, and a
        // cell wrongly taken as settled would be read before it has a value.
        let may_pend = adopts
            || h::completion_flow::may_end_without(&body.statements, |expr| {
                h::flow::settles_cell(expr, cell.id)
            });
        let mut returns = false;
        for statement in &mut body.statements {
            returns |= self.executor_return(statement, false, span)?;
        }
        if returns {
            let body_stmt = self.synthetic_statement(h::StmtKind::Block(body), span);
            let test = self.literal(h::Literal::Boolean(false), span);
            let looped = self.synthetic_statement(
                h::StmtKind::DoWhile {
                    body: Box::new(body_stmt),
                    test,
                },
                span,
            );
            body = h::Block {
                bindings: Vec::new(),
                statements: vec![looped],
            };
        }

        // This offset is the 'new' token, never a source catch identifier.
        let caught = h::CatchId(span.start);
        let receiver = self.read(&cell, span);
        let reason = self.synthetic(h::ExprKind::Caught(caught), span);
        let settle = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseExecutorSettle {
                    rejected: true,
                    later: false,
                    held: None,
                }),
                receiver: Some(Box::new(receiver)),
                arguments: vec![reason],
            },
            span,
        );
        let catch = h::Block {
            bindings: Vec::new(),
            statements: vec![self.synthetic_statement(h::StmtKind::Eval(settle), span)],
        };
        let run = self.synthetic_statement(
            h::StmtKind::Try {
                body,
                catch: Some(catch),
                catch_binding: Some(caught),
                finalizer: None,
            },
            span,
        );
        let allocate = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseExecutorCell { may_pend }),
                receiver: None,
                arguments: Vec::new(),
            },
            span,
        );
        let declaration = self.declare(&cell, allocate, span);
        let mut bindings = vec![cell.clone()];
        let mut statements = vec![declaration, run];
        let mut result = cell.clone();
        if adopts {
            result = self.binding(
                "promise executor result#",
                h::ValueType::builtin(h::BuiltinKind::Promise),
                false,
            );
            let receiver = self.read(&cell, span);
            let outcome = self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseExecutorResult),
                    receiver: Some(Box::new(receiver)),
                    arguments: Vec::new(),
                },
                span,
            );
            statements.push(self.declare(&result, outcome, span));
            bindings.push(result.clone());
        }
        self.hoisted.insert(span.start, result.id);
        Ok(Some(CallbackLoop {
            bindings,
            statements,
            result: Some(result),
        }))
    }

    fn executor_block(&mut self, body: &FunctionBody<'_>) -> Result<h::Block> {
        typeudon_hir::ensure_supported!(
            typeudon_frontend_registration::shared::directives_are_inert(&body.directives),
            "Promise executor directives unsupported"
        );
        self.block(&body.statements)
    }

    fn executor_return(
        &mut self,
        stmt: &mut h::Stmt,
        nested_breakable: bool,
        span: oxc_span::Span,
    ) -> Result<bool> {
        let mut found = false;
        match &mut stmt.kind {
            h::StmtKind::Return(value) => {
                typeudon_hir::ensure_supported!(
                    !nested_breakable,
                    "return from a Promise executor loop or switch is unsupported"
                );
                let mut statements = Vec::new();
                if let Some(value) = value.take() {
                    statements.push(self.synthetic_statement(h::StmtKind::Eval(value), span));
                }
                statements.push(self.synthetic_statement(h::StmtKind::Break, span));
                stmt.kind = h::StmtKind::Block(h::Block {
                    bindings: Vec::new(),
                    statements,
                });
                found = true;
            }
            h::StmtKind::Block(block) => {
                for stmt in &mut block.statements {
                    found |= self.executor_return(stmt, nested_breakable, span)?;
                }
            }
            h::StmtKind::If { yes, no, .. } => {
                found |= self.executor_return(yes, nested_breakable, span)?;
                if let Some(no) = no {
                    found |= self.executor_return(no, nested_breakable, span)?;
                }
            }
            h::StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    for stmt in &mut block.statements {
                        found |= self.executor_return(stmt, nested_breakable, span)?;
                    }
                }
            }
            h::StmtKind::For { body, .. }
            | h::StmtKind::ForOf { body, .. }
            | h::StmtKind::While { body, .. }
            | h::StmtKind::DoWhile { body, .. } => {
                found |= self.executor_return(body, true, span)?;
            }
            h::StmtKind::Switch { cases, .. } => {
                for case in cases {
                    for stmt in &mut case.body {
                        found |= self.executor_return(stmt, true, span)?;
                    }
                }
            }
            _ => {}
        }
        Ok(found)
    }
}
