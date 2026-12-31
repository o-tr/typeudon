//! `for await` over a synchronous iterable, written as the `for...of` with the same reaction jobs.
//!
//! ECMAScript walks it through an iterator that wraps each result in a Promise: every step,
//! the one that finds the end included, takes two jobs after the value was read, and a `break`,
//! `return`, `throw` or jump to an outer label then closes that iterator, which takes one more
//! once every `finally` of the body has run.
//!
//! Why not a `for await` in the typed IR: the waits are ordinary `await`s, which the async
//! lowering, the analyses and the slicer already understand.
use super::*;
use oxc_ast::ast::ForOfStatement;
use typeudon_frontend_registration::site::Site;

/// The `for await` whose user body is still to be lowered.
pub(super) struct Step {
    body: oxc_span::Span,
    closing: h::Binding,
    /// Whether the waits of a step go in front of the body, after the loop has read what the step
    /// gives. A `for-of` reads it into its binding first, so there they open the whole body.
    waits: bool,
}

impl Builder<'_> {
    /// Marks the steps of a `for await` in the lowered body of its loop.
    pub(super) fn stepped_body(&mut self, source: &Statement<'_>, mut body: h::Stmt) -> h::Stmt {
        let span = source.span();
        let Some(step) = self.step.take_if(|step| step.body == span) else {
            return body;
        };
        self.lower_completions(&step.closing, &mut body, span);
        let mut statements = if step.waits {
            self.adoption_waits(span)
        } else {
            Vec::new()
        };
        statements.push(self.set_flag(&step.closing, true, span));
        statements.push(body);
        statements.push(self.set_flag(&step.closing, false, span));
        self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements,
            }),
            span,
        )
    }

    pub(super) fn for_await_loop(&mut self, v: &ForOfStatement<'_>) -> Result<h::StmtKind> {
        let span = v.span;
        // A character no identifier has keeps the flag from shadowing a program's names.
        let closing = self.binding(
            &format!("closing {}#", span.start),
            h::ValueType::plain(h::ScalarKind::Boolean),
            true,
        );
        let before = self.label_jumps();
        let adopting = self.adopting_returns;
        let returning = self.cell_returns;
        let outermost = self.finalizing == 0;
        // A loop that is its own indexed or entry walk gives its values as records and primitives,
        // which the step only waits for.
        let indexed = self.is_map_entries_loop(v) || self.is_array_positions_loop(v);
        let outer = self.step.replace(Step {
            body: v.body.span(),
            closing: closing.clone(),
            waits: indexed,
        });
        // The body is inside the `try` built below, so its returns lower as in a source one.
        self.finalizing += 1;
        self.tries += 1;
        let looped = if self.is_map_entries_loop(v) {
            self.map_entries_loop(v)
        } else if self.is_array_positions_loop(v) {
            self.array_positions_loop(v)
        } else {
            self.for_of_loop(v)
        };
        self.finalizing -= 1;
        self.tries -= 1;
        let mut looped = looped?;
        typeudon_hir::ensure_supported!(
            std::mem::replace(&mut self.step, outer).is_none(),
            "for await is supported over an array, a string, a Map or a Set, not over an iterator"
        );
        let mut before_loop = Vec::new();
        let mut held_bindings = Vec::new();
        if !indexed {
            let h::StmtKind::ForOf {
                binding,
                iterable,
                body,
            } = &mut looped
            else {
                typeudon_hir::bail_unsupported!(
                    "for await is supported over an array, a string, a Map or a Set, not over an iterator"
                )
            };
            // Why not the backend's refusal for `await`: no `await` of the element is written here.
            typeudon_hir::ensure_supported!(
                !h::may_be_thenable(binding.declared),
                "for await is supported only over elements that cannot be a thenable: an unknown or interface-typed element may be one"
            );
            let source = self
                .checked
                .host_calls
                .for_await_sources
                .get(&Site::of_oxc_expr(&v.right))
                .copied();
            let thenable = source.and_then(|source| source.thenable);
            let promises = matches!(
                source.and_then(|source| source.ty.payload),
                Some(h::PayloadKind::Array(h::ArrayElementKind::Promise))
            ) || walks_promises(iterable);
            // A step over a Promise takes its two jobs after the Promise settles, and a rejection
            // closes nothing.
            let mut statements = if promises || thenable.is_some() {
                let (value, wait) = self.settle_element(binding, thenable, span)?;
                let mut statements = vec![wait];
                statements.push(std::mem::replace(
                    body.as_mut(),
                    self.synthetic_statement(h::StmtKind::Empty, span),
                ));
                (vec![value], statements)
            } else {
                let mut statements = self.adoption_waits(span);
                statements.push(std::mem::replace(
                    body.as_mut(),
                    self.synthetic_statement(h::StmtKind::Empty, span),
                ));
                (Vec::new(), statements)
            };
            **body = self.synthetic_statement(
                h::StmtKind::Block(h::Block {
                    bindings: std::mem::take(&mut statements.0),
                    statements: statements.1,
                }),
                span,
            );
            // The array is read before the `try`: nothing is open yet if that throws, and the
            // `try` then holds only the walk and the body.
            if let Some(ty) = source {
                let held = h::Binding {
                    generated: true,
                    ..self.binding(&format!("source {}#", span.start), ty.ty, false)
                };
                let value = std::mem::replace(iterable, self.read(&held, span));
                before_loop.push(self.declare(&held, value, span));
                held_bindings.push(held);
            }
        }
        // Why not only when the body shows a `break`, `return` or `throw`: host operations
        // throw too, and which ones is not known here.
        let looped = self.synthetic_statement(looped, span);

        let mut close = self.adoption_waits(span);
        close.truncate(1);
        let test = self.read(&closing, span);
        let close = self.when_all(test, close, span);
        let adopted = self.adopting_returns > adopting;
        let returned = self.cell_returns > returning;
        let finalizer = h::Block {
            bindings: Vec::new(),
            statements: vec![close],
        };
        let finalizer = self.guarded_completions(&before, adopted, returned, finalizer, span);
        let guarded = h::StmtKind::Try {
            body: h::Block {
                bindings: Vec::new(),
                statements: vec![looped],
            },
            catch: None,
            catch_binding: None,
            finalizer: Some(finalizer),
        };
        let guarded = self.after_try(guarded, outermost, adopted, returned, span);
        let guarded = self.synthetic_statement(guarded, span);

        // The step that found the end of the iterable: a `break` leaves the flag set.
        let read = self.read(&closing, span);
        let exhausted = self.synthetic(
            h::ExprKind::Unary {
                operator: h::UnaryOperator::LogicalNot,
                argument: Box::new(read),
            },
            span,
        );
        let waits = self.adoption_waits(span);
        let last = self.when_all(exhausted, waits, span);
        let off = self.literal(h::Literal::Boolean(false), span);
        let declare = self.declare(&closing, off, span);
        let mut statements = vec![declare];
        statements.extend(before_loop);
        statements.extend([guarded, last]);
        held_bindings.push(closing);
        Ok(h::StmtKind::Block(h::Block {
            bindings: held_bindings,
            statements,
        }))
    }

    /// Makes `binding`, which the loop assigns, the Promise of a step, and returns the binding it
    /// was with the statement that declares it as the Promise's value. The wait is the call of an
    /// async function that returns `await element`: one job after the Promise settles to resume
    /// it and one more to resume the loop, as the iterator's `then` and the loop's `await` take.
    fn settle_element(
        &mut self,
        binding: &mut h::ForOfBinding,
        thenable: Option<check::ThenableTarget>,
        span: oxc_span::Span,
    ) -> Result<(h::Binding, h::Stmt)> {
        // Why the element may be `undefined` where the bound value may be: an array of
        // `Promise<T> | undefined` holds it beside cells, and there is no cell to read.
        let promise = h::ValueType {
            undefined: binding.declared.undefined,
            ..h::ValueType::builtin(h::BuiltinKind::Promise)
        };
        let element = if let Some(target) = thenable {
            let h::ThenableDispatch::Object { shape, .. } = target.dispatch else {
                typeudon_hir::bail_unsupported!(
                    "a for-await element requires its checked nominal carrier"
                );
            };
            h::ValueType::object(shape)
        } else {
            promise
        };
        let item = h::Binding {
            generated: true,
            ..self.binding(&format!("element {}#", span.start), element, false)
        };
        let value = std::mem::replace(binding, h::ForOfBinding::new(item.clone())).into_binding();
        let ty = value.declared;
        let parameter = self.binding("promise#", promise, false);
        let held = self.read(&parameter, span);
        let cell = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseCellValue(
                    ty,
                    h::CellRead::Awaited,
                )),
                receiver: Some(Box::new(held)),
                arguments: Vec::new(),
            },
            span,
        );
        let waited = self.synthetic(h::ExprKind::Await(Box::new(cell)), span);
        let answer = self.synthetic_statement(h::StmtKind::Return(Some(waited)), span);
        let mut statements = Vec::new();
        if promise.undefined {
            // The same two jobs as a settled cell takes.
            let held = self.read(&parameter, span);
            let absent = self.literal(h::Literal::Undefined, span);
            let test = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(held),
                    right: Box::new(absent),
                },
                span,
            );
            let nothing = self.literal(h::Literal::Undefined, span);
            let nothing = self.synthetic(h::ExprKind::Await(Box::new(nothing)), span);
            let early = self.synthetic_statement(h::StmtKind::Return(Some(nothing)), span);
            statements.push(self.synthetic_statement(
                h::StmtKind::If {
                    test,
                    yes: Box::new(early),
                    no: None,
                },
                span,
            ));
        }
        statements.push(answer);
        let function = self.reserve_deferred_callable()?;
        let step = h::Function {
            id: function,
            is_async: true,
            kind: h::CallableKind::FreeFunction,
            parameters: vec![h::Parameter {
                binding: parameter.id,
                name: parameter.name.clone(),
                ty: parameter.declared,
                initialization: h::ParameterInit::Required,
                stable_reference: false,
            }],
            return_kind: h::ReturnKind::Value(ty),
            body: h::Block {
                bindings: Vec::new(),
                statements,
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        self.behaviour_calls.insert(
            ("<for await step>".to_owned(), function.0.to_string()),
            calls::BehaviourCallFunction { function: step },
        );
        let mut argument = self.read(&item, span);
        if let Some(target) = thenable {
            let adopted = self.adopted_thenable(target, argument, None)?;
            argument = self.synthetic(adopted, span);
        }
        let call = self.synthetic(Self::helper_call(function, vec![argument]), span);
        let waited = self.synthetic(h::ExprKind::Await(Box::new(call)), span);
        let declare = self.declare(&value, waited, span);
        Ok((value, declare))
    }

    fn set_flag(&mut self, flag: &h::Binding, value: bool, span: oxc_span::Span) -> h::Stmt {
        let value = self.literal(h::Literal::Boolean(value), span);
        self.assign(flag, value, span)
    }

    fn when_all(
        &mut self,
        test: h::Expr,
        statements: Vec<h::Stmt>,
        span: oxc_span::Span,
    ) -> h::Stmt {
        let yes = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements,
            }),
            span,
        );
        self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(yes),
                no: None,
            },
            span,
        )
    }

    /// Clears the flag before each `continue` of this loop, which closes nothing. A `finally`
    /// may replace that jump, so the flag is set while one runs and put back only when it
    /// completes normally. Why not the jumps of a loop inside: they stay in the body.
    fn lower_completions(
        &mut self,
        closing: &h::Binding,
        statement: &mut h::Stmt,
        span: oxc_span::Span,
    ) {
        match &mut statement.kind {
            h::StmtKind::Continue => {
                let clear = self.set_flag(closing, false, span);
                let leave = self.synthetic_statement(h::StmtKind::Continue, span);
                statement.kind = h::StmtKind::Block(h::Block {
                    bindings: Vec::new(),
                    statements: vec![clear, leave],
                });
            }
            h::StmtKind::Block(block) => self.lower_block(closing, block, span),
            h::StmtKind::If { yes, no, .. } => {
                self.lower_completions(closing, yes, span);
                if let Some(no) = no {
                    self.lower_completions(closing, no, span);
                }
            }
            h::StmtKind::Switch { cases, .. } => {
                for statement in cases.iter_mut().flat_map(|case| &mut case.body) {
                    self.lower_completions(closing, statement, span);
                }
            }
            h::StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch) {
                    self.lower_block(closing, block, span);
                }
                if let Some(finalizer) = finalizer {
                    self.lower_block(closing, finalizer, span);
                    self.set_while(closing, finalizer, span);
                }
            }
            _ => {}
        }
    }

    fn lower_block(&mut self, closing: &h::Binding, block: &mut h::Block, span: oxc_span::Span) {
        for statement in &mut block.statements {
            self.lower_completions(closing, statement, span);
        }
    }

    fn set_while(&mut self, closing: &h::Binding, block: &mut h::Block, span: oxc_span::Span) {
        let saved = self.binding(
            &format!("saved {}#{}", closing.id.0, block.statements.len()),
            h::ValueType::plain(h::ScalarKind::Boolean),
            true,
        );
        let read = self.read(closing, span);
        let keep = self.declare(&saved, read, span);
        let set = self.set_flag(closing, true, span);
        let back = self.read(&saved, span);
        let restore = self.assign(closing, back, span);
        block.statements.splice(0..0, [keep, set]);
        block.statements.push(restore);
        block.bindings.push(saved);
    }
}

/// Whether the walk of a `for-of` is over a Map or Set whose elements are Promises.
fn walks_promises(iterable: &h::Expr) -> bool {
    let h::ExprKind::Call {
        target: h::CallTarget::Host(h::HostCall::MapLoop(kind, projection, _)),
        ..
    } = &iterable.kind
    else {
        return false;
    };
    let ty = match projection {
        h::MapProjection::Keys => kind.key_type(),
        h::MapProjection::Values => kind.value_type(),
    };
    ty.payload == Some(h::PayloadKind::Builtin(h::BuiltinKind::Promise))
}
