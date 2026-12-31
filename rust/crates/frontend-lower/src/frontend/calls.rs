use super::*;
use crate::check::SourceOffset;
use oxc_allocator::UnstableAddress;
use std::ops::ControlFlow;
use typeudon_frontend_registration::site::Site;

fn sole_promise_handler_return<'a>(
    body: &'a oxc_ast::ast::FunctionBody<'a>,
) -> Option<&'a oxc_ast::ast::Expression<'a>> {
    let [Statement::ReturnStatement(ret)] = body.statements.as_slice() else {
        return None;
    };
    ret.argument.as_ref()
}

/// What `call_target` resolves: where a call goes and where its receiver comes from.
struct Callee {
    target: h::CallTarget,
    receiver: Option<Box<h::Expr>>,
    /// The receiver is the first argument, not an expression of the member's object.
    static_receiver: bool,
    scheduled_event: Option<(usize, String)>,
}

/// The literal a `test` or `exec` is lowered for: as written, or the one a constant holds.
#[derive(Clone, Copy)]
struct LiteralPattern<'p> {
    raw: Option<&'p str>,
    span: oxc_span::Span,
    compiled: &'p typeudon_frontend_regexp::regexp_program::Compiled,
}

impl Builder<'_> {
    /// [`Self::promise_handler`] for the rejection side.
    fn rejection_handler(&mut self, arg: &Argument<'_>) -> Result<Option<Box<h::PromiseHandler>>> {
        // Why an async arrow's reason takes no type: its body reads the caught value, which
        // nothing proves to have the type written here, and a member read of another value halts.
        if let Some(Expression::ArrowFunctionExpression(arrow)) =
            arg.as_expression().map(Expression::without_parentheses)
            && arrow.r#async
        {
            typeudon_hir::ensure_supported!(
                arrow.params.items.iter().all(|parameter| {
                    parameter.type_annotation.as_ref().is_none_or(|annotation| {
                        matches!(annotation.type_annotation, TSType::TSUnknownKeyword(_))
                    })
                }),
                "an async rejection handler takes its reason as `unknown` or without a type"
            );
        }
        self.promise_handler(arg, true)
    }

    fn promise_handler(
        &mut self,
        arg: &Argument<'_>,
        rejected: bool,
    ) -> Result<Option<Box<h::PromiseHandler>>> {
        let Some(mut expression) = arg.as_expression() else {
            typeudon_hir::bail_unsupported!("Promise callbacks currently require arrow functions")
        };
        while let Expression::ParenthesizedExpression(parenthesized) = expression {
            expression = &parenthesized.expression;
        }
        match expression {
            Expression::NullLiteral(_) => return Ok(None),
            Expression::Identifier(name)
                if self.checked.references.undefined_references.contains(
                    &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
                ) =>
            {
                return Ok(None);
            }
            Expression::UnaryExpression(value)
                if value.operator == oxc_syntax::operator::UnaryOperator::Void
                    && matches!(value.argument, Expression::NumericLiteral(_)) =>
            {
                return Ok(None);
            }
            _ => {}
        }
        let Expression::ArrowFunctionExpression(arrow) = expression else {
            typeudon_hir::bail_unsupported!("Promise callbacks currently require arrow functions")
        };
        typeudon_hir::ensure_supported!(
            arrow.type_parameters.is_none(),
            "a generic Promise callback is unsupported"
        );
        typeudon_hir::ensure_supported!(
            arrow.params.rest.is_none() && arrow.params.items.len() <= 1,
            "a Promise callback takes at most one plain parameter"
        );
        let signature = self
            .checked
            .host_calls
            .promise_callbacks
            .get(&Site::of_oxc_arrow(arrow))
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject("Promise callback lacks supported signature")
            })?
            .clone();
        anyhow::ensure!(
            signature.parameters.len() == arrow.params.items.len(),
            "callback parameter mismatch"
        );
        let result = match signature.return_kind {
            check::ReturnKind::Void => h::ReturnKind::Void,
            check::ReturnKind::Value(value) => h::ReturnKind::Value(value),
            check::ReturnKind::Async(None) => h::ReturnKind::Void,
            check::ReturnKind::Async(Some(value)) => h::ReturnKind::Value(value),
        };
        let outer: HashSet<_> = self
            .scopes
            .iter()
            .flat_map(|scope| scope.values().map(|binding| binding.id))
            .collect();
        self.scopes.push(HashMap::default());
        let mut parameters = Vec::new();
        for (parameter, ty) in arrow.params.items.iter().zip(&signature.parameters) {
            let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                typeudon_hir::bail_unsupported!("callback destructuring unsupported")
            };
            typeudon_hir::ensure_supported!(
                !parameter.optional
                    && parameter.initializer.is_none()
                    && parameter.decorators.is_empty(),
                "callback optional and default parameters unsupported"
            );
            let binding = self.binding(name.name.as_str(), ty.ty, true);
            anyhow::ensure!(
                self.scopes
                    .last_mut()
                    .unwrap()
                    .insert(name.name.to_string(), binding.clone())
                    .is_none(),
                "duplicate callback parameter"
            );
            parameters.push(binding);
        }
        let site = Site::of_oxc_arrow(arrow);
        if let Some(&ty) = self.checked.deferred_reason_claims.get(&site) {
            typeudon_hir::ensure_supported!(
                rejected && parameters.len() == 1,
                "a deferred rejection reason claim lost its actual rejection parameter"
            );
            typeudon_hir::ensure_supported!(
                self.deferred_reason_claims
                    .insert(site, (parameters[0].id, ty))
                    .is_none(),
                "a deferred rejection reason claim has ambiguous lowered handler occurrences"
            );
        }
        if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
            typeudon_hir::ensure_supported!(
                typeudon_frontend_registration::shared::directives_are_inert(&body.directives),
                "callback directives unsupported"
            );
        }
        let previous_reason = std::mem::replace(
            &mut self.rejection_parameter,
            rejected
                .then(|| parameters.first().map(|binding| binding.id))
                .flatten(),
        );
        let (body, asynchronous) = if arrow.r#async {
            let (body, locals) = self.async_callback_body(&arrow.body, result, arrow.span)?;
            (body, Some(locals))
        } else {
            (self.handler_body(&arrow.body, arrow.span)?, None)
        };
        self.rejection_parameter = previous_reason;
        self.scopes.pop();
        let (captures, captures_caught, captures_this) = captures::handler(&body, &outer);
        let snapshots = self.handler_snapshots(arrow.span);
        Ok(Some(Box::new(h::PromiseHandler {
            parameters,
            captures,
            snapshots,
            captures_caught,
            captures_this,
            thenable_free_source: self
                .checked
                .host_calls
                .thenable_free_callbacks
                .contains(&Site::of_oxc_arrow(arrow)),
            return_kind: result,
            asynchronous,
            body,
        })))
    }
    /// `PromiseHandler::snapshots` of the handler at `span`.
    pub(super) fn handler_snapshots(&self, span: oxc_span::Span) -> Vec<h::BindingId> {
        let key = typeudon_frontend_registration::check::SourceSpan {
            start: span.start,
            end: span.end,
        };
        let Some(names) = self.checked.function_tags.handler_snapshots.get(&key) else {
            return Vec::new();
        };
        names
            .iter()
            .filter_map(|name| self.scopes.iter().rev().find_map(|scope| scope.get(name)))
            .map(|binding| binding.id)
            .collect()
    }
    /// The body of a callback; the statements an expression needs before its value make a block.
    fn handler_body(
        &mut self,
        body: &ArrowFunctionBody<'_>,
        span: oxc_span::Span,
    ) -> Result<h::PromiseHandlerBody> {
        let expression = match body {
            ArrowFunctionBody::FunctionBody(body) => {
                if let Some(expression) = sole_promise_handler_return(body) {
                    expression
                } else {
                    // A handler's `return` is its own, not that of a callback being expanded here.
                    let outer = self.callback_return.take();
                    let block = self.block(&body.statements);
                    self.callback_return = outer;
                    return Ok(h::PromiseHandlerBody::Block(block?));
                }
            }
            expression => expression.to_expression(),
        };
        let (mut block, value) = self.block_with_tail(&[], Some(expression))?;
        Ok(match value {
            Some(value) if block.bindings.is_empty() && block.statements.is_empty() => {
                h::PromiseHandlerBody::Expression(Box::new(value))
            }
            value => {
                block
                    .statements
                    .push(self.synthetic_statement(h::StmtKind::Return(value), span));
                h::PromiseHandlerBody::Block(block)
            }
        })
    }
    /// The body of an async arrow, lowered as that of an async method: its returns, `try`
    /// statements and adoption flags belong to it and not to the enclosing function.
    pub(super) fn async_callback_body(
        &mut self,
        body: &ArrowFunctionBody<'_>,
        result: h::ReturnKind,
        span: oxc_span::Span,
    ) -> Result<(h::PromiseHandlerBody, Vec<h::Binding>)> {
        let saved_return = std::mem::replace(&mut self.body_return, result);
        let saved_finalizing = std::mem::take(&mut self.finalizing);
        let saved_tries = std::mem::take(&mut self.tries);
        let saved_adoption = self.adoption.take();
        let saved_returned = std::mem::take(&mut self.returned);
        let saved_locals = std::mem::take(&mut self.tag_receivers);
        // Why a sole `return` stays one here: it is what adopts a Promise.
        let lowered = match body {
            ArrowFunctionBody::FunctionBody(body) => {
                let outer = self.callback_return.take();
                let block = self.block(&body.statements);
                self.callback_return = outer;
                block.map(h::PromiseHandlerBody::Block)
            }
            _ => self.handler_body(body, span),
        }
        .map(|lowered| {
            let h::PromiseHandlerBody::Block(mut block) = lowered else {
                return lowered;
            };
            // As for a method: a path the checker accepts without a `return`.
            if let h::ReturnKind::Value(kind) = result
                && !kind.accepts(h::ValueType::UNDEFINED)
                && !matches!(
                    block.statements.last().map(|statement| &statement.kind),
                    Some(h::StmtKind::Return(_) | h::StmtKind::Throw(_))
                )
            {
                let end = self.dead_path_end(span);
                block.statements.push(end);
            }
            h::PromiseHandlerBody::Block(self.with_adoption_flag(block, span))
        });
        self.body_return = saved_return;
        self.finalizing = saved_finalizing;
        self.tries = saved_tries;
        self.adoption = saved_adoption;
        self.returned = saved_returned;
        let locals = std::mem::replace(&mut self.tag_receivers, saved_locals);
        Ok((lowered?, locals))
    }
    /// A call, and for the call a `JSON.stringify` takes to make the object it writes: the call
    /// must run the function the registration named. Why here and not in the checker: the lowering
    /// resolves every call (overrides, function values, assignments to a member), so what it
    /// emitted is what runs, and no second proof over the program text is needed.
    pub(super) fn call(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::ExprKind> {
        let kind = self.lowered_call(c, chain, receiver_operation)?;
        if let Some(function) = self
            .checked
            .host_calls
            .json_made_calls
            .get(&Site::of_oxc_call(c))
        {
            typeudon_hir::ensure_supported!(
                matches!(
                    &kind,
                    h::ExprKind::Call { target: h::CallTarget::Project { function: run, .. }, .. }
                        if run == function
                ),
                "JSON.stringify of the object a call makes requires the call to run that function and no other"
            );
        }
        Ok(kind)
    }
    fn lowered_call(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::ExprKind> {
        if let Some(split) = self.correlated_key_call(c, chain)? {
            return Ok(split);
        }
        if self
            .checked
            .regexp_value_call_constructions
            .contains(&Site::of_oxc_call(c))
            && !chain
            && !c.optional
            && let Some(kind) = self.regexp_value_constructor_call(&c.arguments, c.span)?
        {
            return Ok(kind);
        }
        let resolver_site =
            typeudon_frontend_registration::site::InstancePosition::from_oxc(c.span.start);
        if let Some(&resolver) = self.executor_calls.get(&resolver_site) {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && c.type_arguments.is_none(),
                "Promise executor resolving functions must be called directly"
            );
            // The resolving parameter holds the cell, in the executor and in a function that
            // captures it.
            let receiver = self.expr(&c.callee)?;
            let mut arguments = self.arguments(&c.arguments)?;
            if resolver.rejected {
                self.authored_raises.insert((c.span.start, c.span.end));
            }
            if let Some(&adoption) = self
                .checked
                .host_calls
                .executor_adoptions
                .get(&resolver_site)
            {
                let value = arguments
                    .pop()
                    .ok_or_else(|| anyhow::anyhow!("an adopting call has an argument"))?;
                let lock = self.expr(&c.callee)?;
                let adopter = match adoption {
                    check::Adoption::Promise(ty) => h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::PromiseAdopt(ty)),
                        receiver: Some(Box::new(value)),
                        arguments: vec![lock],
                    },
                    check::Adoption::Thenable(target) => {
                        self.adopted_thenable(target, value, Some(lock))?
                    }
                };
                let adopter = self.synthetic(adopter, c.span);
                return Ok(h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseExecutorAdopt),
                    receiver: Some(Box::new(receiver)),
                    arguments: vec![adopter],
                });
            }
            return Ok(h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseExecutorSettle {
                    rejected: resolver.rejected,
                    later: resolver.later,
                    held: self
                        .checked
                        .host_calls
                        .executor_resolves
                        .get(&resolver_site)
                        .copied(),
                }),
                receiver: Some(Box::new(receiver)),
                arguments,
            });
        }
        // The receiver chain is checked here too: a parenthesized receiver is not lowered before
        // its method is refused for another reason.
        let mut receiver = Some(c);
        while let Some(call) = receiver {
            typeudon_hir::ensure_supported!(
                !self
                    .checked
                    .arrays
                    .untyped_array_calls
                    .contains(&Site::of_oxc_span(call.span)),
                "{}",
                check::UNTYPED_ARRAY_CALL
            );
            receiver = match call.callee.get_inner_expression() {
                Expression::StaticMemberExpression(member) => {
                    match member.object.get_inner_expression() {
                        Expression::CallExpression(inner) => Some(inner),
                        _ => None,
                    }
                }
                _ => None,
            };
        }
        // The resolution of a Promise is that Promise, lowered whole: its operand has packed its
        // own rest arguments.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .host_calls
                .promise_identity_calls
                .contains(&Site::of_oxc(member))
        {
            let argument = c.arguments[0]
                .as_expression()
                .ok_or_else(|| anyhow::anyhow!("Promise.resolve value is not an expression"))?;
            let value = self.expr(argument)?;
            if !self
                .checked
                .host_calls
                .absent_identity_calls
                .contains(&Site::of_oxc(member))
            {
                return Ok(value.kind);
            }
            // With no cell to be, `Promise.resolve(undefined)` makes one.
            let settled = self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseResolve(None)),
                    receiver: None,
                    arguments: Vec::new(),
                },
                c.span,
            );
            return Ok(h::ExprKind::Logical {
                operator: h::LogicalOperator::Coalesce,
                left: Box::new(value),
                right: Box::new(settled),
            });
        }
        // A call nested in the arguments has spreads of its own.
        let outer = std::mem::take(&mut self.spreads);
        let outer_expanded = std::mem::take(&mut self.tuple_spread_expanded);
        let lowered = self.call_unpacked(c, chain, receiver_operation);
        let spreads = std::mem::replace(&mut self.spreads, outer);
        let expanded = std::mem::replace(&mut self.tuple_spread_expanded, outer_expanded);
        let mut kind = lowered?;
        typeudon_hir::ensure_supported!(
            !expanded
                || matches!(
                    &kind,
                    h::ExprKind::Call {
                        target: h::CallTarget::Project { .. },
                        ..
                    }
                ),
            "spread arguments are unsupported: pass the elements one by one, or spread into a rest parameter"
        );
        if let h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::ArraySlice),
            ..
        } = &kind
            && let Expression::StaticMemberExpression(member) = &c.callee
            && self.is_array_rest_slice(member)
        {
            // A rest element holds `undefined` where the array has a hole, and `slice` keeps the
            // hole, so the tail is copied; the backend refuses a copy of an array that may have
            // holes.
            let tail = self.synthetic(kind, c.span);
            kind = h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArrayCopy),
                receiver: Some(Box::new(tail)),
                arguments: Vec::new(),
            };
        }
        let mut spreads = spreads.into_iter().peekable();
        // The arguments from the rest parameter's position on are the elements of its array, and
        // a spread argument contributes the elements of its own.
        if let h::ExprKind::Call {
            target: h::CallTarget::Project { function, .. },
            arguments,
            ..
        } = &mut kind
            && let Some(&(position, element)) = self.rest_parameters.get(function)
        {
            // The checked receiver was emitted as the first fixed argument. Packing
            // the tail must preserve that exact read, including tuple-expanded calls.
            typeudon_hir::ensure_supported!(
                receiver_operation.is_none() || position > 0,
                "a receiver initialization requires its first fixed argument"
            );
            // A parameter before the rest that the call leaves out reads as `undefined`, which
            // is what keeps the packed array at the rest parameter's position.
            while arguments.len() < position {
                arguments.push(self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), c.span));
            }
            let extra = arguments.split_off(position);
            let mut items = Vec::with_capacity(extra.len());
            for (offset, argument) in extra.into_iter().enumerate() {
                match spreads.next_if(|(at, _)| *at == position + offset) {
                    Some((_, array)) => {
                        // Why a copy first: a hole of the source is an explicit `undefined` in
                        // the rest array in Node, which a spread that keeps the hole would not
                        // give. The copy `Array.from` makes is refused by the backend for an
                        // array that may have holes, so only a source without them passes.
                        let dense = self.synthetic(
                            h::ExprKind::Call {
                                target: h::CallTarget::Host(h::HostCall::ArrayCopy),
                                receiver: Some(Box::new(array)),
                                arguments: Vec::new(),
                            },
                            c.span,
                        );
                        items.push(h::ArrayItem::Spread(dense));
                    }
                    None => items.push(h::ArrayItem::Element(argument)),
                }
            }
            typeudon_hir::ensure_supported!(
                spreads.peek().is_none(),
                "a spread argument fills a rest parameter only: it cannot stand for fixed parameters"
            );
            let packed = self.synthetic(h::ExprKind::Array { element, items }, c.span);
            arguments.push(packed);
        }
        typeudon_hir::ensure_supported!(
            spreads.peek().is_none(),
            "spread arguments are unsupported: pass the elements one by one, or spread into a rest parameter"
        );
        Ok(kind)
    }
    fn call_unpacked(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::ExprKind> {
        // The base declares no constructor, so nothing runs; one that opens the constructor is
        // dropped with its statement instead.
        if matches!(c.callee, Expression::Super(_))
            && self
                .checked
                .project_calls
                .super_constructors
                .get(&SourceOffset(c.span.start))
                == Some(&None)
        {
            return Ok(h::ExprKind::Literal(h::Literal::Undefined));
        }
        if let Expression::StaticMemberExpression(member) = &c.callee
            && let Some(assign) = self
                .checked
                .object_facts
                .object_assigns
                .get(&Site::of_oxc_span(c.span))
                .cloned()
        {
            return self.object_assign(c, member, &assign);
        }
        // Why the receiver is checked: a fact is keyed by the start of its call, which
        // `parseFloat(text).toFixed(2)` shares with the outer call, so the outer call would take
        // the lowering that the call at its receiver registered.
        let on_call_at_same_start = starts_on_inner_call(c);
        typeudon_hir::ensure_supported!(
            self.hoisted.contains_key(&callbacks::hoist_key(c))
                || !matches!(&c.callee, Expression::StaticMemberExpression(member)
                if self.checked.host_calls.array_iterator_calls.contains_key(&Site::of_oxc(member))),
            "an iterator of an array is walked by `for...of`, a spread in an array literal or as the only argument of `push`, `Array.from` or `new Set`, and keys or entries are taken before anything else in the statement has an effect"
        );
        if let Some(kind) = self.typed_array_and_string_builder_calls(c, chain)? {
            return Ok(kind);
        }
        if let Some(kind) = self.string_and_array_helper_calls(c, chain)? {
            return Ok(kind);
        }
        if let Some(kind) =
            self.hoisted_object_keys_and_parse_calls(c, chain, on_call_at_same_start)?
        {
            return Ok(kind);
        }
        if let Some(kind) = self.promise_member_calls(c, chain)? {
            return Ok(kind);
        }
        if let Some(kind) = self.view_and_list_calls(c, chain)? {
            return Ok(kind);
        }
        if let Some(kind) = self.array_conversion_calls(c, chain, on_call_at_same_start)? {
            return Ok(kind);
        }
        let Callee {
            target,
            mut receiver,
            static_receiver,
            scheduled_event,
        } = match self.call_target(c, chain)? {
            ControlFlow::Break(done) => return Ok(done),
            ControlFlow::Continue(callee) => callee,
        };
        let skipped = match &target {
            h::CallTarget::Host(host) => Self::external_class_argument(*host).map(|(at, _)| at),
            _ => None,
        };
        if let h::CallTarget::Host(h::HostCall::Math(
            extremum @ (h::MathIntrinsic::Max | h::MathIntrinsic::Min),
        )) = target
            && c.arguments.iter().any(Argument::is_spread)
        {
            return self.spread_extremum(extremum, c);
        }
        let mut arguments = self.arguments_except(&c.arguments, skipped)?;
        if let Some((position, label)) = scheduled_event {
            arguments[position].kind = h::ExprKind::Literal(h::Literal::String(label));
        }
        if self.is_set_add(c) {
            // `Set.add(x)` is `set(x, true)` of the shared representation.
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            arguments.push(h::Expr {
                id,
                origin: Self::origin(c.span),
                kind: h::ExprKind::Literal(h::Literal::Boolean(true)),
            });
        }
        if static_receiver {
            receiver = Some(Box::new(arguments.remove(0)));
        }
        // Why only the global `isNaN` and `isFinite`: they convert their argument to a number
        // first (an absent one reads as NaN, a null one as 0), and the `Number` forms do not.
        if self
            .checked
            .host_calls
            .global_predicate_calls
            .contains_key(&Site::of_oxc_call(c))
            && let Some(argument) = arguments.pop()
        {
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            arguments.push(h::Expr {
                id,
                origin: argument.origin,
                kind: h::ExprKind::Unary {
                    operator: h::UnaryOperator::UnaryPlus,
                    argument: Box::new(argument),
                },
            });
        }
        if let h::CallTarget::Host(h::HostCall::Math(
            composed @ (h::MathIntrinsic::Cbrt
            | h::MathIntrinsic::Log2
            | h::MathIntrinsic::Expm1
            | h::MathIntrinsic::Log1p
            | h::MathIntrinsic::Asinh
            | h::MathIntrinsic::Acosh
            | h::MathIntrinsic::Atanh),
        )) = target
        {
            // Why a helper: Udon exposes no `System.Math` extern for these, so each is a textbook
            // composition of the ones it has, written in `math_text.ts`.
            let Some(&(_, function)) = self
                .math_composed
                .iter()
                .find(|(intrinsic, _)| *intrinsic == composed)
            else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_MATH_COMPOSED,
                ));
            };
            return Ok(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            });
        }
        if let h::CallTarget::Host(h::HostCall::Math(
            extremum @ (h::MathIntrinsic::Max | h::MathIntrinsic::Min),
        )) = target
        {
            return Ok(self.fold_extremum(extremum, arguments, c.span));
        }
        if let Some(operation) = self
            .normalized
            .receiver_initialization(c.unstable_address())
        {
            let h::ReceiverInitializationOperation::ProjectBase(expected) = operation.operation
            else {
                typeudon_hir::bail_unsupported!(
                    "a checked receiver call requires its selected base operation"
                );
            };
            typeudon_hir::ensure_supported!(
                !chain
                    && receiver.is_none()
                    && target
                        == (h::CallTarget::Project {
                            function: expected,
                            kind: h::CallableKind::FreeFunction,
                            shape: None,
                        })
                    && arguments
                        .first()
                        .is_some_and(|value| self.is_initializing_receiver(value))
                    && self
                        .active_receiver_initializer
                        .is_some_and(|(owner, _)| owner == operation.owner)
                    && Site::of_oxc_span(c.span) == operation.site
                    && receiver_operation.replace(operation).is_none(),
                "the checked super call requires its actual base and receiver"
            );
        }
        Ok(h::ExprKind::Call {
            target,
            receiver,
            arguments,
        })
    }

    /// Lowers typed arrays and the compiler-owned string builders; `None` when the call is none of them.
    fn typed_array_and_string_builder_calls(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        // `Uint16Array.of(a, b)`: the array holds exactly its arguments.
        if let Some(&kind) = self
            .checked
            .arrays
            .typed_array_literals
            .get(&Site::of_oxc_span(c.span))
        {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && c.type_arguments.is_none(),
                "a typed array `of` takes plain arguments"
            );
            return Ok(Some(h::ExprKind::New {
                target: h::NewTarget::TypedArrayLiteral(kind),
                arguments: self.arguments(&c.arguments)?,
            }));
        }
        // `target.set(source.subarray(begin, end), offset)`: a `subarray` is a view onto the source
        // bytes, which no value here can be, so the copy is lowered with the view's bounds instead.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .host_calls
                .typed_array_set_calls
                .contains(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && !member.optional && c.type_arguments.is_none(),
                "Uint8Array.set takes a Uint8Array and an optional offset"
            );
            let target = self.expr(&member.object)?;
            let mut source_arguments = Vec::new();
            let source = match c.arguments.first().and_then(Argument::as_expression) {
                Some(Expression::CallExpression(view))
                    if let Expression::StaticMemberExpression(view_member) = &view.callee
                        && self
                            .checked
                            .host_calls
                            .typed_array_subarray_calls
                            .contains(&Site::of_oxc(view_member)) =>
                {
                    typeudon_hir::ensure_supported!(
                        !view.optional
                            && !view_member.optional
                            && view.type_arguments.is_none()
                            && view.arguments.len() <= 2,
                        "Uint8Array.subarray takes a begin and an optional end"
                    );
                    // The receiver is evaluated before the bounds, as in a call.
                    let receiver = self.expr(&view_member.object)?;
                    for argument in &view.arguments {
                        let argument = argument.as_expression().ok_or_else(|| {
                            typeudon_hir::Unsupported::reject(
                                "Uint8Array.subarray takes plain arguments".to_string(),
                            )
                        })?;
                        source_arguments.push(self.expr(argument)?);
                    }
                    receiver
                }
                Some(source) => self.expr(source)?,
                None => typeudon_hir::bail_unsupported!("Uint8Array.set takes a source"),
            };
            let offset = match c.arguments.get(1) {
                Some(argument) => {
                    Some(self.expr(argument.as_expression().ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "Uint8Array.set takes plain arguments".to_string(),
                        )
                    })?)?)
                }
                None => None,
            };
            let mut arguments = vec![source];
            let mut source_arguments = source_arguments.into_iter();
            for _ in 0..2 {
                let argument = match source_arguments.next() {
                    Some(argument) => argument,
                    None => self.literal(h::Literal::Undefined, c.span),
                };
                arguments.push(argument);
            }
            arguments.push(match offset {
                Some(offset) => offset,
                None => self.literal(h::Literal::Undefined, c.span),
            });
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::TypedArraySet),
                receiver: Some(Box::new(target)),
                arguments,
            }));
        }
        // `String.fromCodePoint(code)` and `String.fromCharCode(...codes)`: a call of the
        // compiler-owned helper with the argument.
        if let Expression::StaticMemberExpression(member) = &c.callee {
            let at = Site::of_oxc(member);
            let host_calls = &self.checked.host_calls;
            let helper = if host_calls.string_from_code_point_calls.contains(&at) {
                Some(self.string_code_point)
            } else if host_calls.string_from_char_codes_calls.contains(&at) {
                Some(self.string_char_codes)
            } else {
                None
            };
            if let Some(helper) = helper {
                typeudon_hir::ensure_supported!(
                    !chain && !c.optional && !member.optional && c.type_arguments.is_none(),
                    "String.fromCodePoint and fromCharCode take a plain call"
                );
                let Some(function) = helper else {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_STRING_CODE_POINTS,
                    ));
                };
                let argument = match &c.arguments[0] {
                    Argument::SpreadElement(spread) => self.expr(&spread.argument)?,
                    other => self.expr(other.as_expression().ok_or_else(|| {
                        typeudon_hir::Unsupported::reject("unsupported argument".to_string())
                    })?)?,
                };
                return Ok(Some(h::ExprKind::Call {
                    target: h::CallTarget::Project {
                        function,
                        kind: h::CallableKind::FreeFunction,
                        shape: None,
                    },
                    receiver: None,
                    arguments: vec![argument],
                }));
            }
        }
        // `text.padStart(length, fill)` and `padEnd`: a call of the compiler-owned helper with the
        // receiver first, the fill (a space when it is not written) and which end is padded.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && let Some(&start) = self
                .checked
                .host_calls
                .string_pad_calls
                .get(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && !member.optional
                    && c.type_arguments.is_none()
                    && (1..=2).contains(&c.arguments.len()),
                "padStart and padEnd take a length and optionally a fill string"
            );
            let Some(function) = self.string_pad else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_STRING_PAD,
                ));
            };
            let mut arguments = vec![self.expr(&member.object)?];
            arguments.extend(self.arguments(&c.arguments)?);
            if c.arguments.len() == 1 {
                let space = self.synthetic(
                    h::ExprKind::Literal(h::Literal::String(" ".to_owned())),
                    c.span,
                );
                arguments.push(space);
            }
            let end = self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(start)), c.span);
            arguments.push(end);
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            }));
        }
        Ok(None)
    }

    /// Lowers string and array calls lowered through compiler-owned helpers; `None` when the call is none of them.
    fn string_and_array_helper_calls(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        // Why refused: the host's `String.Normalize` is not specified to give the text ECMAScript's
        // `normalize` does, and embedding Unicode tables would put third-party
        // data into every compiled program.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .host_calls
                .string_normalize_calls
                .contains(&Site::of_oxc(member))
        {
            return Err(typeudon_hir::Unsupported::reject(
                typeudon_hir::STRING_NORMALIZE_REFUSED,
            ));
        }
        // Why `===`: SameValue differs from it only for numbers, and the checker admits this
        // call only when no operand can be one.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .host_calls
                .object_is_strict_calls
                .contains(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && !member.optional
                    && c.type_arguments.is_none()
                    && c.arguments.len() == 2,
                "Object.is takes two values"
            );
            let mut operands = self.arguments(&c.arguments)?.into_iter();
            let (Some(left), Some(right)) = (operands.next(), operands.next()) else {
                typeudon_hir::bail_unsupported!("Object.is takes two values");
            };
            return Ok(Some(h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictEquality,
                left: Box::new(left),
                right: Box::new(right),
            }));
        }
        // Why a helper: SameValue tells `+0` from `-0` and takes `NaN` for itself, which no
        // single comparison of the backend does.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .host_calls
                .object_is_number_calls
                .contains(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && !member.optional
                    && c.type_arguments.is_none()
                    && c.arguments.len() == 2,
                "Object.is takes two numbers"
            );
            let Some(function) = self.object_is_number else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_OBJECT_IS_NUMBER,
                ));
            };
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments: self.arguments(&c.arguments)?,
            }));
        }
        // Why a helper: `replace` expands `$&` and its relatives in the replacement, which a
        // variable replacement does not say whether it holds.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .host_calls
                .string_replace_calls
                .contains(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && !member.optional
                    && c.type_arguments.is_none()
                    && c.arguments.len() == 2,
                "replace takes a string and a replacement string"
            );
            let Some(function) = self.string_replace else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_STRING_REPLACE,
                ));
            };
            let mut arguments = vec![self.expr(&member.object)?];
            arguments.extend(self.arguments(&c.arguments)?);
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            }));
        }
        // Why a helper and not split and join: `replaceAll` also replaces the empty pattern at
        // both ends, and expands `$&` and its relatives in the replacement for each match.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .host_calls
                .string_replace_all_calls
                .contains(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && !member.optional && c.type_arguments.is_none(),
                "replaceAll takes a string and a replacement string"
            );
            let Some(function) = self.string_replace_all else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_STRING_REPLACE_ALL,
                ));
            };
            let mut arguments = vec![self.expr(&member.object)?];
            arguments.extend(self.arguments(&c.arguments)?);
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            }));
        }
        // Why not the backend: `flat` builds a new array from the elements of the inner ones, and
        // the helper source has no generics, so each element kind has its own.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && let Some(&kind) = self
                .checked
                .host_calls
                .array_flat_calls
                .get(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && !member.optional && c.arguments.is_empty(),
                "flat takes no depth and is not an optional call"
            );
            let helper = match kind {
                h::ScalarKind::Number => self.array_flat.numbers,
                h::ScalarKind::String => self.array_flat.strings,
                h::ScalarKind::Boolean => self.array_flat.booleans,
                _ => unreachable!("the checker registers flat for these element kinds only"),
            };
            let Some(function) = helper else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_ARRAY_FLAT,
                ));
            };
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments: vec![self.expr(&member.object)?],
            }));
        }
        // Why a helper per element kind and not a backend operation: the helper source has no
        // generics, and the array's own index read already models holes and stored undefined.
        if let Expression::StaticMemberExpression(member) = &c.callee
            && let Some(&kind) = self
                .checked
                .host_calls
                .array_at_calls
                .get(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && !member.optional
                    && c.type_arguments.is_none()
                    && c.arguments.len() == 1,
                "at takes one index and is not an optional call"
            );
            let helper =
                crate::array_at_name(kind).and_then(|name| self.array_at.get(name).copied());
            let Some(function) = helper else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_ARRAY_AT,
                ));
            };
            let mut arguments = vec![self.expr(&member.object)?];
            arguments.extend(self.arguments(&c.arguments)?);
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            }));
        }
        // Why not optional: the check reads through `?.`, and no `?.` has this lowering.
        let optional = c.optional
            || matches!(&c.callee, Expression::StaticMemberExpression(member) if member.optional);
        if !optional
            && self
                .checked
                .host_calls
                .erased_resolve_calls
                .contains(&Site::of_oxc_call(c))
            && let [argument] = c.arguments.as_slice()
            && let Some(argument) = argument.as_expression()
        {
            return Ok(Some(self.expr(argument)?.kind));
        }
        if let Expression::StaticMemberExpression(member) = &c.callee
            && let Some(&combinator) = self
                .checked
                .host_calls
                .promise_combinator_calls
                .get(&Site::of_oxc(member))
        {
            let race = combinator == check::PromiseCombinator::Race;
            if !optional
                && self
                    .checked
                    .host_calls
                    .awaited_combinator_calls
                    .contains(&Site::of_oxc(member))
            {
                let read = !self.await_unread;
                return Ok(Some(self.awaited_combinator_value(c, race, read)?.kind));
            }
            // A stored, passed or returned combinator is wrapped by `expr` into a started Promise.
            if self
                .checked
                .host_calls
                .started_async_calls
                .contains(&Site::of_oxc_call(c))
            {
                return Ok(Some(self.combinator_call(c, race, true)?.kind));
            }
            typeudon_hir::bail_unsupported!(
                "Promise.{} is not supported here: only `await Promise.{}([...])` as a statement, an initializer or a returned value, over direct calls of project async functions or an array of Promises have a lowering, and a stored Promise.{} must be a declaration, an assignment, an argument of a project function or a returned value in a function other than an async one",
                member.property.name,
                member.property.name,
                member.property.name
            );
        }
        Ok(None)
    }

    /// Lowers hoisted results, `Object.keys` and the number parsers; `None` when the call is none of them.
    fn hoisted_object_keys_and_parse_calls(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
        on_call_at_same_start: bool,
    ) -> Result<Option<h::ExprKind>> {
        if let Some(result) = self.hoisted.remove(&callbacks::hoist_key(c)) {
            return Ok(Some(h::ExprKind::Local(result)));
        }
        if let Expression::StaticMemberExpression(member) = &c.callee
            && self
                .checked
                .object_facts
                .object_keys_refused
                .contains(&typeudon_frontend_registration::site::Site::of_oxc(member))
        {
            typeudon_hir::bail_unsupported!(
                "Object.keys needs the name of a project enum of numbers, or one object of a single class or record type; the keys of any other value are not known at compile time"
            );
        }
        if let Expression::StaticMemberExpression(member) = &c.callee
            && let Some(listing) = self
                .checked
                .object_facts
                .object_key_listings
                .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                .cloned()
        {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && c.type_arguments.is_none(),
                "Object.keys takes its argument directly"
            );
            let Some(argument) = c.arguments.first().and_then(Argument::as_expression) else {
                typeudon_hir::bail_unsupported!("Object.keys takes its argument directly")
            };
            let object = self.expr(argument)?;
            return self
                .key_query(object, listing, KeyQuery::List, c.span)
                .map(Some);
        }
        if let Expression::StaticMemberExpression(member) = &c.callee
            && let Some(keys) = self
                .checked
                .object_facts
                .object_keys_calls
                .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && c.type_arguments.is_none(),
                "Object.keys takes its argument directly"
            );
            // The argument is a name, so nothing is evaluated; an enum object never changes.
            let items = keys
                .iter()
                .map(|key| {
                    let key = self.literal(h::Literal::String(key.clone()), c.span);
                    h::ArrayItem::Element(key)
                })
                .collect();
            return Ok(Some(h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::String),
                items,
            }));
        }
        if self
            .checked
            .host_calls
            .parse_int_calls
            .contains(&Site::of_oxc_call(c))
            && !on_call_at_same_start
        {
            typeudon_hir::ensure_supported!(
                matches!(c.arguments.len(), 1 | 2),
                "parseInt takes a string and an optional radix"
            );
            let (text, radix) = (&c.arguments[0], c.arguments.get(1));
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && c.type_arguments.is_none()
                    && !text.is_spread()
                    && !radix.is_some_and(Argument::is_spread),
                "parseInt takes its arguments directly"
            );
            let Some(function) = self.number_parse_int else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_NUMBER_TEXT,
                ));
            };
            let text = text
                .as_expression()
                .ok_or_else(|| anyhow::anyhow!("parseInt takes an expression"))?;
            let text = self.expr(text)?;
            // The helper applies ToInt32 and the range check, so any number is a radix.
            let radix = match radix.and_then(Argument::as_expression) {
                Some(radix) => self.expr(radix)?,
                None => self.literal(h::Literal::Number(0.0), c.span),
            };
            return Ok(Some(Self::helper_call(function, vec![text, radix])));
        }
        if self
            .checked
            .host_calls
            .parse_float_calls
            .contains(&Site::of_oxc_call(c))
            && !on_call_at_same_start
        {
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && c.type_arguments.is_none()
                    && c.arguments.len() == 1
                    && c.arguments.iter().all(|argument| !argument.is_spread()),
                "parseFloat takes one string"
            );
            // The parser is not in every program; without it this refusal makes the driver add it
            // (see `compile_with_helpers`).
            let Some(function) = self.number_parse else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_NUMBER_TEXT,
                ));
            };
            let text = c.arguments[0]
                .as_expression()
                .ok_or_else(|| anyhow::anyhow!("parseFloat takes an expression"))?;
            let text = self.expr(text)?;
            return Ok(Some(Self::helper_call(function, vec![text])));
        }
        Ok(None)
    }

    /// Lowers Promise members; `None` when the call is none of them.
    fn promise_member_calls(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        if let Expression::StaticMemberExpression(member) = &c.callee {
            if self
                .checked
                .host_calls
                .promise_catch_calls
                .contains(&Site::of_oxc(member))
            {
                typeudon_hir::ensure_supported!(
                    !chain
                        && !c.optional
                        && !member.optional
                        && c.type_arguments.is_none()
                        && c.arguments.len() <= 1,
                    "unsupported Promise.catch call"
                );
                let promise = Box::new(self.then_receiver(&member.object, member)?);
                let rejected = c
                    .arguments
                    .first()
                    .map(|arg| self.rejection_handler(arg))
                    .transpose()?
                    .flatten();
                return Ok(Some(h::ExprKind::PromiseThen {
                    promise,
                    fulfilled: None,
                    rejected,
                }));
            }
            let offset = Site::of_oxc(member);
            if let Some(&(element, nullable)) =
                self.checked.host_calls.json_stringify_scalars.get(&offset)
            {
                typeudon_hir::ensure_supported!(
                    !c.optional && c.type_arguments.is_none() && c.arguments.len() == 1,
                    "JSON.stringify takes the value directly"
                );
                let Some(value @ oxc_ast::ast::Expression::Identifier(_)) = c.arguments[0]
                    .as_expression()
                    .map(super::expressions::transparent)
                else {
                    return Err(typeudon_hir::Unsupported::reject(
                        "JSON.stringify of an expression is supported only where it is evaluated in order before its statement (not in a parameter default, field initializer or loop update)",
                    ));
                };
                return Ok(Some(self.json_scalar(value, element, nullable, c.span)?));
            }
            if let Some(&(element, rows)) =
                self.checked.host_calls.json_stringify_arrays.get(&offset)
            {
                typeudon_hir::ensure_supported!(
                    !c.optional && c.type_arguments.is_none() && c.arguments.len() == 1,
                    "JSON.stringify takes the array directly"
                );
                let helper = self.json_array_helper(element, rows)?;
                let Some(array) = c.arguments[0].as_expression() else {
                    return Err(typeudon_hir::Unsupported::reject(
                        "JSON.stringify of an expression is supported only where it is evaluated in order before its statement (not in a parameter default, field initializer or loop update)",
                    ));
                };
                let array = self.expr(array)?;
                return Ok(Some(Self::helper_call(helper, vec![array])));
            }
            if let Some(&(element, holes)) = self
                .checked
                .host_calls
                .json_stringify_null_arrays
                .get(&offset)
            {
                typeudon_hir::ensure_supported!(
                    !c.optional && c.type_arguments.is_none() && c.arguments.len() == 1,
                    "JSON.stringify takes the array directly"
                );
                let helper = self.json_nullable_array_helper(element, holes)?;
                let Some(array) = c.arguments[0].as_expression() else {
                    return Err(typeudon_hir::Unsupported::reject(
                        "JSON.stringify of an expression is supported only where it is evaluated in order before its statement (not in a parameter default, field initializer or loop update)",
                    ));
                };
                let array = self.expr(array)?;
                return Ok(Some(Self::helper_call(helper, vec![array])));
            }
            if let Some(made) = self
                .checked
                .host_calls
                .json_stringify_made_rows
                .get(&offset)
            {
                let made = made.clone();
                return Ok(Some(self.json_stringify_made_rows(c, made)?));
            }
            if let Some(made) = self.checked.host_calls.json_stringify_made.get(&offset) {
                let made = made.clone();
                return Ok(Some(self.json_stringify_made(c, made)?));
            }
            if let Some(properties) = self.checked.host_calls.json_stringify_calls.get(&offset) {
                let properties = properties.clone();
                let below = self
                    .checked
                    .host_calls
                    .json_stringify_this
                    .get(&offset)
                    .cloned();
                let text = self.json_stringify(c, &properties)?;
                if let Some(below) = below {
                    let mut written = Vec::new();
                    for (shape, properties) in below {
                        written.push((shape, self.json_stringify(c, &properties)?));
                    }
                    self.json_this.insert((c.span.start, c.span.end), written);
                }
                return Ok(Some(text));
            }
            let host_calls = &self.checked.host_calls;
            // `toFixed` defaults to no digits; the other two print as many digits as needed
            // without an argument, which the printer does not do.
            let formatted = if host_calls
                .number_to_fixed_calls
                .contains(&Site::of_oxc(member))
            {
                Some((self.number_fixed, true))
            } else if host_calls
                .number_to_radix_calls
                .contains(&Site::of_oxc(member))
                || host_calls
                    .bigint_to_radix_calls
                    .contains(&Site::of_oxc(member))
            {
                let bigint = !host_calls
                    .number_to_radix_calls
                    .contains(&Site::of_oxc(member));
                let (function, name) = if bigint {
                    (self.bigint_radix, "BigInt.prototype.toString")
                } else {
                    (self.number_radix, "Number.prototype.toString")
                };
                typeudon_hir::ensure_supported!(
                    !chain
                        && !c.optional
                        && !member.optional
                        && c.type_arguments.is_none()
                        && c.arguments.len() == 1,
                    "{name} takes its radix directly"
                );
                typeudon_hir::ensure_supported!(
                    !c.arguments[0].is_spread(),
                    "{name} takes its radix directly"
                );
                let argument = c.arguments[0]
                    .as_expression()
                    .ok_or_else(|| anyhow::anyhow!("a number format method takes an expression"))?;
                // The shared backend integer-range admission checks the radix at this
                // authenticated helper call, just as it checks the other number formats.
                let Some(function) = function else {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_NUMBER_TEXT,
                    ));
                };
                let value = self.expr(&member.object)?;
                let value = if bigint {
                    // The helper computes on the decimal text of the bigint. Why `present`:
                    // Node throws on an absent receiver, where a template would print "null".
                    self.synthetic(
                        h::ExprKind::NumberText {
                            value: Box::new(value),
                            present: true,
                            usage: h::NumberTextUsage::Value,
                        },
                        c.span,
                    )
                } else {
                    value
                };
                let radix = self.expr(argument)?;
                return Ok(Some(Self::helper_call(function, vec![value, radix])));
            } else if host_calls
                .number_to_exponential_calls
                .contains(&Site::of_oxc(member))
            {
                Some((self.number_exponential, false))
            } else if host_calls
                .number_to_precision_calls
                .contains(&Site::of_oxc(member))
            {
                Some((self.number_precision, false))
            } else {
                None
            };
            if let Some((function, defaults_to_zero)) = formatted {
                typeudon_hir::ensure_supported!(
                    !chain
                        && !c.optional
                        && !member.optional
                        && c.type_arguments.is_none()
                        && c.arguments.iter().all(|argument| !argument.is_spread()),
                    "a number format method takes its digits directly"
                );
                typeudon_hir::ensure_supported!(
                    defaults_to_zero || c.arguments.len() == 1,
                    "toExponential and toPrecision require their digits: without them Node prints as many digits as the number needs"
                );
                // The printer is not in every program; without it this refusal makes the driver
                // add it (see `compile_with_helpers`).
                let Some(function) = function else {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_NUMBER_TEXT,
                    ));
                };
                let value = self.expr(&member.object)?;
                let digits = match c.arguments.first() {
                    Some(argument) => {
                        let argument = argument.as_expression().ok_or_else(|| {
                            anyhow::anyhow!("a number format method takes an expression")
                        })?;
                        self.expr(argument)?
                    }
                    None => self.literal(h::Literal::Number(0.0), c.span),
                };
                return Ok(Some(Self::helper_call(function, vec![value, digits])));
            }
            if self
                .checked
                .host_calls
                .promise_then_calls
                .contains(&Site::of_oxc(member))
            {
                typeudon_hir::ensure_supported!(
                    !chain
                        && !c.optional
                        && !member.optional
                        && c.type_arguments.is_none()
                        && c.arguments.len() <= 2,
                    "unsupported Promise.then call"
                );
                let promise = Box::new(self.then_receiver(&member.object, member)?);
                let fulfilled = c
                    .arguments
                    .first()
                    .map(|arg| self.promise_handler(arg, false))
                    .transpose()?
                    .flatten();
                let rejected = c
                    .arguments
                    .get(1)
                    .map(|arg| self.rejection_handler(arg))
                    .transpose()?
                    .flatten();
                return Ok(Some(h::ExprKind::PromiseThen {
                    promise,
                    fulfilled,
                    rejected,
                }));
            }
            let reference = match &member.object {
                Expression::Identifier(id) => id.reference_id.get(),
                Expression::AssignmentExpression(assign) => match &assign.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => id.reference_id.get(),
                    _ => None,
                },
                _ => None,
            };
            if let Some(target) = reference.and_then(|id| self.generated.accessor_calls.get(&id)) {
                return Ok(Some(h::ExprKind::Call {
                    target: h::CallTarget::Project {
                        function: h::FunctionId(target.method),
                        kind: h::CallableKind::ObjectMethod,
                        shape: Some(target.shape),
                    },
                    receiver: Some(Box::new(self.expr(&member.object)?)),
                    arguments: self.arguments(&c.arguments)?,
                }));
            }
        }
        Ok(None)
    }

    /// Lowers view members and native lists; `None` when the call is none of them.
    fn view_and_list_calls(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        if let Some(site) = typeudon_frontend_registration::site::InstanceSpan::from_oxc(c.span)
            && let Some(&(view, id)) = self.checked.view_facts.view_calls.get(&site)
        {
            let discards = self.discards_optional_call == Some(c.span.start);
            // `x.m?.()` calls an optional member only where the receiver is read twice without
            // effect: the test of the member and the call.
            let optional = if chain && c.optional {
                match &self.checked.view_facts.views[&view].members[&id] {
                    h::ViewMember::Method {
                        present: Some(present),
                        ..
                    } if matches!(
                        &c.callee,
                        Expression::StaticMemberExpression(member) if !member.optional
                            && matches!(
                                super::expressions::transparent(&member.object),
                                Expression::Identifier(_) | Expression::ThisExpression(_)
                            )
                    ) =>
                    {
                        Some(*present)
                    }
                    _ => None,
                }
            } else {
                None
            };
            typeudon_hir::ensure_supported!(
                c.type_arguments.is_none(),
                "generic interface calls unsupported"
            );
            typeudon_hir::ensure_supported!(
                !chain && !c.optional || optional.is_some(),
                "an optional call of an interface method is supported only for a method declared `m?()` and called on a variable or `this` (the receiver is read for the test and again for the call): bind the receiver to a `const` first"
            );
            // `x["m"]()` names the same member as `x.m()`: the object is the receiver either way.
            // Why `transparent` and not the callee as written: `x.m!(a)` asserts the member is
            // present, which changes nothing at run time.
            let object = match super::expressions::transparent(&c.callee) {
                Expression::StaticMemberExpression(member) => &member.object,
                Expression::ComputedMemberExpression(member)
                    if !member.optional
                        && matches!(member.expression, Expression::StringLiteral(_)) =>
                {
                    &member.object
                }
                _ => {
                    typeudon_hir::bail_unsupported!("interface calls require direct member access")
                }
            };
            let function = self.view_helper(view, id, None)?;
            let own_arity = self
                .checked
                .view_facts
                .narrowed_union_arity
                .get(&site)
                .copied();
            let through_union = own_arity.is_some();
            self.unprojected = match super::expressions::transparent(object) {
                Expression::Identifier(identifier) if through_union => Some(identifier.span.start),
                _ => None,
            };
            let receiver = self.projected_receiver(object);
            self.unprojected = None;
            let receiver = receiver?;
            let mut arguments = vec![receiver];
            // A spread into the method's rest parameter is folded by `call`, which indexes it in
            // the helper's argument list, where the receiver comes first.
            let first_spread = self.spreads.len();
            arguments.extend(self.arguments_with_spreads(&c.arguments, None)?);
            for (position, _) in &mut self.spreads[first_spread..] {
                *position += 1;
            }
            // A call narrowed to a member with fewer parameters than the union's helper passes
            // the helper an argument for each parameter that member lacks; the member ignores it.
            // Why not widen the helper's parameter with `undefined`: a member that requires the
            // parameter would then receive an `undefined` it cannot tell from one passed explicitly.
            if self.spreads.len() == first_spread
                && let Some(own) = own_arity
                && let h::ViewMember::Method { parameters, .. } =
                    &self.checked.view_facts.views[&view].members[&id]
            {
                let given = c.arguments.len();
                let missing: Vec<_> = parameters.iter().skip(given).copied().collect();
                // Only the parameters past the member's own are padded: before them, an omitted
                // argument is one the member declares optional.
                let last = missing
                    .iter()
                    .enumerate()
                    .rposition(|(offset, ty)| given + offset >= own && !ty.undefined);
                for ty in &missing[..last.map_or(0, |last| last + 1)] {
                    let literal = ty.unreachable_literal().unwrap_or(h::Literal::Undefined);
                    arguments.push(self.literal(literal, c.span));
                }
            }
            let call = Self::helper_call(function, arguments);
            let Some(present) = optional else {
                return Ok(Some(call));
            };
            // The arguments are not evaluated when the class lacks the member: the call is the
            // branch of a test made first, as `x.m?.(f())` is in ECMAScript.
            let tested = self.projected_receiver(object)?;
            let test = self.synthetic(Self::helper_call(present, vec![tested]), c.span);
            let returns_value = matches!(
                self.checked.view_facts.views[&view].members[&id],
                h::ViewMember::Method {
                    result: h::ReturnKind::Value(_),
                    ..
                }
            );
            if !returns_value {
                typeudon_hir::ensure_supported!(
                    discards,
                    "an optional call of an interface method with no result is supported only as a statement"
                );
                self.optional_void_test = Some(test);
                return Ok(Some(call));
            }
            let yes = self.synthetic(call, c.span);
            let no = self.literal(h::Literal::Undefined, c.span);
            return Ok(Some(h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(yes),
                no: Box::new(no),
            }));
        }
        if let Some(&(kind, native, known)) =
            self.checked.arrays.list_froms.get(&Site::of_oxc_call(c))
            && !c.optional
            && let Some(source) = c.arguments.first()
        {
            let mut source = self.expr(source.to_expression())?;
            if !native {
                // The array is copied into a native one first, as `UdonArray.copyNumbers` does.
                let id = h::ExprId(self.next_expr);
                self.next_expr += 1;
                source = h::Expr {
                    id,
                    origin: source.origin,
                    kind: h::ExprKind::New {
                        target: h::NewTarget::NativeArray(kind),
                        arguments: vec![source],
                    },
                };
            }
            return Ok(Some(h::ExprKind::New {
                target: h::NewTarget::ListFromNative(kind, known),
                arguments: vec![source],
            }));
        }
        if let Some(&kind) = self.checked.arrays.list_ofs.get(&Site::of_oxc_call(c))
            && !c.optional
        {
            return Ok(Some(h::ExprKind::New {
                target: h::NewTarget::ListOf(kind),
                arguments: self.arguments(&c.arguments)?,
            }));
        }
        if let Some(&kind) = self
            .checked
            .arrays
            .list_with_lengths
            .get(&Site::of_oxc_call(c))
            && !c.optional
            && c.arguments.len() == 2
        {
            // The second argument is the default the native array already holds.
            return Ok(Some(h::ExprKind::New {
                target: h::NewTarget::List(kind),
                arguments: vec![self.expr(c.arguments[0].to_expression())?],
            }));
        }
        if let Some(&operation) = self.checked.arrays.list_calls.get(&Site::of_oxc_call(c))
            && let Expression::StaticMemberExpression(member) = &c.callee
            && !member.optional
            && !c.optional
        {
            let copy = h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::List(operation)),
                receiver: Some(Box::new(self.expr(&member.object)?)),
                arguments: self.arguments(&c.arguments)?,
            };
            if let Some(&kind) = self
                .checked
                .arrays
                .list_to_arrays
                .get(&Site::of_oxc_call(c))
            {
                let id = h::ExprId(self.next_expr);
                self.next_expr += 1;
                return Ok(Some(h::ExprKind::New {
                    target: h::NewTarget::ArrayFromNative(kind),
                    arguments: vec![h::Expr {
                        id,
                        origin: h::Origin {
                            start: c.span.start as _,
                            end: c.span.end as _,
                        },
                        kind: copy,
                    }],
                }));
            }
            return Ok(Some(copy));
        }
        Ok(None)
    }

    /// Lowers array conversions and factories; `None` when the call is none of them.
    fn array_conversion_calls(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
        on_call_at_same_start: bool,
    ) -> Result<Option<h::ExprKind>> {
        if !on_call_at_same_start
            && let Some(kind) = self
                .checked
                .arrays
                .native_array_copies
                .get(&Site::of_oxc_call(c))
        {
            typeudon_hir::ensure_supported!(
                !chain
                    && !c.optional
                    && c.arguments.len() == 1
                    && matches!(&c.callee, Expression::StaticMemberExpression(member) if !member.optional),
                "native array conversion requires one ordinary argument"
            );
            return Ok(Some(h::ExprKind::New {
                target: h::NewTarget::ArrayFromNative(*kind),
                arguments: self.arguments(&c.arguments)?,
            }));
        }
        if !on_call_at_same_start
            && let Some(kind) = self
                .checked
                .arrays
                .native_array_factories
                .get(&Site::of_oxc_call(c))
        {
            typeudon_hir::ensure_supported!(
                !chain && !c.optional && c.arguments.len() == 1,
                "native array factory requires one ordinary length argument"
            );
            typeudon_hir::ensure_supported!(
                matches!(&c.callee, Expression::StaticMemberExpression(_)),
                "native array factory requires direct member access"
            );
            return Ok(Some(h::ExprKind::New {
                target: h::NewTarget::NativeArray(*kind),
                arguments: self.arguments(&c.arguments)?,
            }));
        }
        // Only an authenticated external lookup may name its class as a type argument.
        let generic_lookup = matches!(&c.callee, Expression::StaticMemberExpression(m)
            if self.member_host(m).is_some_and(|host| Self::external_generic_class(host).is_some())
                || self.checked.host_calls.promise_reject_calls.contains(&Site::of_oxc(m))
                || self.checked.host_calls.promise_resolve_calls.contains(&Site::of_oxc(m)))
            || self
                .checked
                .project_calls
                .behaviour_lookups
                .contains_key(&Site::of_oxc_call(c));
        typeudon_hir::ensure_supported!(
            !c.optional && (c.type_arguments.is_none() || generic_lookup),
            "optional calls and generic calls are unsupported"
        );
        if !on_call_at_same_start
            && let Some(&decided) = self
                .checked
                .host_calls
                .array_is_array_calls
                .get(&Site::of_oxc_call(c))
        {
            // The type decides the answer, so the argument is not evaluated for it; one that
            // could do something when evaluated is refused rather than dropped.
            typeudon_hir::ensure_supported!(
                !chain,
                "Array.isArray takes a variable, whose type decides the answer"
            );
            let [argument] = c.arguments.as_slice() else {
                typeudon_hir::bail_unsupported!(
                    "Array.isArray takes a variable, whose type decides the answer"
                )
            };
            let Some(argument @ (Expression::Identifier(_) | Expression::ThisExpression(_))) =
                argument.as_expression()
            else {
                typeudon_hir::bail_unsupported!(
                    "Array.isArray takes a variable, whose type decides the answer"
                )
            };
            if !decided {
                return Ok(Some(h::ExprKind::Literal(h::Literal::Boolean(false))));
            }
            // An element read past the end or from a hole is `undefined` although its type is the
            // element type, so a value of array type is an array exactly when it is present.
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            let absent = Box::new(h::Expr {
                id,
                origin: Self::origin(c.span),
                kind: h::ExprKind::Literal(h::Literal::Undefined),
            });
            return Ok(Some(h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(self.expr(argument)?),
                right: absent,
            }));
        }
        if !on_call_at_same_start
            && self
                .checked
                .host_calls
                .array_of_calls
                .contains(&Site::of_oxc_call(c))
        {
            typeudon_hir::ensure_supported!(!chain, "Array.of is not part of a call chain");
            let element = *self
                .checked
                .arrays
                .array_types
                .get(&Site::of_oxc_span(c.span))
                .ok_or_else(|| anyhow::anyhow!("Array.of lacks a checked element kind"))?;
            let items = self
                .arguments(&c.arguments)?
                .into_iter()
                .map(h::ArrayItem::Element)
                .collect();
            return Ok(Some(h::ExprKind::Array { element, items }));
        }
        if !on_call_at_same_start
            && self
                .checked
                .host_calls
                .array_from_calls
                .contains(&Site::of_oxc_call(c))
        {
            typeudon_hir::ensure_supported!(
                !chain && c.arguments.len() == 1,
                "Array.from supports immediate Map keys/values without a mapper"
            );
            if let Some(source) = c.arguments[0].as_expression()
                && (self.array_iterator_receiver(source).is_some()
                    || self.held_iterator_consumer(source).is_some())
            {
                if self.held_iterator_consumer(source).is_some() {
                    // The hoisted walk of the held iterator is already a fresh array.
                    return Ok(Some(self.expr(source)?.kind));
                }
                // The array the loop of keys or entries built is already new.
                let walked = self.iterated(source);
                return Ok(Some(if std::ptr::eq(walked, source) {
                    self.expr(source)?.kind
                } else {
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::ArrayCopy),
                        receiver: Some(Box::new(self.expr(walked)?)),
                        arguments: Vec::new(),
                    }
                }));
            }
            if self
                .checked
                .host_calls
                .array_copy_calls
                .contains(&Site::of_oxc_call(c))
            {
                // Without holes a copy is what `slice()` gives; the backend refuses an array that
                // may have holes.
                let source = c.arguments[0].as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "Array.from copies an array, not a spread".to_string(),
                    )
                })?;
                return Ok(Some(h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::ArrayCopy),
                    receiver: Some(Box::new(self.expr(source)?)),
                    arguments: Vec::new(),
                }));
            }
            if self
                .checked
                .host_calls
                .string_to_array_calls
                .contains(&Site::of_oxc_call(c))
            {
                if self.string_chars.is_none() {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_STRING_CHARS,
                    ));
                }
                // The elements of a string are its code points, which spreading it yields.
                let element = *self
                    .checked
                    .arrays
                    .array_types
                    .get(&Site::of_oxc_span(c.span))
                    .ok_or_else(|| {
                        anyhow::anyhow!("Array.from(text) lacks a checked element kind")
                    })?;
                let text = c.arguments[0].as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "Array.from takes a string, not a spread".to_string(),
                    )
                })?;
                return Ok(Some(h::ExprKind::Array {
                    element,
                    items: vec![h::ArrayItem::Spread(self.expr(text)?)],
                }));
            }
            if let Some(&kind) = self
                .checked
                .host_calls
                .set_to_array_calls
                .get(&Site::of_oxc_call(c))
            {
                // The elements of a Set are the keys of its map.
                let set = c.arguments[0].as_expression().ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "Array.from copies a Set, not a spread".to_string(),
                    )
                })?;
                return Ok(Some(h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::MapToArray(
                        kind,
                        h::MapProjection::Keys,
                    )),
                    receiver: Some(Box::new(self.expr(set)?)),
                    arguments: Vec::new(),
                }));
            }
            let Some(Expression::CallExpression(inner)) = c.arguments[0].as_expression() else {
                typeudon_hir::bail_unsupported!(
                    "Array.from requires an immediate Map keys/values call"
                )
            };
            let Expression::StaticMemberExpression(member) = &inner.callee else {
                typeudon_hir::bail_unsupported!("Array.from requires a canonical Map projection")
            };
            typeudon_hir::ensure_supported!(
                !inner.optional
                    && !member.optional
                    && inner.type_arguments.is_none()
                    && inner.arguments.is_empty(),
                "Map projection must be an ordinary zero-argument call"
            );
            let (kind, projection) = self
                .checked
                .host_calls
                .map_projections
                .get(&Site::of_oxc(member))
                .copied()
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "Array.from requires canonical Map keys/values".to_string(),
                    )
                })?;
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::MapToArray(kind, projection)),
                receiver: Some(Box::new(self.expr(&member.object)?)),
                arguments: Vec::new(),
            }));
        }
        Ok(None)
    }
    /// `Math.max(a, ...xs)` as the helper over the array `[a, ...xs]` of its arguments: the call
    /// takes as many arguments as the spread has elements, which no extern signature does.
    fn spread_extremum(
        &mut self,
        extremum: h::MathIntrinsic,
        c: &CallExpression<'_>,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !c.optional && c.type_arguments.is_none(),
            "Math.max and Math.min with a spread take a plain call"
        );
        let Some(&(_, function)) = self
            .math_composed
            .iter()
            .find(|(intrinsic, _)| *intrinsic == extremum)
        else {
            return Err(typeudon_hir::Unsupported::ask(
                typeudon_hir::DYNAMIC_MATH_COMPOSED,
            ));
        };
        let mut items = Vec::new();
        for argument in &c.arguments {
            match argument {
                Argument::SpreadElement(spread) => self.spread_items(spread, None, &mut items)?,
                other => items.push(h::ArrayItem::Element(self.expr(
                    other.as_expression().ok_or_else(|| {
                        typeudon_hir::Unsupported::reject("unsupported argument".to_string())
                    })?,
                )?)),
            }
        }
        let values = self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::Number),
                items,
            },
            c.span,
        );
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments: vec![values],
        })
    }
    /// `Math.max` and `Math.min` take any number of arguments; the backend lowers one or two, and a
    /// longer list folds left, which orders NaN and the signed zeros the same way. A single
    /// argument stays a call so that the backend still requires it to be a number.
    fn fold_extremum(
        &mut self,
        extremum: h::MathIntrinsic,
        arguments: Vec<h::Expr>,
        span: oxc_span::Span,
    ) -> h::ExprKind {
        let mut arguments = arguments.into_iter();
        let Some(first) = arguments.next() else {
            return h::ExprKind::Literal(h::Literal::Number(
                if extremum == h::MathIntrinsic::Max {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                },
            ));
        };
        let mut arguments = arguments.peekable();
        if arguments.peek().is_none() {
            return h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Math(extremum)),
                receiver: None,
                arguments: vec![first],
            };
        }
        let mut folded = first;
        for next in arguments {
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            folded = h::Expr {
                id,
                origin: Self::origin(span),
                kind: h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::Math(extremum)),
                    receiver: None,
                    arguments: vec![folded, next],
                },
            };
        }
        folded.kind
    }
    fn is_set_add(&self, c: &CallExpression<'_>) -> bool {
        matches!(&c.callee, Expression::StaticMemberExpression(member)
            if self
                .checked
                .host_calls
                .set_adds
                .contains(&Site::of_oxc(member)))
    }
    fn global_call_target(
        &self,
        c: &CallExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::CallTarget>> {
        if starts_on_inner_call(c) {
            return Ok(None);
        }
        Ok(Some(
            if let Some(&representation) = self
                .checked
                .host_calls
                .bigint_calls
                .get(&Site::of_oxc_call(c))
            {
                typeudon_hir::ensure_supported!(
                    !chain && c.arguments.len() == 1,
                    "BigInt requires one argument"
                );
                h::CallTarget::Host(h::HostCall::BigInt(representation))
            } else if let Some(&predicate) = self
                .checked
                .host_calls
                .global_predicate_calls
                .get(&Site::of_oxc_call(c))
            {
                typeudon_hir::ensure_supported!(
                    !chain && !c.optional && c.type_arguments.is_none() && c.arguments.len() == 1,
                    "isNaN and isFinite take one number"
                );
                h::CallTarget::Host(h::HostCall::NumberPredicate(predicate))
            } else if self
                .checked
                .host_calls
                .number_of_string_calls
                .contains(&Site::of_oxc_call(c))
            {
                typeudon_hir::ensure_supported!(
                    !chain && !c.optional && c.arguments.len() == 1,
                    "Number requires one argument"
                );
                // The parser is not in every program; without it this refusal makes the driver add
                // it (see `compile_with_helpers`).
                let Some(function) = self.number_from_string else {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_NUMBER_TEXT,
                    ));
                };
                h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                }
            } else if self
                .checked
                .host_calls
                .number_calls
                .contains(&Site::of_oxc_call(c))
            {
                typeudon_hir::ensure_supported!(
                    !chain && c.arguments.len() == 1,
                    "Number requires one argument"
                );
                h::CallTarget::Host(h::HostCall::Number)
            } else {
                return Ok(None);
            },
        ))
    }
    fn object_method_target(
        &mut self,
        member: &StaticMemberExpression<'_>,
        target: check::ObjectMethodTarget,
        chain: bool,
    ) -> Result<(h::CallTarget, Box<h::Expr>)> {
        typeudon_hir::ensure_supported!(
            !chain && !member.optional,
            "optional project calls unsupported"
        );
        // A method that reads no `this` is called with no receiver: what is written for one is
        // the object that holds its value, which is not evaluated.
        let receiver = if self
            .checked
            .project_calls
            .receiverless_method_calls
            .contains(&Site::of_oxc(member))
        {
            self.literal(h::Literal::Null, member.span)
        } else {
            self.expr(&member.object)?
        };
        Ok((
            h::CallTarget::Project {
                function: h::FunctionId(target.method),
                kind: h::CallableKind::ObjectMethod,
                shape: Some(target.shape),
            },
            Box::new(receiver),
        ))
    }

    /// The Promise that adopts the thenable `object`; `lock` is the executor cell of a resolving
    /// call.
    pub(super) fn adopted_thenable(
        &mut self,
        target: check::ThenableTarget,
        object: h::Expr,
        lock: Option<h::Expr>,
    ) -> Result<h::ExprKind> {
        let object = if target.through_view
            && let h::ThenableDispatch::Object { shape, .. } = target.dispatch
        {
            h::Expr {
                id: self.next_expression_id(),
                origin: object.origin,
                kind: h::ExprKind::ViewDowncast {
                    value: Box::new(object),
                    shape,
                },
            }
        } else {
            object
        };
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::PromiseAdoptThenable {
                dispatch: target.dispatch,
                resolvers: target.resolvers,
                empty_fulfillment: target.empty_fulfillment,
            }),
            receiver: None,
            arguments: std::iter::once(object).chain(lock).collect(),
        })
    }

    /// The ordinary checked declaration, when it is also the actual retained lexical callee.
    /// This route can carry provenance; legacy dispatch below keeps no such fact.
    pub(super) fn ordinary_project_callee(
        &self,
        c: &CallExpression<'_>,
        selected: check::ProjectFunctionCall,
    ) -> Option<h::FunctionId> {
        let id = selected.ordinary()?;
        let declaration = *self.ordinary_declarations.get(&id)?;
        self.normalized
            .ordinary_project_callee(c, declaration, selected)
    }

    /// The dispatch selected by the checker, or by the pass that made a generated reference.
    /// A lexical witness for the selected call is recorded only on an actual HIR call node.
    fn project_function_callee(&self, c: &CallExpression<'_>) -> Option<h::FunctionId> {
        if let Some(&checked) = self
            .checked
            .project_calls
            .function_calls
            .get(&Site::of_oxc_call(c))
        {
            return Some(checked.target());
        }
        // A getter or a constructor of an Error subclass the normalization wrote as a call, under
        // the span of what it replaced.
        let calls = &self.checked.project_calls;
        let site = Site::of_oxc_span(c.span);
        if let Some(function) = calls
            .error_getter_reads
            .get(&site)
            .or_else(|| calls.error_init_calls.get(&site))
            .map(|dependency| h::FunctionId(dependency.oxc_offset()))
        {
            return Some(function);
        }
        match &c.callee {
            // A function a pass wrote has no call fact of the checker: the pass names it by
            // the reference of the callee.
            Expression::Identifier(callee) => callee
                .reference_id
                .get()
                .and_then(|reference| self.generated.function_reads.get(&reference))
                .copied(),
            _ => None,
        }
    }

    /// The call of the function that a callee names with no receiver. A behaviour method held
    /// as a value is called this way, and the behaviour's own class may declare it again.
    fn named_function_target(&self, id: h::FunctionId) -> h::CallTarget {
        if Some(id) == self.relative_position {
            return h::CallTarget::Host(h::HostCall::Math(h::MathIntrinsic::RelativePosition));
        }
        let id = self.overrides.get(&id).copied().unwrap_or(id);
        let kind = match self.functions.get(&id) {
            Some((kind @ h::CallableKind::InstanceMethod, None)) => *kind,
            _ => h::CallableKind::FreeFunction,
        };
        h::CallTarget::Project {
            function: id,
            kind,
            shape: None,
        }
    }

    /// A `super(...)` call runs the base's constructor on the instance being built, like any
    /// method of it.
    fn super_constructor_target(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
        id: &h::FunctionId,
    ) -> Result<(h::CallTarget, Box<h::Expr>)> {
        typeudon_hir::ensure_supported!(!chain, "optional constructor call unsupported");
        let (_, shape) = self
            .functions
            .get(id)
            .copied()
            .ok_or_else(|| anyhow::anyhow!("constructor of the base is not a function"))?;
        // Why a method: the base's constructor, even one that a `new` builds, runs on the
        // instance of the class below here.
        let kind = h::CallableKind::ObjectMethod;
        let receiver = Box::new(self.expr(&c.callee)?);
        let target = h::CallTarget::Project {
            function: *id,
            kind,
            shape,
        };
        Ok((target, receiver))
    }

    /// The callee of `c`, the receiver expression it needs when that is the member's object, and
    /// whether the receiver is instead the first argument (a static native taking its operand).
    /// A call lowered whole by a special form (`Promise.reject`, a custom event send) breaks out
    /// with its finished expression.
    fn call_target(
        &mut self,
        c: &CallExpression<'_>,
        chain: bool,
    ) -> Result<ControlFlow<h::ExprKind, Callee>> {
        let mut receiver = None;
        let mut static_receiver = false;
        let mut scheduled_event = None;
        let target = if let Some(target) = self.global_call_target(c, chain)? {
            target
        } else if !chain
            && !c.optional
            && matches!(c.callee, Expression::ParenthesizedExpression(_))
            && let Expression::StaticMemberExpression(member) = c.callee.without_parentheses()
            && let Some(&fact) = self
                .checked
                .project_calls
                .object_method_calls
                .get(&Site::of_oxc(member))
        {
            let (target, object) = self.object_method_target(member, fact, chain)?;
            receiver = Some(object);
            target
        } else if let Expression::StaticMemberExpression(m) = &c.callee {
            let p = m.property.span.start;
            if self
                .checked
                .host_calls
                .promise_reject_calls
                .contains(&Site::of_oxc(m))
            {
                typeudon_hir::ensure_supported!(
                    !chain && !c.optional && !m.optional && c.arguments.len() <= 1,
                    "unsupported Promise.reject call"
                );
                self.authored_raises.insert((c.span.start, c.span.end));
                return Ok(ControlFlow::Break(h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseReject),
                    receiver: None,
                    arguments: self.arguments(&c.arguments)?,
                }));
            }
            if self
                .checked
                .host_calls
                .promise_resolve_calls
                .contains(&Site::of_oxc(m))
            {
                typeudon_hir::ensure_supported!(
                    !chain
                        && !c.optional
                        && !m.optional
                        && c.arguments.len() <= 1
                        && !c.arguments.iter().any(|argument| argument.is_spread()),
                    "Promise.resolve takes at most one value and no optional chain"
                );
                return Ok(ControlFlow::Break(h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseResolve(
                        self.checked
                            .host_calls
                            .resolved_values
                            .get(&Site::of_oxc(m))
                            .copied(),
                    )),
                    receiver: None,
                    arguments: self.arguments(&c.arguments)?,
                }));
            }
            if let Some(&target) = self
                .checked
                .host_calls
                .thenable_resolves
                .get(&Site::of_oxc(m))
            {
                typeudon_hir::ensure_supported!(
                    !chain
                        && !c.optional
                        && !m.optional
                        && c.arguments.len() == 1
                        && !c.arguments[0].is_spread(),
                    "Promise.resolve takes at most one value and no optional chain"
                );
                let value = self
                    .arguments(&c.arguments)?
                    .pop()
                    .ok_or_else(|| anyhow::anyhow!("Promise.resolve of a thenable has a value"))?;
                return self
                    .adopted_thenable(target, value, None)
                    .map(ControlFlow::Break);
            }
            if self
                .checked
                .host_calls
                .number_long_calls
                .contains_key(&Site::of_oxc(m))
                && !self
                    .generated
                    .number_long_rewritten
                    .contains(&SourceOffset(p))
            {
                // The backend converts it directly when the argument's integer range is proved and with the stub's checks otherwise.
                let unsigned = self.checked.host_calls.number_long_calls[&Site::of_oxc(m)];
                typeudon_hir::ensure_supported!(
                    !chain && !c.optional && !m.optional && c.arguments.len() == 1,
                    "unsupported numberToUdonLong call"
                );
                return Ok(ControlFlow::Break(h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::NumberToLong { unsigned }),
                    receiver: None,
                    arguments: self.arguments(&c.arguments)?,
                }));
            }
            if let Some(fact) = self
                .checked
                .project_calls
                .behaviour_calls
                .get(&Site::of_oxc_call(c))
            {
                return self
                    .behaviour_call(c, m, fact, chain, false)
                    .map(ControlFlow::Break);
            }
            if let Some(fact) = self
                .checked
                .project_calls
                .behaviour_lookups
                .get(&Site::of_oxc_call(c))
            {
                return self
                    .behaviour_lookup(c, m, fact, chain)
                    .map(ControlFlow::Break);
            }
            let host = self.member_host(m);
            if let Some(host) = host
                && self.is_send_custom_event(host)
            {
                return self.send_custom_event(c, m).map(ControlFlow::Break);
            }
            if let Some(host) = host
                && let Some((name_position, networked)) =
                    events::scheduled_event_name_position(host)
            {
                if networked && let Some(call) = self.network_event_to_self(c, m, name_position)? {
                    return Ok(ControlFlow::Break(call));
                }
                scheduled_event = Some((
                    name_position,
                    self.scheduled_event_label(c, m, name_position, networked)?,
                ));
            }
            if host == Some(h::HostCall::ArrayPush) && c.arguments.iter().any(Argument::is_spread) {
                return self.push_items(c, m).map(ControlFlow::Break);
            }
            if let Some(host) = host {
                let (target, object, native) = self.host_member_call(c, m, host, chain)?;
                receiver = object;
                static_receiver = native;
                target
            } else if let Some((id, accessor)) = {
                // A property can have both: the rewrite of `p += v` is a setter call whose
                // argument reads the getter, and the two are told apart by what they are given.
                let getter = self.generated.getter_calls.get(&SourceOffset(p));
                let setter = self.generated.setter_calls.get(&SourceOffset(p));
                match (getter, setter, c.arguments.len()) {
                    (_, Some(id), 1) => Some((id, "setter")),
                    (Some(id), _, 0) => Some((id, "getter")),
                    (Some(id), None, _) => Some((id, "getter")),
                    (None, Some(id), _) => Some((id, "setter")),
                    _ => None,
                }
            } {
                let arguments = Some(c.arguments.len());
                let (target, object) = self.accessor_call(m, id, accessor, arguments, chain)?;
                receiver = object;
                target
            } else if let Some(t) = self
                .checked
                .project_calls
                .object_method_calls
                .get(&Site::of_oxc(m))
                .copied()
            {
                let (target, object) = self.object_method_target(m, t, chain)?;
                receiver = Some(object);
                target
            } else if let Some(call) = self
                .checked
                .project_calls
                .static_calls
                .get(&Site::of_oxc_call(c))
            {
                typeudon_hir::ensure_supported!(
                    !chain && !m.optional,
                    "optional static calls unsupported"
                );
                h::CallTarget::Project {
                    function: call.target(),
                    kind: h::CallableKind::StaticMethod,
                    shape: None,
                }
            } else if let Some(id) = self
                .checked
                .project_calls
                .method_calls
                .get(&Site::of_oxc_call(c))
            {
                let by_super = matches!(m.object, Expression::Super(_));
                let held = self
                    .checked
                    .nominal_behaviours
                    .current_held(Site::of_oxc_expr(&m.object));
                typeudon_hir::ensure_supported!(
                    !chain
                        && !m.optional
                        && (by_super || held || matches!(m.object, Expression::ThisExpression(_))),
                    "instance method requires this"
                );
                // The checker names the method the base declares; the one program is the class
                // below, so a method that it overrides runs instead. `super.name()` is the
                // base's own method.
                let id = &if by_super {
                    *id
                } else {
                    self.overrides.get(id).copied().unwrap_or(*id)
                };
                let (kind, shape) = self
                    .functions
                    .get(id)
                    .copied()
                    .ok_or_else(|| anyhow::anyhow!("unknown method"))?;
                if held {
                    typeudon_hir::ensure_supported!(
                        kind == h::CallableKind::InstanceMethod && shape.is_none(),
                        "a held current behaviour method has no local program body"
                    );
                }
                if shape.is_some() || held {
                    receiver = Some(Box::new(self.expr(&m.object)?));
                }
                h::CallTarget::Project {
                    function: *id,
                    kind,
                    shape,
                }
            } else if let Some(kind) = self.regexp_value_method_call(c, m, chain)? {
                return Ok(ControlFlow::Break(kind));
            } else if let Some(kind) = self.regexp_string_call(c, m, chain)? {
                return Ok(ControlFlow::Break(kind));
            } else if let Some(kind) = self.regexp_test_call(c, m, chain)? {
                return Ok(ControlFlow::Break(kind));
            } else {
                self.unmatched_member_call(c, m, chain)?
            }
        } else if let Some(id) = self.project_function_callee(c) {
            typeudon_hir::ensure_supported!(!chain, "optional free function unsupported");
            self.named_function_target(id)
        } else if let Expression::Super(_) = &c.callee
            && let Some(Some(id)) = self
                .checked
                .project_calls
                .super_constructors
                .get(&SourceOffset(c.span.start))
        {
            let (target, base) = self.super_constructor_target(c, chain, id)?;
            receiver = Some(base);
            target
        } else {
            let name = match &c.callee {
                Expression::Identifier(id) => id.name.as_str(),
                _ => "<expression>",
            };
            return Err(unsupported(
                format!("unsupported call target {name}"),
                c.span,
            ));
        };
        Ok(ControlFlow::Continue(Callee {
            target,
            receiver,
            static_receiver,
            scheduled_event,
        }))
    }
    /// A call the checker matched to a host call: its receiver, and whether the receiver is the
    /// first argument.
    fn host_member_call(
        &mut self,
        c: &CallExpression<'_>,
        m: &StaticMemberExpression<'_>,
        host: h::HostCall,
        chain: bool,
    ) -> Result<(h::CallTarget, Option<Box<h::Expr>>, bool)> {
        let mut receiver = None;
        typeudon_hir::ensure_supported!(
            !chain
                || matches!(
                    host,
                    h::HostCall::StringToString {
                        optional_receiver: true
                    }
                ),
            "optional chaining on this call is unsupported: only `?.toString()` on a string takes `?.`; test the receiver with `if` instead"
        );
        typeudon_hir::ensure_supported!(
            !m.optional
                || matches!(
                    host,
                    h::HostCall::StringToString {
                        optional_receiver: true
                    }
                ),
            "an optional receiver on this call is unsupported: only `?.toString()` on a string takes `?.`; test the receiver with `if` instead"
        );
        let static_native = self
            .checked
            .host_calls
            .static_native_calls
            .contains(&Site::of_oxc(m));
        typeudon_hir::ensure_supported!(
            !static_native
                || !c.arguments.is_empty() && matches!(m.object, Expression::Identifier(_)),
            "a static native call needs its receiver argument and a direct class reference"
        );
        if host == h::HostCall::StringFromCharCode {
            typeudon_hir::ensure_supported!(
                c.arguments.iter().all(|argument| !argument.is_spread()),
                "String.fromCharCode takes its codes directly, or a sole spread as its only argument"
            );
        }
        if matches!(
            host,
            h::HostCall::Native(h::NativeMember::External(member)) if member.is_static
        ) {
            ensure!(
                matches!(&m.object, Expression::Identifier(id) if matches!(
                    self.checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)),
                    Some(crate::check::HostSymbol::External(_))
                )) || matches!(&m.object, Expression::Identifier(_))
                    && self
                        .checked
                        .host_calls
                        .behaviour_static_calls
                        .contains(&Site::of_oxc(m)),
                "static Unity members require the class named directly, as imported from the Udon stubs"
            );
        }
        let static_receiver = static_native;
        let class_argument = self.checked_class_argument(c, host)?;
        Self::validate_host_arity(
            host,
            c.arguments.len() + usize::from(self.is_set_add(c))
                - usize::from(static_native)
                - usize::from(class_argument.is_some()),
        )?;
        if !static_native
            && !matches!(
                host,
                h::HostCall::Native(h::NativeMember::External(member)) if member.is_static
            )
            && matches!(
                host,
                h::HostCall::Map(..)
                    | h::HostCall::Native(_)
                    | h::HostCall::ArrayPush
                    | h::HostCall::ArrayPushHole
                    | h::HostCall::ArrayUnshift
                    | h::HostCall::ArraySlice
                    | h::HostCall::TypedArraySubarray
                    | h::HostCall::ArrayConcat { .. }
                    | h::HostCall::ArrayPop
                    | h::HostCall::ArrayShift
                    | h::HostCall::ArrayIndexOf
                    | h::HostCall::ArrayIncludes
                    | h::HostCall::ArrayLastIndexOf
                    | h::HostCall::ArrayReverse
                    | h::HostCall::ArrayCopyWithin
                    | h::HostCall::ArrayFill
                    | h::HostCall::ArrayJoin
                    | h::HostCall::ArraySplice
                    | h::HostCall::StringSlice
                    | h::HostCall::StringSplit
                    | h::HostCall::StringSearch(_)
                    | h::HostCall::StringTransform(_)
                    | h::HostCall::StringToString { .. }
            )
        {
            receiver = Some(match host {
                h::HostCall::Native(h::NativeMember::External(member))
                    if !member.is_static && crate::check::is_behaviour_handle(member.receiver) =>
                {
                    self.behaviour_handle(&m.object, m.span)?
                }
                _ => Box::new(self.expr(&m.object)?),
            });
        }
        Ok((h::CallTarget::Host(host), receiver, static_receiver))
    }

    /// A call of an accessor property: the getter or setter, and the receiver it needs.
    pub(super) fn accessor_call(
        &mut self,
        m: &StaticMemberExpression<'_>,
        id: &h::FunctionId,
        accessor: &str,
        // Of a call the source or a rewrite spelled.
        arguments: Option<usize>,
        chain: bool,
    ) -> Result<(h::CallTarget, Option<Box<h::Expr>>)> {
        let mut receiver = None;
        // A setter takes the one value it is assigned; a getter takes nothing.
        typeudon_hir::ensure_supported!(
            !chain
                && !m.optional
                && arguments.is_none_or(|count| count == usize::from(accessor == "setter")),
            "unsupported {accessor} invocation"
        );
        // The one program is the class below the one the checker names, so an accessor
        // that it declares again runs in place of the base's.
        let id = &self.overrides.get(id).copied().unwrap_or(*id);
        typeudon_hir::ensure_supported!(
            !self.undefined_halves.contains(id),
            "the class declares the other half of this accessor property only, so its {accessor} is undefined"
        );
        let (kind, shape) = self
            .functions
            .get(id)
            .copied()
            .ok_or_else(|| anyhow::anyhow!("getter body missing"))?;
        // The class of the receiver, so `inherit_members` sends the call to the accessor
        // that class answers with.
        let shape = shape
            .and(
                self.checked
                    .object_facts
                    .accessor_receivers
                    .get(&typeudon_frontend_registration::site::Site::of_oxc(m))
                    .copied(),
            )
            .or(shape);
        if shape.is_some() {
            receiver = Some(Box::new(self.expr(&m.object)?));
        } else if kind != h::CallableKind::StaticMethod {
            typeudon_hir::ensure_supported!(
                kind == h::CallableKind::InstanceMethod
                    && matches!(m.object, Expression::ThisExpression(_)),
                "getter requires its instance receiver"
            );
        }
        Ok((
            h::CallTarget::Project {
                function: *id,
                kind,
                shape,
            },
            receiver,
        ))
    }

    /// A member call that is no host, project or event call: a refusal, or `console.log`.
    /// A call of a supported method on a checked RegExp value helper instance.
    fn regexp_value_method_call(
        &mut self,
        c: &CallExpression<'_>,
        m: &StaticMemberExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        if chain || c.optional || m.optional || c.type_arguments.is_some() {
            return Ok(None);
        }
        let Some(member) = self
            .checked
            .regexp_value_members
            .get(&Site::of_oxc(m))
            .copied()
        else {
            return Ok(None);
        };
        if member
            != typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember::ToString
            || !c.arguments.is_empty()
        {
            return Ok(None);
        }
        let Some(shape) = self.regexp_value_shape else {
            return Ok(None);
        };
        let Some(function) = self.regexp_value_methods.get(&member).copied() else {
            return Ok(None);
        };
        let receiver = self.expr(&m.object)?;
        Ok(Some(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::ObjectMethod,
                shape: Some(shape),
            },
            receiver: Some(Box::new(receiver)),
            arguments: Vec::new(),
        }))
    }

    /// Whether `pattern` is an expression of the checked RegExp value helper class.
    pub(super) fn regexp_value_expression(
        &mut self,
        pattern: &Expression<'_>,
        shape: h::ShapeId,
    ) -> Result<bool> {
        if let Some(ty) = self
            .checked
            .locals
            .expression_types
            .get(&Site::<typeudon_frontend_registration::site::Expr>::of_oxc_expr(pattern))
            .copied()
            && ty.payload == Some(h::PayloadKind::Object(shape))
        {
            return Ok(true);
        }
        Ok(match pattern {
            Expression::Identifier(pattern_id) => {
                self.lookup(pattern_id.name.as_str()).is_ok_and(|binding| {
                    binding.declared.payload == Some(h::PayloadKind::Object(shape))
                })
            }
            Expression::NewExpression(new) => self
                .checked
                .regexp_value_constructions
                .contains(&Site::of_oxc_new(new)),
            Expression::CallExpression(call) => self
                .checked
                .regexp_value_call_constructions
                .contains(&Site::of_oxc_call(call)),
            Expression::StaticMemberExpression(member)
                if matches!(
                    member.object,
                    Expression::ThisExpression(_) | Expression::Identifier(_)
                ) && !member.optional =>
            {
                // A static field is module storage rather than an object or behaviour field, so
                // its declared type comes from the module's binding.
                if let Some(binding) = self.static_binding(member)?.and_then(|id| {
                    self.modules
                        .values()
                        .find(|binding| binding.id == id)
                        .map(|binding| binding.declared)
                }) {
                    binding == h::ValueType::object(shape)
                } else {
                    let (target, _) = self.member(member)?;
                    match target {
                        h::FieldTarget::Behavior(field) => self
                            .checked
                            .object_facts
                            .field_types
                            .get(&SourceOffset(field.0))
                            .is_some_and(|ty| *ty == h::ValueType::object(shape)),
                        h::FieldTarget::Object {
                            shape: owner,
                            field,
                        } => {
                            self.checked
                                .object_facts
                                .field_types
                                .get(&SourceOffset(field.0))
                                .is_some_and(|ty| *ty == h::ValueType::object(shape))
                                || self
                                    .checked
                                    .object_facts
                                    .record_shapes
                                    .get(&owner)
                                    .and_then(|record| {
                                        record.fields.iter().find(|entry| entry.identity == field.0)
                                    })
                                    .is_some_and(|entry| entry.ty == h::ValueType::object(shape))
                        }
                        _ => false,
                    }
                }
            }
            _ => false,
        })
    }

    /// Lowers a held checked RegExp value passed to a supported string method through the
    /// generated checked value wrapper helpers.
    #[allow(clippy::too_many_arguments)]
    fn regexp_value_string_call(
        &mut self,
        c: &CallExpression<'_>,
        m: &StaticMemberExpression<'_>,
        pattern: &Expression<'_>,
        search: bool,
        replace: bool,
        replace_all: bool,
        split: bool,
        matched: bool,
        match_all: bool,
    ) -> Result<Option<h::ExprKind>> {
        if c.optional || m.optional || c.type_arguments.is_some() {
            return Ok(None);
        }
        let Some(shape) = self.regexp_value_shape else {
            return Ok(None);
        };
        let is_value = self.regexp_value_expression(pattern, shape)?;
        if !is_value {
            return Ok(None);
        }
        let arguments = c.arguments.as_slice();
        let (function, trailing) = if search {
            if arguments.len() != 1 {
                return Ok(None);
            }
            (self.regexp_value_search, None)
        } else if matched {
            if arguments.len() != 1 {
                return Ok(None);
            }
            let global = self
                .checked
                .regexp_constant_patterns
                .get(&Site::of_oxc_call(c))
                .filter(|pattern| pattern.initialized && pattern.held)
                .and_then(|pattern| {
                    typeudon_frontend_regexp::regexp_lower::compile_constant(
                        pattern, true, true, true,
                    )
                })
                .is_some_and(|(compiled, _)| compiled.global);
            (
                if global {
                    self.regexp_value_match_global
                } else {
                    self.regexp_value_match
                },
                None,
            )
        } else if match_all {
            if arguments.len() != 1 {
                return Ok(None);
            }
            (self.regexp_value_match_all, None)
        } else if split {
            if arguments.len() > 2 {
                return Ok(None);
            }
            (self.regexp_value_split, Some(2))
        } else if replace || replace_all {
            if arguments.len() != 2 {
                return Ok(None);
            }
            let Some(second) = arguments[1].as_expression() else {
                return Ok(None);
            };
            if self
                .checked
                .regexp_value_replace_callbacks
                .contains(&Site::of_oxc_call(c))
            {
                (
                    if replace_all {
                        self.regexp_value_replace_all_fn
                    } else {
                        self.regexp_value_replace_fn
                    },
                    Some(2),
                )
            } else if matches!(second, Expression::StringLiteral(_)) {
                (
                    if replace_all {
                        self.regexp_value_replace_all
                    } else {
                        self.regexp_value_replace
                    },
                    Some(2),
                )
            } else {
                return Ok(None);
            }
        } else {
            return Ok(None);
        };
        let Some(function) = function else {
            return Ok(None);
        };
        let subject = self.expr(&m.object)?;
        let pattern = self.expr(pattern)?;
        let mut lowered = vec![subject, pattern];
        match trailing {
            Some(2) if split && arguments.len() == 1 => {
                lowered.push(self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), c.span));
            }
            Some(2) => {
                let argument = arguments[1].as_expression().ok_or_else(|| {
                    anyhow::anyhow!("string method argument is not an expression")
                })?;
                lowered.push(self.expr(argument)?);
            }
            _ => {}
        }
        Ok(Some(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments: lowered,
        }))
    }

    /// The program of the pattern a string method takes, with where it is and the constant to
    /// read first. The inner `None` is a pattern that is a value, the outer one a pattern the
    /// matcher does not take.
    #[allow(clippy::type_complexity)]
    fn regexp_call_pattern<'e, 'a>(
        &self,
        constant: Option<typeudon_frontend_registration::check::ConstantPattern>,
        m: &StaticMemberExpression<'a>,
        pattern_argument: &'e Expression<'a>,
        search: bool,
        split: bool,
        matched: bool,
    ) -> Option<
        Option<(
            typeudon_frontend_regexp::regexp_program::Compiled,
            oxc_span::Span,
            Option<&'e Expression<'a>>,
        )>,
    > {
        match pattern_argument {
            Expression::StringLiteral(text)
                if (search || matched)
                    && !matches!(
                        m.object.get_inner_expression(),
                        Expression::ComputedMemberExpression(_)
                    ) =>
            {
                let pattern = text.value.as_str()?;
                let compiled =
                    typeudon_frontend_regexp::regexp_lower::compile_constructor(pattern, "")?
                        .into_program();
                Some(Some((compiled, text.span, None)))
            }
            _ if let Some(constant) = constant => {
                let compiled = if split {
                    typeudon_frontend_regexp::regexp_lower::compile_split_constant(&constant)
                } else {
                    typeudon_frontend_regexp::regexp_lower::compile_constant(
                        &constant, true, true, true,
                    )
                };
                let (compiled, _) = compiled?;
                let held = (!constant.initialized).then_some(pattern_argument);
                Some(Some((compiled, pattern_argument.span(), held)))
            }
            _ => Some(None),
        }
    }

    fn regexp_string_helper(
        &self,
        compiled: &typeudon_frontend_regexp::regexp_program::Compiled,
        search: bool,
        split: bool,
        match_all: bool,
        matched: bool,
    ) -> Option<h::FunctionId> {
        if search {
            if compiled.sticky {
                self.regexp_at_start
            } else if compiled.backtracks {
                self.regexp_search_groups
            } else {
                self.regexp_search
            }
        } else if split {
            if compiled.optional_groups.contains(&true) {
                self.regexp_split_optional
            } else if compiled.groups > 0 || compiled.backtracks {
                self.regexp_split_groups
            } else {
                self.regexp_split
            }
        } else if match_all {
            if compiled.optional_groups.contains(&true) {
                self.regexp_match_all_optional
            } else {
                self.regexp_match_all
            }
        } else if matched {
            if compiled.sticky {
                self.regexp_match_at_start
            } else if compiled.groups > 0 && !compiled.global {
                if compiled.optional_groups.contains(&true) {
                    self.regexp_match_first_optional
                } else {
                    self.regexp_match_first
                }
            } else if compiled.backtracks {
                self.regexp_match_groups
            } else {
                self.regexp_match
            }
        } else if compiled.sticky {
            self.regexp_replace_at_start
        } else if compiled.groups > 0 || compiled.backtracks {
            self.regexp_replace_groups
        } else {
            self.regexp_replace
        }
    }

    /// A direct `.test` of a regular-expression literal when the typed RegExp lowering selected
    /// the checked matcher helper source. The literal compiles to the helper's program array;
    /// the subject is evaluated once as the call's only argument.
    ///
    /// Direct string `.search`, `.replace`, `.replaceAll` (string replacement), `.split` and
    /// `.match` with a literal pattern are lowered to the checked matcher helpers. The string
    /// receiver is evaluated once before the remaining arguments.
    fn regexp_string_call(
        &mut self,
        c: &CallExpression<'_>,
        m: &StaticMemberExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        if chain || self.checked.generated.regexp_prefix.is_none() {
            return Ok(None);
        }
        let site = Site::of_oxc_call(c);
        let search = self.checked.regexp_string_searches.contains(&site);
        let replace = self.checked.regexp_string_replaces.contains(&site);
        let replace_all = self.checked.regexp_string_replace_alls.contains(&site);
        let split = self.checked.regexp_string_splits.contains(&site);
        let matched = self.checked.regexp_string_matches.contains(&site);
        let match_all = self.checked.regexp_string_match_alls.contains(&site);
        if !search && !replace && !replace_all && !split && !matched && !match_all {
            return Ok(None);
        }
        if c.optional || m.optional || c.type_arguments.is_some() {
            return Ok(None);
        }
        let Some(pattern_argument) = c.arguments.first().and_then(Argument::as_expression) else {
            return Ok(None);
        };
        let constant = self.constant_pattern(&site);
        let Some(pattern) =
            self.regexp_call_pattern(constant, m, pattern_argument, search, split, matched)
        else {
            return Ok(None);
        };
        let Some((compiled, pattern_span, held)) = pattern else {
            return self.regexp_value_string_call(
                c,
                m,
                pattern_argument,
                search,
                replace,
                replace_all,
                split,
                matched,
                match_all,
            );
        };
        if compiled.sticky {
            let supported = if search {
                !compiled.backtracks
            } else if replace || matched {
                compiled.groups == 0 && !compiled.backtracks
            } else {
                false
            };
            if !supported {
                return Ok(None);
            }
        }
        let mut replacement_argument = None;
        let mut split_limit = None;
        if search {
            if c.arguments.len() != 1 {
                return Ok(None);
            }
        } else if replace || replace_all {
            if replace_all && !compiled.global {
                return Ok(None);
            }
            let [_, Some(Expression::StringLiteral(_))] = c
                .arguments
                .iter()
                .map(Argument::as_expression)
                .collect::<Vec<_>>()
                .as_slice()
            else {
                return Ok(None);
            };
            replacement_argument = Some(c.arguments[1].as_expression().unwrap());
        } else if split {
            split_limit = match c.arguments.as_slice() {
                [_] => None,
                [_, second] => match second.as_expression() {
                    Some(limit) => Some(limit),
                    None => return Ok(None),
                },
                _ => return Ok(None),
            };
        } else {
            if c.arguments.len() != 1 || (match_all && !compiled.global) {
                return Ok(None);
            }
        }
        // Evaluate the receiver before the replacement argument, as the JavaScript call does.
        let subject = self.expr(&m.object)?;
        let named_replacement = if compiled.named && replacement_argument.is_some() {
            let Some(Expression::StringLiteral(text)) = replacement_argument else {
                return Ok(None);
            };
            let Some(replacement) = text.value.as_str() else {
                return Ok(None);
            };
            Some(
                typeudon_frontend_regexp::regexp_test::named_replacement(
                    replacement,
                    &compiled.names,
                )
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "named group replacement is unsupported".to_string(),
                    )
                })?,
            )
        } else {
            None
        };
        let replacement = replacement_argument
            .map(|argument| {
                if let Some(text) = named_replacement {
                    Ok(self.literal(h::Literal::String(text), pattern_span))
                } else {
                    self.expr(argument)
                }
            })
            .transpose()?;
        let mut limit = split_limit.map(|limit| self.expr(limit)).transpose()?;
        if let Some(plain) = &compiled.plain
            && !compiled.sticky
            && let Some(call) = self.plain_string_method(
                plain,
                held,
                &subject,
                replacement_argument,
                (search, split, replace || replace_all),
                &mut limit,
                replace_all || compiled.global,
                pattern_span,
            )?
        {
            return Ok(Some(call));
        }
        let program = self.pattern_value(held, pattern_span, |builder| {
            builder
                .regexp_program_array(&compiled.program, pattern_span)
                .kind
        })?;
        let function = self.regexp_string_helper(&compiled, search, split, match_all, matched);
        let Some(function) = function else {
            return Ok(None);
        };
        let mut arguments = vec![program, subject];
        if search {
            if compiled.backtracks {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                    pattern_span,
                ));
            }
        } else if split {
            let limit = match limit {
                Some(limit) => limit,
                None => self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), pattern_span),
            };
            arguments.push(limit);
            if compiled.groups > 0
                || compiled.backtracks
                || compiled.optional_groups.contains(&true)
            {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                    pattern_span,
                ));
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(!compiled.memo_blocked)),
                    pattern_span,
                ));
            }
        } else if match_all {
            arguments.push(self.synthetic(
                h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                pattern_span,
            ));
            arguments.push(self.synthetic(
                h::ExprKind::Literal(h::Literal::Boolean(!compiled.memo_blocked)),
                pattern_span,
            ));
        } else if matched {
            if compiled.sticky {
            } else if compiled.groups > 0 && !compiled.global {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                    pattern_span,
                ));
            } else if compiled.backtracks {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(compiled.global)),
                    pattern_span,
                ));
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                    pattern_span,
                ));
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(!compiled.memo_blocked)),
                    pattern_span,
                ));
            } else {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(compiled.global)),
                    pattern_span,
                ));
            }
        } else {
            arguments.push(replacement.unwrap());
            if !compiled.sticky {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(replace_all || compiled.global)),
                    pattern_span,
                ));
                if compiled.groups > 0 || compiled.backtracks {
                    arguments.push(self.synthetic(
                        h::ExprKind::Literal(h::Literal::Number(
                            (2 * (compiled.groups + 1)) as f64,
                        )),
                        pattern_span,
                    ));
                    arguments.push(self.synthetic(
                        h::ExprKind::Literal(h::Literal::Boolean(!compiled.memo_blocked)),
                        pattern_span,
                    ));
                }
            }
        }
        let call = h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments,
        };
        if search && compiled.sticky {
            let test = self.synthetic(call, pattern_span);
            let yes = self.synthetic(h::ExprKind::Literal(h::Literal::Number(0.0)), pattern_span);
            let no = self.synthetic(h::ExprKind::Literal(h::Literal::Number(-1.0)), pattern_span);
            return Ok(Some(h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(yes),
                no: Box::new(no),
            }));
        }
        Ok(Some(call))
    }

    /// `test` of a pattern that matches `text` only, at the anchors `(at_start, at_end)`.
    fn plain_test(
        &mut self,
        subject: h::Expr,
        text: &str,
        (at_start, at_end): (bool, bool),
        span: oxc_span::Span,
    ) -> h::ExprKind {
        let text = self.literal(h::Literal::String(text.to_owned()), span);
        let search = match (at_start, at_end) {
            (true, true) => {
                return h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(subject),
                    right: Box::new(text),
                };
            }
            (true, false) => h::StringSearch::StartsWith,
            (false, true) => h::StringSearch::EndsWith,
            (false, false) => h::StringSearch::Includes,
        };
        h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::StringSearch(search)),
            receiver: Some(Box::new(subject)),
            arguments: vec![text],
        }
    }

    /// What `build` lowers, after a read of `held`, the constant whose literal it lowers: the
    /// read stays, so a call that runs before the declaration fails as it would.
    pub(super) fn after_read(
        &mut self,
        held: &Expression<'_>,
        mut build: impl FnMut(&mut Self) -> Result<h::ExprKind>,
    ) -> Result<h::ExprKind> {
        let span = held.span();
        let (left, right) = (self.expr(held)?, self.expr(held)?);
        let read = h::ExprKind::Binary {
            operator: h::BinaryOperator::StrictEquality,
            left: Box::new(left),
            right: Box::new(right),
        };
        let (yes, no) = (build(self)?, build(self)?);
        Ok(h::ExprKind::Conditional {
            test: Box::new(self.synthetic(read, span)),
            yes: Box::new(self.synthetic(yes, span)),
            no: Box::new(self.synthetic(no, span)),
        })
    }

    /// `value`, built after a read of `held` if the pattern is held by it.
    pub(super) fn pattern_value(
        &mut self,
        held: Option<&Expression<'_>>,
        span: oxc_span::Span,
        mut value: impl FnMut(&mut Self) -> h::ExprKind,
    ) -> Result<h::Expr> {
        let kind = match held {
            Some(held) => self.after_read(held, |builder| Ok(value(builder)))?,
            None => value(self),
        };
        Ok(self.synthetic(kind, span))
    }

    /// `search`, `split` and `replace` of a pattern that matches one non-empty text anywhere, as
    /// the string methods of that text.
    #[allow(clippy::too_many_arguments)]
    fn plain_string_method(
        &mut self,
        plain: &typeudon_frontend_regexp::regexp_program::Plain,
        held: Option<&Expression<'_>>,
        subject: &h::Expr,
        replacement: Option<&Expression<'_>>,
        (search, split, replace): (bool, bool, bool),
        limit: &mut Option<h::Expr>,
        all: bool,
        span: oxc_span::Span,
    ) -> Result<Option<h::ExprKind>> {
        if plain.at_start || plain.at_end || plain.text.is_empty() {
            return Ok(None);
        }
        let pattern = h::Literal::String(plain.text.clone());
        if search {
            let pattern =
                self.pattern_value(held, span, |_| h::ExprKind::Literal(pattern.clone()))?;
            return Ok(Some(string_call(
                h::HostCall::StringSearch(h::StringSearch::IndexOf),
                subject.clone(),
                vec![pattern],
            )));
        }
        if split {
            let mut arguments =
                vec![self.pattern_value(held, span, |_| h::ExprKind::Literal(pattern.clone()))?];
            arguments.extend(limit.take());
            return Ok(Some(string_call(
                h::HostCall::StringSplit,
                subject.clone(),
                arguments,
            )));
        }
        // `$` in a replacement refers to the match, which the helper reads.
        let Some(by @ Expression::StringLiteral(text)) = replacement.filter(|_| replace) else {
            return Ok(None);
        };
        // A replacement with a lone surrogate has no `str` to look for `$` in.
        if text.value.as_str().is_none_or(|text| text.contains('$')) {
            return Ok(None);
        }
        let pattern = self.pattern_value(held, span, |_| h::ExprKind::Literal(pattern.clone()))?;
        let by = self.expr(by)?;
        if all {
            // The replacement holds no `$` here, so the pieces join with it as it is.
            let pieces = string_call(h::HostCall::StringSplit, subject.clone(), vec![pattern]);
            let pieces = self.synthetic(pieces, span);
            return Ok(Some(string_call(h::HostCall::ArrayJoin, pieces, vec![by])));
        }
        let Some(function) = self.string_replace else {
            return Err(typeudon_hir::Unsupported::ask(
                typeudon_hir::DYNAMIC_STRING_REPLACE,
            ));
        };
        Ok(Some(Self::helper_call(
            function,
            vec![subject.clone(), pattern, by],
        )))
    }

    fn regexp_test_call(
        &mut self,
        c: &CallExpression<'_>,
        m: &StaticMemberExpression<'_>,
        chain: bool,
    ) -> Result<Option<h::ExprKind>> {
        if chain || self.checked.generated.regexp_prefix.is_none() {
            return Ok(None);
        }
        let site = Site::of_oxc_call(c);
        let is_exec = self.checked.regexp_library_execs.contains(&site);
        if !is_exec && !self.checked.regexp_library_tests.contains(&site) {
            return Ok(None);
        }
        if c.optional || m.optional || c.type_arguments.is_some() || c.arguments.len() != 1 {
            return Ok(None);
        }
        let constant = self.constant_pattern(&site);
        let Some(constant) = constant else {
            let (Some(shape), Some(function)) = (
                self.regexp_value_shape,
                if is_exec {
                    self.regexp_value_exec
                } else {
                    self.regexp_value_test
                },
            ) else {
                return Ok(None);
            };
            let receiver = self.expr(&m.object)?;
            let arguments = self.arguments(&c.arguments)?;
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::ObjectMethod,
                    shape: Some(shape),
                },
                receiver: Some(Box::new(receiver)),
                arguments,
            }));
        };
        let Some(argument) = c.arguments.first().and_then(Argument::as_expression) else {
            return Ok(None);
        };
        let pattern_span = m.object.span();
        let Some((compiled, _flags)) = typeudon_frontend_regexp::regexp_lower::compile_constant(
            &constant, true, is_exec, true,
        ) else {
            return Ok(None);
        };
        let pattern = LiteralPattern {
            raw: constant.source.literal_text(),
            span: pattern_span,
            compiled: &compiled,
        };
        if compiled.sticky && (compiled.backtracks || is_exec && compiled.groups > 0) {
            return self.sticky_value_call(c, &m.object, is_exec);
        }
        if constant.initialized {
            return self.literal_test_call(&pattern, argument, is_exec);
        }
        if !is_exec {
            return self
                .held_literal_test(&m.object, &pattern, argument)
                .map(Some);
        }
        // `exec` gives the match itself, so the read comes first and not as part of the answer.
        self.after_read(&m.object, |builder| {
            builder
                .literal_test_call(&pattern, argument, true)?
                .ok_or_else(|| anyhow::anyhow!("a constant pattern has no `exec` lowering"))
        })
        .map(Some)
    }

    /// `test` of the literal `pattern` that the constant `held` holds, which is read too. Why as
    /// `test !== (held !== held)`: the subject is lowered once and nothing runs before it, so
    /// a callback in it can still be written as a loop in front of the statement, and the read,
    /// which only fails before the declaration, is never skipped.
    fn held_literal_test(
        &mut self,
        held: &Expression<'_>,
        pattern: &LiteralPattern<'_>,
        argument: &Expression<'_>,
    ) -> Result<h::ExprKind> {
        let span = held.span();
        // A constant's literal keeps no state, so `test` of it always has a lowering.
        let test = self
            .literal_test_call(pattern, argument, false)?
            .ok_or_else(|| anyhow::anyhow!("a constant pattern has no `test` lowering"))?;
        let test = self.synthetic(test, span);
        let (left, right) = (self.expr(held)?, self.expr(held)?);
        let unread = h::ExprKind::Binary {
            operator: h::BinaryOperator::StrictInequality,
            left: Box::new(left),
            right: Box::new(right),
        };
        Ok(h::ExprKind::Binary {
            operator: h::BinaryOperator::StrictInequality,
            left: Box::new(test),
            right: Box::new(self.synthetic(unread, span)),
        })
    }

    /// `match(..) !== null` and `exec(..) !== null`, and their negations, of a pattern written at
    /// the call or held by a constant: the result is only asked whether there is a match, which
    /// is what `test` of the literal answers, without building the array.
    pub(super) fn regexp_presence_test(
        &mut self,
        v: &BinaryExpression<'_>,
    ) -> Result<Option<h::ExprKind>> {
        use oxc_syntax::operator::BinaryOperator as Op;
        let present = match v.operator {
            Op::StrictInequality | Op::Inequality => true,
            Op::StrictEquality | Op::Equality => false,
            _ => return Ok(None),
        };
        if self.checked.generated.regexp_prefix.is_none() {
            return Ok(None);
        }
        let call = match (&v.left, &v.right) {
            (call, Expression::NullLiteral(_)) | (Expression::NullLiteral(_), call) => call,
            _ => return Ok(None),
        };
        let Expression::CallExpression(c) = call.without_parentheses() else {
            return Ok(None);
        };
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return Ok(None);
        };
        let [argument] = c.arguments.as_slice() else {
            return Ok(None);
        };
        let Some(argument) = argument.as_expression() else {
            return Ok(None);
        };
        if c.optional || m.optional || c.type_arguments.is_some() {
            return Ok(None);
        }
        let site = Site::of_oxc_call(c);
        let (pattern, subject) = if self.checked.regexp_string_matches.contains(&site) {
            (argument, &m.object)
        } else if self.checked.regexp_library_execs.contains(&site) {
            (&m.object, argument)
        } else {
            return Ok(None);
        };
        let Some(constant) = self.constant_pattern(&site) else {
            return Ok(None);
        };
        let held = (!constant.initialized).then_some(pattern);
        let pattern_span = pattern.span();
        let Some((compiled, _)) =
            typeudon_frontend_regexp::regexp_lower::compile_constant(&constant, true, false, true)
        else {
            return Ok(None);
        };
        // A `y` search that needs the backtracking matcher takes the value the literal makes.
        if compiled.sticky && compiled.backtracks {
            return Ok(None);
        }
        let pattern = LiteralPattern {
            raw: constant.source.literal_text(),
            span: pattern_span,
            compiled: &compiled,
        };
        let test = match held {
            Some(held) => Some(self.held_literal_test(held, &pattern, subject)?),
            None => self.literal_test_call(&pattern, subject, false)?,
        };
        let Some(test) = test else {
            return Ok(None);
        };
        if present {
            return Ok(Some(test));
        }
        Ok(Some(h::ExprKind::Unary {
            operator: h::UnaryOperator::LogicalNot,
            argument: Box::new(self.synthetic(test, c.span)),
        }))
    }

    /// A `y` literal whose groups or backtracking need the value the literal makes.
    fn sticky_value_call(
        &mut self,
        c: &CallExpression<'_>,
        pattern: &Expression<'_>,
        is_exec: bool,
    ) -> Result<Option<h::ExprKind>> {
        let (Some(shape), Some(function)) = (
            self.regexp_value_shape,
            if is_exec {
                self.regexp_value_exec
            } else {
                self.regexp_value_test
            },
        ) else {
            return Ok(None);
        };
        let receiver = self.expr(pattern)?;
        let arguments = self.arguments(&c.arguments)?;
        Ok(Some(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::ObjectMethod,
                shape: Some(shape),
            },
            receiver: Some(Box::new(receiver)),
            arguments,
        }))
    }

    /// The constant the pattern operand of `site` can be lowered from, as its literal.
    pub(super) fn constant_pattern(
        &self,
        site: &Site<typeudon_frontend_registration::site::CallExpr>,
    ) -> Option<typeudon_frontend_registration::check::ConstantPattern> {
        self.regexp_constants.get(site).cloned()
    }

    fn literal_test_call(
        &mut self,
        pattern: &LiteralPattern<'_>,
        argument: &Expression<'_>,
        is_exec: bool,
    ) -> Result<Option<h::ExprKind>> {
        let LiteralPattern {
            raw,
            span: pattern_span,
            compiled,
        } = *pattern;
        if !is_exec && let Some(plain) = &compiled.plain {
            let subject = self.expr(argument)?;
            // A literal is a fresh object at each evaluation, so `y` matches at 0 only.
            let at_start = plain.at_start || compiled.sticky;
            return Ok(Some(self.plain_test(
                subject,
                &plain.text,
                (at_start, plain.at_end),
                pattern_span,
            )));
        }
        let (function, exec_args) = if is_exec {
            let function = if compiled.sticky {
                if compiled.groups > 0 || compiled.backtracks {
                    return Ok(None);
                }
                self.regexp_match_at_start
            } else if compiled.groups > 0 && compiled.optional_groups.contains(&true) {
                self.regexp_match_first_optional
            } else if compiled.groups > 0 {
                self.regexp_match_first
            } else if compiled.backtracks {
                self.regexp_match_groups
            } else {
                self.regexp_match
            };
            (function, true)
        } else {
            if compiled.sticky && compiled.backtracks {
                return Ok(None);
            }
            let function = if compiled.sticky {
                self.regexp_at_start
            } else if compiled.backtracks {
                self.regexp_test_groups
            } else {
                self.regexp_test
            };
            (function, false)
        };
        if !is_exec
            && !compiled.sticky
            && !compiled.backtracks
            && let Some(raw) = raw
            && let Some(prefix) = self.checked.generated.regexp_prefix.as_deref()
            && let Some(&matcher) = self
                .regexp_matchers
                .get(&typeudon_frontend_regexp::regexp_dfa::name(prefix, raw))
        {
            let subject = self.expr(argument)?;
            return Ok(Some(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function: matcher,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments: vec![subject],
            }));
        }
        let Some(function) = function else {
            return Ok(None);
        };
        let items = compiled
            .program
            .iter()
            .map(|instruction| {
                h::ArrayItem::Element(
                    self.literal(h::Literal::Number(f64::from(*instruction)), pattern_span),
                )
            })
            .collect();
        let program = self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::Number),
                items,
            },
            pattern_span,
        );
        let subject = self.expr(argument)?;
        let mut arguments = vec![program, subject];
        if exec_args {
            if compiled.sticky {
            } else if compiled.groups > 0 {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                    pattern_span,
                ));
            } else if compiled.backtracks {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(false)),
                    pattern_span,
                ));
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                    pattern_span,
                ));
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(!compiled.memo_blocked)),
                    pattern_span,
                ));
            } else {
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(false)),
                    pattern_span,
                ));
            }
        } else if compiled.backtracks && !compiled.sticky {
            arguments.push(self.synthetic(
                h::ExprKind::Literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64)),
                pattern_span,
            ));
        }
        Ok(Some(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments,
        }))
    }

    fn unmatched_member_call(
        &mut self,
        c: &CallExpression<'_>,
        m: &StaticMemberExpression<'_>,
        chain: bool,
    ) -> Result<h::CallTarget> {
        typeudon_hir::ensure_supported!(
            !self
                .checked
                .arrays
                .external_array_members
                .contains(&Site::of_oxc(m)),
            "{}",
            h::ValueType::EXTERNAL_ARRAY_READ_ONLY
        );
        // Only the built-in method (authenticated by its checker declaration) gets these
        // reasons; a same-named project member keeps its own handling.
        if let Some(method) = self
            .checked
            .host_calls
            .refused_string_calls
            .get(&Site::of_oxc(m))
        {
            return Err(unsupported(
                refused_string_method_reason(*method).to_owned(),
                c.span,
            ));
        }
        if is_json_parse(m) {
            return Err(unsupported(
                typeudon_frontend_registration::unsafe_assertions::JSON_PARSE_REFUSAL.to_owned(),
                c.span,
            ));
        }
        if self
            .checked
            .host_calls
            .array_callback_calls
            .contains_key(&Site::of_oxc(m))
        {
            return Err(unsupported(
                format!(
                    "the array method `{}` runs its callback as a loop in front of its statement, and code that runs before it in the same statement (a call, an assignment, or a callback with effects) would then run after it: move the call into a statement of its own",
                    m.property.name
                ),
                c.span,
            ));
        }
        if self
            .checked
            .project_calls
            .unproven_literal_calls
            .contains(&Site::of_oxc(m))
        {
            return Err(unsupported(
                format!(
                    "unsupported call {}: the compiler cannot tell which object literal this receiver holds, so it does not know whose method runs; call the method through the variable that is initialized with the literal, or make the object an instance of a class",
                    m.property.name
                ),
                c.span,
            ));
        }
        if chain || m.optional {
            return Err(unsupported(unmatched_call_reason(&m.property.name), c.span));
        }
        if !matches!(&m.object, Expression::Identifier(_)) {
            return Err(unsupported(unmatched_call_reason(&m.property.name), c.span));
        }
        let method = self
            .checked
            .host_calls
            .log_calls
            .get(&typeudon_frontend_registration::site::Site::of_oxc(m))
            .copied()
            .ok_or_else(|| unsupported(unmatched_call_reason(&m.property.name), c.span))?;
        if method.format == h::LogFormat::Unity && c.arguments.len() != 1 {
            return Err(unsupported(unmatched_call_reason(&m.property.name), c.span));
        }
        Ok(h::CallTarget::Host(match method.format {
            h::LogFormat::Unity => h::HostCall::DebugLog(method.level),
            h::LogFormat::Console => h::HostCall::ConsoleLog(method.level),
        }))
    }

    /// Only a member call on a checked rest pattern's generated root is a rest copy.
    /// Resolve the actual receiver binding: an authored call never gets this authority
    /// from its name or from a coincident source position.
    fn is_array_rest_slice(&self, member: &StaticMemberExpression<'_>) -> bool {
        if member.optional {
            return false;
        }
        let Expression::Identifier(receiver) = &member.object else {
            return false;
        };
        let Some(crate::tsnormalize::SyntheticBinding::ArrayDestructureRoot { origin }) = receiver
            .reference_id
            .get()
            .and_then(|id| self.normalized.scoping.get_reference(id).symbol_id())
            .and_then(|symbol| self.generated.locals.get(&symbol))
        else {
            return false;
        };
        self.checked.host_calls.array_rest_patterns.contains(origin)
    }

    pub(super) fn member_host(&self, m: &StaticMemberExpression<'_>) -> Option<h::HostCall> {
        let p = m.property.span.start;
        let generated_native = if let Expression::Identifier(receiver) = &m.object {
            receiver
                .reference_id
                .get()
                .and_then(|id| self.generated.native_calls.get(&id))
                .copied()
        } else {
            None
        };
        if let Some(member) = generated_native {
            Some(h::HostCall::Native(member))
        } else if let Some((kind, member)) = self.checked.host_calls.map_calls.get(&Site::of_oxc(m))
        {
            Some(h::HostCall::Map(*kind, *member))
        } else if let Some(&elements) = self
            .checked
            .host_calls
            .array_concat_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayConcat { elements })
        } else if self
            .checked
            .host_calls
            .array_slice_calls
            .contains(&Site::of_oxc(m))
            || self.is_array_rest_slice(m)
        {
            Some(h::HostCall::ArraySlice)
        } else if self
            .checked
            .host_calls
            .typed_array_subarray_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::TypedArraySubarray)
        } else if self
            .checked
            .host_calls
            .array_push_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayPush)
        } else if self
            .checked
            .host_calls
            .array_unshift_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayUnshift)
        } else if self
            .checked
            .host_calls
            .array_splice_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArraySplice)
        } else if self
            .checked
            .host_calls
            .array_pop_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayPop)
        } else if self
            .checked
            .host_calls
            .array_shift_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayShift)
        } else if self
            .checked
            .host_calls
            .array_reverse_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayReverse)
        } else if self
            .checked
            .host_calls
            .array_copy_within_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayCopyWithin)
        } else if self
            .checked
            .host_calls
            .array_fill_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayFill)
        } else if self
            .checked
            .host_calls
            .inspector_index_of_calls
            .contains(&Site::of_oxc(m))
            || self
                .checked
                .host_calls
                .array_index_of_calls
                .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayIndexOf)
        } else if self
            .checked
            .host_calls
            .array_includes_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayIncludes)
        } else if self
            .checked
            .host_calls
            .array_last_index_of_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayLastIndexOf)
        } else if self
            .checked
            .host_calls
            .array_join_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::ArrayJoin)
        } else if self
            .checked
            .host_calls
            .min_int64_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::MinInt64)
        } else if let Some(v) = self
            .checked
            .host_calls
            .native_byte_array_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemNativeByteArray(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .int32_array_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemInt32Array(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .boolean_array_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemBooleanArray(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .single_array_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemSingleArray(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .int64_array_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemInt64Array(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .byte_array_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemByteArray(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .system_array_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemArray(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .string_op_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::SystemString(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .bit_converter_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::BitConverter(*v))
        } else if let Some(v) = self.checked.host_calls.convert_calls.get(&Site::of_oxc(m)) {
            Some(h::HostCall::Convert(*v))
        } else if let Some(v) = self.checked.host_calls.native_calls.get(&Site::of_oxc(m)) {
            Some(h::HostCall::Native(*v))
        } else if let Some(predicate) = self
            .checked
            .host_calls
            .number_predicate_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::NumberPredicate(*predicate))
        } else if self
            .checked
            .host_calls
            .string_from_char_code_calls
            .contains(&Site::of_oxc(m))
        {
            Some(h::HostCall::StringFromCharCode)
        } else if self
            .checked
            .host_calls
            .date_now_calls
            .contains(&Site::of_oxc(m))
            || self.generated.date_now_rewritten.contains(&SourceOffset(p))
        {
            Some(h::HostCall::DateNow)
        } else if let Some(v) = self.checked.host_calls.math_calls.get(&Site::of_oxc(m)) {
            Some(h::HostCall::Math(*v))
        } else if let Some(v) = self.checked.host_calls.mathf_calls.get(&Site::of_oxc(m)) {
            Some(h::HostCall::Mathf(*v))
        } else if let Some(v) = self
            .checked
            .host_calls
            .udon_converter_calls
            .get(&Site::of_oxc(m))
        {
            Some(h::HostCall::UdonConvert(*v))
        } else {
            checked_string_member_host(self.checked, m)
        }
    }
    /// The `typeof Class` argument of an external call, which must be the authenticated class.
    #[inline(never)]
    fn checked_class_argument(
        &self,
        c: &CallExpression<'_>,
        host: h::HostCall,
    ) -> Result<Option<(usize, &'static str)>> {
        let class_argument = Self::external_class_argument(host);
        // Without an explicit type argument the overload is chosen by default constraint, which
        // would silently look up the first declared class.
        if let Some(clr) = Self::external_generic_class(host) {
            // The supplied type must be the authenticated host class the overload was chosen
            // for; `any`, `never` or a lookalike would otherwise query the overload's class.
            let named = c.type_arguments.as_ref().and_then(|arguments| {
                let [TSType::TSTypeReference(reference)] = arguments.params.as_slice() else {
                    return None;
                };
                let TSTypeName::IdentifierReference(name) = &reference.type_name else {
                    return None;
                };
                match self.checked.references.host_references.get(
                    &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
                ) {
                    Some(crate::check::HostSymbol::External(class)) => Some(class.0.clr),
                    _ => None,
                }
            });
            typeudon_hir::ensure_supported!(
                named == Some(clr),
                "a generic component lookup requires its class as an explicit type argument"
            );
        }
        if let Some((position, clr)) = class_argument {
            typeudon_hir::ensure_supported!(
                matches!(c.arguments.get(position).and_then(Argument::as_expression),
                Some(Expression::Identifier(id)) if matches!(
                    self.checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)),
                    Some(crate::check::HostSymbol::External(class)) if class.0.clr == clr
                )),
                "a component lookup requires the class itself as its type argument"
            );
        }
        Ok(class_argument)
    }
    #[inline(never)]
    fn arguments_except(
        &mut self,
        args: &oxc_allocator::Vec<'_, Argument<'_>>,
        skipped: Option<usize>,
    ) -> Result<Vec<h::Expr>> {
        self.arguments_with_spreads(args, skipped)
    }
    /// The position and class of the `typeof Class` argument an external call passes as a type.
    fn external_class_argument(host: h::HostCall) -> Option<(usize, &'static str)> {
        match host {
            h::HostCall::Native(h::NativeMember::External(member)) => match &member.access {
                h::ExternalAccess::Method {
                    type_argument: Some((position, clr, false)),
                    ..
                } => Some((*position, *clr)),
                _ => None,
            },
            _ => None,
        }
    }
    /// The class an external call takes as a type argument, `GetComponent<Class>()`.
    fn external_generic_class(host: h::HostCall) -> Option<&'static str> {
        match host {
            h::HostCall::Native(h::NativeMember::External(member)) => match &member.access {
                h::ExternalAccess::Method {
                    type_argument: Some((_, clr, true)),
                    ..
                } => Some(clr),
                _ => None,
            },
            _ => None,
        }
    }
    fn validate_host_arity(host: h::HostCall, argument_count: usize) -> Result<()> {
        let arity = match host {
            h::HostCall::Map(_, op) => Some(op.arity()),
            h::HostCall::SystemArray(op) => Some(op.arity()),
            h::HostCall::SystemByteArray(h::ByteArrayCall::Get)
            | h::HostCall::SystemNativeByteArray(h::ByteArrayCall::Get)
            | h::HostCall::SystemInt32Array(h::ByteArrayCall::Get)
            | h::HostCall::SystemInt64Array(h::ByteArrayCall::Get)
            | h::HostCall::SystemBooleanArray(h::ByteArrayCall::Get)
            | h::HostCall::SystemSingleArray(h::ByteArrayCall::Get)
            | h::HostCall::MinInt64
            | h::HostCall::BitConverter(_) => Some(2),
            h::HostCall::SystemString(h::StringOp::Length) => Some(1),
            h::HostCall::SystemString(h::StringOp::CharCodeAt) => Some(2),
            h::HostCall::SystemString(h::StringOp::Substring | h::StringOp::Replace) => Some(3),
            h::HostCall::SystemByteArray(h::ByteArrayCall::Set)
            | h::HostCall::SystemNativeByteArray(h::ByteArrayCall::Set)
            | h::HostCall::SystemInt32Array(h::ByteArrayCall::Set)
            | h::HostCall::SystemInt64Array(h::ByteArrayCall::Set)
            | h::HostCall::SystemBooleanArray(h::ByteArrayCall::Set)
            | h::HostCall::SystemSingleArray(h::ByteArrayCall::Set) => Some(3),
            h::HostCall::SystemByteArray(h::ByteArrayCall::Length | h::ByteArrayCall::Create)
            | h::HostCall::SystemNativeByteArray(
                h::ByteArrayCall::Length | h::ByteArrayCall::Create,
            )
            | h::HostCall::SystemInt32Array(h::ByteArrayCall::Length | h::ByteArrayCall::Create)
            | h::HostCall::SystemInt64Array(h::ByteArrayCall::Length | h::ByteArrayCall::Create)
            | h::HostCall::SystemBooleanArray(
                h::ByteArrayCall::Length | h::ByteArrayCall::Create,
            )
            | h::HostCall::SystemSingleArray(h::ByteArrayCall::Length | h::ByteArrayCall::Create) => {
                Some(1)
            }
            h::HostCall::Math(h::MathIntrinsic::Hypot) => {
                typeudon_hir::ensure_supported!(
                    (1..=3).contains(&argument_count),
                    "Math.hypot takes one to three values"
                );
                None
            }
            h::HostCall::Math(intrinsic) => intrinsic.fixed_arity(),
            h::HostCall::StringFromCharCode => None,
            h::HostCall::Convert(_)
            | h::HostCall::UdonConvert(_)
            | h::HostCall::NumberPredicate(_) => Some(1),
            h::HostCall::Mathf(
                h::MathfIntrinsic::Clamp
                | h::MathfIntrinsic::ClampInt
                | h::MathfIntrinsic::Lerp
                | h::MathfIntrinsic::MoveTowards
                | h::MathfIntrinsic::LerpAngle
                | h::MathfIntrinsic::MoveTowardsAngle
                | h::MathfIntrinsic::SmoothStep
                | h::MathfIntrinsic::InverseLerp
                | h::MathfIntrinsic::LerpUnclamped,
            ) => Some(3),
            h::HostCall::Mathf(
                h::MathfIntrinsic::Min
                | h::MathfIntrinsic::Max
                | h::MathfIntrinsic::Pow
                | h::MathfIntrinsic::Atan2
                | h::MathfIntrinsic::PerlinNoise
                | h::MathfIntrinsic::LogBase
                | h::MathfIntrinsic::Repeat
                | h::MathfIntrinsic::PingPong
                | h::MathfIntrinsic::DeltaAngle
                | h::MathfIntrinsic::Approximately
                | h::MathfIntrinsic::MinInt
                | h::MathfIntrinsic::MaxInt
                | h::MathfIntrinsic::SingleAdd
                | h::MathfIntrinsic::SingleSubtract
                | h::MathfIntrinsic::SingleMultiply
                | h::MathfIntrinsic::SingleDivide
                | h::MathfIntrinsic::SingleLessThan
                | h::MathfIntrinsic::SingleLessThanOrEqual
                | h::MathfIntrinsic::SingleGreaterThan
                | h::MathfIntrinsic::SingleGreaterThanOrEqual
                | h::MathfIntrinsic::SystemPow,
            ) => Some(2),
            h::HostCall::Mathf(_) => Some(1),
            h::HostCall::NumberToLong { .. } => Some(1),
            h::HostCall::StringToString { .. }
            | h::HostCall::ArrayPop
            | h::HostCall::ArrayShift
            | h::HostCall::ArrayReverse
            | h::HostCall::DateNow => Some(0),
            h::HostCall::TypedArraySet => Some(4),
            h::HostCall::ArrayCopyWithin => {
                typeudon_hir::ensure_supported!(
                    (2..=3).contains(&argument_count),
                    "copyWithin takes a target, a start and an optional end"
                );
                None
            }
            h::HostCall::ArrayIndexOf
            | h::HostCall::ArrayLastIndexOf
            | h::HostCall::ArrayIncludes => {
                typeudon_hir::ensure_supported!(
                    (1..=2).contains(&argument_count),
                    "array search takes a searched element and an optional fromIndex"
                );
                None
            }
            h::HostCall::ArrayFill => {
                typeudon_hir::ensure_supported!(
                    (1..=3).contains(&argument_count),
                    "fill takes a value, a start and an optional end"
                );
                None
            }
            h::HostCall::ArrayJoin => {
                typeudon_hir::ensure_supported!(
                    argument_count <= 1,
                    "join takes an optional separator only"
                );
                None
            }
            h::HostCall::StringTransform(_) => Some(0),
            h::HostCall::StringSplit => {
                typeudon_hir::ensure_supported!(
                    (1..=2).contains(&argument_count),
                    "split takes a separator and optionally a limit"
                );
                None
            }
            h::HostCall::StringSearch(
                h::StringSearch::CharCodeAt
                | h::StringSearch::CharAt
                | h::StringSearch::CodePointAt
                | h::StringSearch::Repeat,
            ) => Some(1),
            h::HostCall::StringSearch(h::StringSearch::Concat) => None,
            h::HostCall::StringSearch(_) => {
                typeudon_hir::ensure_supported!(
                    (1..=2).contains(&argument_count),
                    "string search requires one or two arguments"
                );
                None
            }
            h::HostCall::StringSlice
            | h::HostCall::ArraySlice
            | h::HostCall::TypedArraySubarray => {
                typeudon_hir::ensure_supported!(
                    argument_count <= 2,
                    "slice supports at most two arguments"
                );
                None
            }
            h::HostCall::Native(member) => match member.arity() {
                Some(n) => Some(n),
                None => bail!("native member is not callable"),
            },
            _ => None,
        };
        if let Some(n) = arity {
            ensure!(argument_count == n, "host call arity mismatch")
        }
        Ok(())
    }
}

pub(super) mod behaviour;
pub(super) use behaviour::BehaviourCallFunction;
mod json_constructors;
pub(super) mod json_made;
pub(super) mod json_shapes;
pub(super) mod key_lists;
pub(super) use json_constructors::ConstructorOrder;
pub(super) use json_made::DeferredJsonMade;
pub(super) use key_lists::{DeferredKeys, KeyQuery};
pub(super) mod events;

/// The checked String members lowered directly to one host call. Helper-based calls and
/// unknown methods have no answer here. The Site facts authenticate the library declaration.
pub(super) fn checked_string_member_host(
    checked: &check::CheckedSource,
    m: &StaticMemberExpression<'_>,
) -> Option<h::HostCall> {
    if let Some(operation) = checked
        .host_calls
        .string_transform_calls
        .get(&Site::of_oxc(m))
    {
        Some(h::HostCall::StringTransform(*operation))
    } else if let Some(operation) = checked.host_calls.string_search_calls.get(&Site::of_oxc(m)) {
        Some(h::HostCall::StringSearch(*operation))
    } else if checked
        .host_calls
        .string_slice_calls
        .contains(&Site::of_oxc(m))
    {
        Some(h::HostCall::StringSlice)
    } else if checked
        .host_calls
        .string_split_calls
        .contains(&Site::of_oxc(m))
    {
        Some(h::HostCall::StringSplit)
    } else if checked
        .host_calls
        .string_to_string_calls
        .contains(&Site::of_oxc(m))
    {
        Some(h::HostCall::StringToString {
            optional_receiver: m.optional,
        })
    } else {
        None
    }
}

/// A call of the host member `host` on `receiver`.
fn string_call(host: h::HostCall, receiver: h::Expr, arguments: Vec<h::Expr>) -> h::ExprKind {
    h::ExprKind::Call {
        target: h::CallTarget::Host(host),
        receiver: Some(Box::new(receiver)),
        arguments,
    }
}

impl Builder<'_> {
    /// `JSON.stringify(object)` as the text of its properties: a number is written as its
    /// number text, or `null` when it is not finite, a boolean as `true` or `false`, and a string
    /// as the string helper's JSON string literal.
    fn json_stringify(
        &mut self,
        call: &CallExpression<'_>,
        properties: &[crate::check::JsonProperty],
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !call.optional && call.type_arguments.is_none() && call.arguments.len() == 1,
            "JSON.stringify takes the object directly"
        );
        let Some(object @ (Expression::Identifier(_) | Expression::ThisExpression(_))) = call
            .arguments[0]
            .as_expression()
            .map(super::expressions::transparent)
        else {
            return Err(typeudon_hir::Unsupported::reject(
                "JSON.stringify of an expression is supported only where it is evaluated in order before its statement (not in a parameter default, field initializer or loop update)",
            ));
        };
        self.json_object(JsonBase::Ast(object), &[], properties, call.span)
    }

    /// The text of a named boolean, number or string: `true` or `false`, the number text or
    /// `null` when it is not finite, the JSON string literal, and `null` for a `null`. The name is
    /// read more than once, which a name allows.
    fn json_scalar(
        &mut self,
        value: &Expression<'_>,
        element: crate::check::JsonElement,
        nullable: bool,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let text = match element {
            crate::check::JsonElement::Boolean => h::ExprKind::Template {
                quasis: vec!["".into(), "".into()],
                expressions: vec![self.expr(value)?],
            },
            crate::check::JsonElement::String => {
                let Some(escape) = self.json.string else {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_JSON_STRING,
                    ));
                };
                Self::helper_call(escape, vec![self.expr(value)?])
            }
            crate::check::JsonElement::Number => {
                let Some(_) = self.number_text else {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_NUMBER_TEXT,
                    ));
                };
                let difference = h::ExprKind::Binary {
                    operator: h::BinaryOperator::Subtraction,
                    left: Box::new(self.expr(value)?),
                    right: Box::new(self.expr(value)?),
                };
                let difference = self.synthetic(difference, span);
                let zero = self.literal(h::Literal::Number(0.0), span);
                let finite = self.synthetic(
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::StrictEquality,
                        left: Box::new(difference),
                        right: Box::new(zero),
                    },
                    span,
                );
                let printed = Self::number_text_kind(self.expr(value)?);
                let printed = self.synthetic(printed, span);
                let null = self.literal(h::Literal::String("null".to_owned()), span);
                h::ExprKind::Conditional {
                    test: Box::new(finite),
                    yes: Box::new(printed),
                    no: Box::new(null),
                }
            }
        };
        if !nullable {
            return Ok(text);
        }
        let null = self.literal(h::Literal::Null, span);
        let is_null = h::ExprKind::Binary {
            operator: h::BinaryOperator::StrictEquality,
            left: Box::new(self.expr(value)?),
            right: Box::new(null),
        };
        let is_null = self.synthetic(is_null, span);
        let text = self.synthetic(text, span);
        let written = self.literal(h::Literal::String("null".to_owned()), span);
        Ok(h::ExprKind::Conditional {
            test: Box::new(is_null),
            yes: Box::new(written),
            no: Box::new(text),
        })
    }

    /// The text of the object whose properties are `properties` and whose parents, from the one
    /// `JSON.stringify` was called on, are `parents`.
    fn json_object(
        &mut self,
        object: JsonBase<'_, '_>,
        parents: &[&crate::check::JsonProperty],
        properties: &[crate::check::JsonProperty],
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !properties.iter().any(|property| self
                .checked
                .object_facts
                .tuple_shapes
                .contains(&property.target.shape)),
            "JSON.stringify of a record type that has the fields of a tuple in the program is unsupported: its value may be the tuple, whose text is an array; give the record other property names, or write the text of its elements"
        );
        if let Some(order) = json_constructors::ConstructorOrder::of(properties) {
            self.json_constructed.push(order);
        }
        let mut quasis = Vec::new();
        let mut expressions = Vec::new();
        let mut text = String::from("{");
        for (index, property) in properties.iter().enumerate() {
            let path = |of| {
                let mut path = parents.to_vec();
                path.push(of);
                path
            };
            // A property name that is not an identifier needs the JSON escapes, which a name
            // from the source does not contain except for `"` and `\\`.
            ensure!(
                !property
                    .name
                    .chars()
                    .any(|c| c == '"' || c == '\\' || c.is_control()),
                "a property name that needs a JSON escape is unsupported"
            );
            let key = format!("\"{}\":", property.name);
            let value = self.json_property_value(object, &path(property))?;
            let before = &properties[..index];
            let comma = if before.is_empty() {
                Comma::Never
            } else if before.iter().any(|earlier| !earlier.optional) {
                Comma::Always
            } else {
                Comma::IfAnyPresent
            };
            if !property.optional && comma != Comma::IfAnyPresent {
                if comma == Comma::Always {
                    text.push(',');
                }
                text.push_str(&key);
                quasis.push(std::mem::take(&mut text).into());
                expressions.push(value);
                continue;
            }
            // The comma of a property that follows only absent properties is not written, so it
            // is decided by the values: `${comma}"key":${value}`, or nothing when undefined.
            let separator = match comma {
                Comma::Never => self.literal(h::Literal::String(String::new()), span),
                Comma::Always => self.literal(h::Literal::String(",".to_owned()), span),
                Comma::IfAnyPresent => {
                    let mut any: Option<h::Expr> = None;
                    for earlier in before {
                        let present = self.json_property_present(object, &path(earlier))?;
                        any = Some(match any {
                            None => present,
                            Some(previous) => self.synthetic(
                                h::ExprKind::Logical {
                                    operator: h::LogicalOperator::Or,
                                    left: Box::new(previous),
                                    right: Box::new(present),
                                },
                                span,
                            ),
                        });
                    }
                    let yes = self.literal(h::Literal::String(",".to_owned()), span);
                    let no = self.literal(h::Literal::String(String::new()), span);
                    self.synthetic(
                        h::ExprKind::Conditional {
                            test: Box::new(any.expect("an earlier property")),
                            yes: Box::new(yes),
                            no: Box::new(no),
                        },
                        span,
                    )
                }
            };
            let member = self.synthetic(
                h::ExprKind::Template {
                    quasis: vec!["".into(), key.into(), "".into()],
                    expressions: vec![separator, value],
                },
                span,
            );
            let piece = if property.optional {
                let present = self.json_property_present(object, &path(property))?;
                let none = self.literal(h::Literal::String(String::new()), span);
                self.synthetic(
                    h::ExprKind::Conditional {
                        test: Box::new(present),
                        yes: Box::new(member),
                        no: Box::new(none),
                    },
                    span,
                )
            } else {
                member
            };
            quasis.push(std::mem::take(&mut text).into());
            expressions.push(piece);
        }
        text.push('}');
        quasis.push(text.into());
        Ok(h::ExprKind::Template {
            quasis,
            expressions,
        })
    }

    /// The property at the end of `path`, read through the properties before it.
    fn json_property_read(
        &mut self,
        object: JsonBase<'_, '_>,
        path: &[&crate::check::JsonProperty],
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let mut value = self.json_base(object, span)?;
        if matches!(object, JsonBase::Itself(..)) {
            return Ok(value);
        }
        for property in path {
            let kind = h::ExprKind::Get {
                target: h::FieldTarget::Object {
                    shape: property.target.shape,
                    field: h::FieldId(property.target.field),
                },
                receiver: Some(Box::new(value)),
            };
            value = self.synthetic(kind, span);
        }
        Ok(value)
    }

    /// Whether the property is not `undefined`, which is when `JSON.stringify` writes it.
    fn json_property_present(
        &mut self,
        object: JsonBase<'_, '_>,
        path: &[&crate::check::JsonProperty],
    ) -> Result<h::Expr> {
        let span = object.span();
        let read = self.json_property_read(object, path, span)?;
        let undefined = self.literal(h::Literal::Undefined, span);
        Ok(self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(read),
                right: Box::new(undefined),
            },
            span,
        ))
    }

    /// The text of the value of a property that is present: `null` for a null, else the boolean
    /// text, the number text or the JSON string literal.
    /// The helper that writes an array of `rows` levels of one scalar type.
    fn json_array_helper(
        &self,
        element: crate::check::JsonElement,
        rows: usize,
    ) -> Result<h::FunctionId> {
        use crate::check::JsonElement::{Boolean, Number, String};
        let (helper, missing) = match (element, rows) {
            (Number, 0) => (self.json.numbers, typeudon_hir::DYNAMIC_NUMBER_TEXT),
            (Number, 1) => (self.json.number_rows, typeudon_hir::DYNAMIC_NUMBER_TEXT),
            (Number, 2) => (self.json.number_cubes, typeudon_hir::DYNAMIC_NUMBER_TEXT),
            (Number, _) => (
                self.json.number_hypercubes,
                typeudon_hir::DYNAMIC_NUMBER_TEXT,
            ),
            (Boolean, 0) => (self.json.booleans, typeudon_hir::DYNAMIC_JSON_STRING),
            (Boolean, 1) => (self.json.boolean_rows, typeudon_hir::DYNAMIC_JSON_STRING),
            (Boolean, 2) => (self.json.boolean_cubes, typeudon_hir::DYNAMIC_JSON_STRING),
            (Boolean, _) => (
                self.json.boolean_hypercubes,
                typeudon_hir::DYNAMIC_JSON_STRING,
            ),
            (String, 0) => (self.json.strings, typeudon_hir::DYNAMIC_JSON_STRING),
            (String, 1) => (self.json.string_rows, typeudon_hir::DYNAMIC_JSON_STRING),
            (String, 2) => (self.json.string_cubes, typeudon_hir::DYNAMIC_JSON_STRING),
            (String, _) => (
                self.json.string_hypercubes,
                typeudon_hir::DYNAMIC_JSON_STRING,
            ),
        };
        helper.ok_or_else(|| typeudon_hir::Unsupported::ask(missing))
    }

    /// The function that writes an array of scalars that may hold `null`.
    fn json_nullable_array_helper(
        &mut self,
        element: crate::check::JsonElement,
        holes: crate::check::JsonHoles,
    ) -> Result<h::FunctionId> {
        use crate::check::JsonElement::{Boolean, Number, String};
        use crate::check::JsonHoles::{Both, Null, Undefined};
        let json = &self.json;
        let (helper, missing) = match (element, holes) {
            (Number, Null) => (json.numbers_or_null, typeudon_hir::DYNAMIC_NUMBER_TEXT),
            (Number, Undefined) => (json.numbers_undefined, typeudon_hir::DYNAMIC_NUMBER_TEXT),
            (Number, Both) => (json.numbers_nullable, typeudon_hir::DYNAMIC_NUMBER_TEXT),
            (Boolean, Null) => (json.booleans_or_null, typeudon_hir::DYNAMIC_JSON_STRING),
            (Boolean, Undefined) => (json.booleans_undefined, typeudon_hir::DYNAMIC_JSON_STRING),
            (Boolean, Both) => (json.booleans_nullable, typeudon_hir::DYNAMIC_JSON_STRING),
            (String, Null) => (json.strings_or_null, typeudon_hir::DYNAMIC_JSON_STRING),
            (String, Undefined) => (json.strings_undefined, typeudon_hir::DYNAMIC_JSON_STRING),
            (String, Both) => (json.strings_nullable, typeudon_hir::DYNAMIC_JSON_STRING),
        };
        helper.ok_or_else(|| typeudon_hir::Unsupported::ask(missing))
    }

    fn json_property_value(
        &mut self,
        object: JsonBase<'_, '_>,
        path: &[&crate::check::JsonProperty],
    ) -> Result<h::Expr> {
        let span = object.span();
        let Some(property) = path.last() else {
            unreachable!("a property ends the path");
        };
        let property = *property;
        let value = if let crate::check::JsonValueKind::Made(made) = &property.kind {
            typeudon_hir::ensure_supported!(
                !property.nullable && !property.optional,
                "JSON.stringify of a property that holds the object a call makes requires the property to hold an object"
            );
            let argument = self.json_property_read(object, path, span)?;
            let call = self.json_made_call(made.clone(), argument, &property.name, span)?;
            self.synthetic(call, span)
        } else if let crate::check::JsonValueKind::MadeRows(made) = &property.kind {
            // The presence and null branches around this value guard the call, just as
            // they guard a scalar-array helper. Its argument is read only in the array arm.
            let argument = self.json_property_read(object, path, span)?;
            let call = self.json_made_rows_call(made.clone(), argument, span)?;
            self.synthetic(call, span)
        } else if let crate::check::JsonValueKind::Again(shape) = property.kind {
            let made = self.json_again(shape)?;
            let argument = self.json_property_read(object, path, span)?;
            let call = self.json_made_call(made, argument, &property.name, span)?;
            self.synthetic(call, span)
        } else if let crate::check::JsonValueKind::Object(children) = &property.kind {
            let text = self.json_object(object, path, children, span)?;
            self.synthetic(text, span)
        } else if let crate::check::JsonValueKind::HoleArray(element, holes) = property.kind {
            let helper = self.json_nullable_array_helper(element, holes)?;
            let array = self.json_property_read(object, path, span)?;
            let written = Self::helper_call(helper, vec![array]);
            self.synthetic(written, span)
        } else if let Some((element, rows)) = match property.kind {
            crate::check::JsonValueKind::Array(element) => Some((element, 0)),
            crate::check::JsonValueKind::Rows(element) => Some((element, 1)),
            crate::check::JsonValueKind::Cubes(element) => Some((element, 2)),
            crate::check::JsonValueKind::Hypercubes(element) => Some((element, 3)),
            _ => None,
        } {
            let helper = self.json_array_helper(element, rows)?;
            let array = self.json_property_read(object, path, span)?;
            let written = Self::helper_call(helper, vec![array]);
            self.synthetic(written, span)
        } else if matches!(property.kind, crate::check::JsonValueKind::Boolean) {
            self.json_property_read(object, path, span)?
        } else if matches!(property.kind, crate::check::JsonValueKind::String) {
            let Some(escape) = self.json.string else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_JSON_STRING,
                ));
            };
            let text = self.json_property_read(object, path, span)?;
            let escaped = Self::helper_call(escape, vec![text]);
            self.synthetic(escaped, span)
        } else {
            let Some(_) = self.number_text else {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_NUMBER_TEXT,
                ));
            };
            let first = self.json_property_read(object, path, span)?;
            let second = self.json_property_read(object, path, span)?;
            let third = self.json_property_read(object, path, span)?;
            let difference = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Subtraction,
                    left: Box::new(first),
                    right: Box::new(second),
                },
                span,
            );
            let zero = self.literal(h::Literal::Number(0.0), span);
            let finite = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(difference),
                    right: Box::new(zero),
                },
                span,
            );
            let printed = Self::number_text_kind(third);
            let printed = self.synthetic(printed, span);
            let null = self.literal(h::Literal::String("null".to_owned()), span);
            self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(finite),
                    yes: Box::new(printed),
                    no: Box::new(null),
                },
                span,
            )
        };
        if !property.nullable {
            return Ok(value);
        }
        let read = self.json_property_read(object, path, span)?;
        let null = self.literal(h::Literal::Null, span);
        let is_null = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictEquality,
                left: Box::new(read),
                right: Box::new(null),
            },
            span,
        );
        let text = self.literal(h::Literal::String("null".to_owned()), span);
        Ok(self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(is_null),
                yes: Box::new(text),
                no: Box::new(value),
            },
            span,
        ))
    }
}

/// Where the object `JSON.stringify` writes is read from: the name it was called on, or the
/// parameter of the function that writes an object a call made.
#[derive(Clone, Copy)]
pub(super) enum JsonBase<'e, 'a> {
    Ast(&'e Expression<'a>),
    Local(h::BindingId, oxc_span::Span),
    /// A local that is the value itself, whatever property describes it.
    Itself(h::BindingId, oxc_span::Span),
}

impl Builder<'_> {
    fn json_base(&mut self, base: JsonBase<'_, '_>, span: oxc_span::Span) -> Result<h::Expr> {
        match base {
            JsonBase::Ast(object) => self.expr(object),
            JsonBase::Local(binding, _) | JsonBase::Itself(binding, _) => {
                Ok(self.synthetic(h::ExprKind::Local(binding), span))
            }
        }
    }
}

impl JsonBase<'_, '_> {
    fn span(&self) -> oxc_span::Span {
        match self {
            Self::Ast(object) => object.span(),
            Self::Local(_, span) | Self::Itself(_, span) => *span,
        }
    }
}

/// Whether a property of `JSON.stringify` follows a comma.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Comma {
    Never,
    Always,
    /// Only when an earlier property was written, which depends on their values.
    IfAnyPresent,
}

/// Only the wording of an error that is raised either way: the call is refused whichever `JSON`
/// the name stands for.
fn is_json_parse(member: &StaticMemberExpression<'_>) -> bool {
    member.property.name == "parse"
        && matches!(&member.object, Expression::Identifier(id) if id.name == "JSON")
}

fn refused_string_method_reason(method: h::RefusedStringMethod) -> &'static str {
    match method {
        // Refused, not approximated: the result follows the host's locale collation
        // (`"a".localeCompare("B")` is -1 in en-US, `"ä".localeCompare("z")` is 1 in sv and -1 in
        // de), which no ordinal Udon comparison reproduces.
        h::RefusedStringMethod::LocaleCompare => {
            "localeCompare orders strings by the host's locale collation, which Udon cannot \
             reproduce; compare with `<` or `===` for an ordering the program defines"
        }
    }
}

/// Whether the callee is a member of a call that starts where `c` starts, as in
/// `parseFloat(text).toFixed(2)`. Why this is asked before a start-keyed fact is read: the fact
/// belongs to the inner call, and the outer call would otherwise take its lowering.
fn starts_on_inner_call(c: &CallExpression<'_>) -> bool {
    let object = match &c.callee {
        Expression::StaticMemberExpression(member) => &member.object,
        Expression::ComputedMemberExpression(member) => &member.object,
        _ => return false,
    };
    matches!(object, Expression::CallExpression(inner) if inner.span.start == c.span.start)
}

/// The reason of a member call that no lowering above matched: the generic path only takes
/// `Debug` and `console` logging calls.
fn unmatched_call_reason(method: &str) -> String {
    format!(
        "unsupported call {method}: no lowering matched this call's receiver, optionality, or argument types and count (the generic path only takes Debug and console logging calls)"
    )
}
