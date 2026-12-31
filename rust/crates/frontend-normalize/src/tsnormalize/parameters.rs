use super::*;
use oxc_ast_visit::Visit;
use typeudon_frontend_support::syntax_effects::is_constant;

/// The block used when moving a function or adding a parameter prelude.
/// The result of an expression arrow in a void context is discarded.
pub(super) fn arrow_body<'a>(
    body: ArrowFunctionBody<'a>,
    void: bool,
    ctx: &TraverseCtx<'a, ()>,
) -> oxc_allocator::Box<'a, FunctionBody<'a>> {
    use oxc_span::GetSpan;
    if let ArrowFunctionBody::FunctionBody(body) = body {
        return body;
    }
    let expression = body.into_expression();
    let span = expression.span();
    let statement = if void {
        Statement::new_expression_statement(span, expression, ctx)
    } else {
        Statement::new_return_statement(span, Some(expression), ctx)
    };
    FunctionBody::boxed(
        span,
        Vec::new_in(ctx),
        Vec::from_array_in([statement], ctx),
        ctx,
    )
}

/// A checked call may leave trailing arguments out. The dispatch has a
/// fixed arity. Use the value of an omitted argument even in a scope
/// where the identifier `undefined` is shadowed.
pub(super) fn complete<'a>(
    args: &mut Vec<'a, Argument<'a>>,
    arity: usize,
    ctx: &TraverseCtx<'a, ()>,
) {
    for _ in args.len()..arity {
        args.push(Argument::from(optional::undefined(ctx)));
    }
}

impl ClassNormalization<'_, '_> {
    pub(super) fn destructure_parameters<'a>(
        &mut self,
        function: &mut Function<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Some(scope) = function.scope_id.get() else {
            return;
        };
        let Some(body) = &mut function.body else {
            return;
        };
        self.destructure_pattern_parameters(&mut function.params, body, scope, ctx);
    }

    /// The same for an arrow function. An arrow whose body is an expression gets a block with that
    /// expression returned, which is what the expression means, so the pattern has a statement
    /// to precede; it is given back unchanged when the pattern stays where it is.
    pub(super) fn destructure_arrow_parameters<'a>(
        &mut self,
        arrow: &mut ArrowFunctionExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Some(scope) = arrow.scope_id.get() else {
            return;
        };
        if let ArrowFunctionBody::FunctionBody(body) = &mut arrow.body {
            self.destructure_pattern_parameters(&mut arrow.params, body, scope, ctx);
            return;
        }
        if !self.movable_patterns(&arrow.params) {
            return;
        }
        // Take the expression out and put it in a block as the returned value.
        let placeholder = FunctionBody::boxed(SPAN, Vec::new_in(ctx), Vec::new_in(ctx), ctx);
        let expression = std::mem::replace(
            &mut arrow.body,
            ArrowFunctionBody::FunctionBody(placeholder),
        )
        .into_expression();
        let returned = Statement::new_return_statement(SPAN, Some(expression), ctx);
        let mut body = FunctionBody::boxed(
            SPAN,
            Vec::new_in(ctx),
            Vec::from_array_in([returned], ctx),
            ctx,
        );
        if self.destructure_pattern_parameters(&mut arrow.params, &mut body, scope, ctx) {
            arrow.body = ArrowFunctionBody::FunctionBody(body);
            return;
        }
        let Some(Statement::ReturnStatement(returned)) = body.statements.pop() else {
            unreachable!("the block holds the returned expression")
        };
        let ReturnStatement { argument, .. } = returned.unbox();
        arrow.body = ArrowFunctionBody::from(argument.expect("the expression is returned"));
    }

    /// Moves the pattern of every pattern parameter into a declaration at the start of the body,
    /// in parameter order. Returns whether it did.
    fn destructure_pattern_parameters<'a>(
        &mut self,
        params: &mut FormalParameters<'a>,
        body: &mut FunctionBody<'a>,
        scope: ScopeId,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> bool {
        if !self.movable_patterns(params) {
            return false;
        }
        let mut body_bindings = BodyBindings::default();
        body_bindings.visit_function_body(body);
        let mut references = DefaultReferences {
            names: &body_bindings.0,
            collision: false,
        };
        for (index, parameter) in params.items.iter().enumerate() {
            if !is_pattern(&parameter.pattern) {
                continue;
            }
            references.visit_binding_pattern(&parameter.pattern);
            // A default of the list that names a binding of the pattern reads that parameter (in its
            // TDZ when the default comes first, otherwise the pattern's own value); once the binding lives in the body, the name would resolve
            // outside. The same holds for the pattern's own default.
            let mut introduced = PatternBindings::default();
            introduced.visit_binding_pattern(&parameter.pattern);
            let mut earlier = DefaultReferences {
                names: &introduced.0,
                collision: false,
            };
            for other in &params.items {
                earlier.visit_formal_parameter(other);
            }
            if earlier.collision {
                return false;
            }
            // A later parameter is still in its TDZ while the pattern runs; in the body it is not.
            let mut later = PatternBindings::default();
            for after in &params.items[index + 1..] {
                later.visit_binding_pattern(&after.pattern);
            }
            if let Some(rest) = &params.rest {
                later.visit_binding_pattern(&rest.rest.argument);
            }
            let mut forward = DefaultReferences {
                names: &later.0,
                collision: false,
            };
            forward.visit_binding_pattern(&parameter.pattern);
            if forward.collision {
                return false;
            }
        }
        if references.collision {
            return false;
        }
        let mut position = 0;
        for parameter in params.items.iter_mut() {
            if !is_pattern(&parameter.pattern) {
                continue;
            }
            let root = ctx.generate_uid("parameter", scope, SymbolFlags::FunctionScopedVariable);
            let pattern =
                std::mem::replace(&mut parameter.pattern, root.create_binding_pattern(ctx));
            let mut statement = Statement::new_variable_declaration(
                SPAN,
                VariableDeclarationKind::Let,
                Vec::from_array_in(
                    [VariableDeclarator::new(
                        SPAN,
                        pattern,
                        None,
                        Some(root.create_read_expression(ctx)),
                        false,
                        ctx,
                    )],
                    ctx,
                ),
                false,
                ctx,
            );
            let Statement::VariableDeclaration(declarations) = &mut statement else {
                unreachable!()
            };
            self.destructure_in_scope(declarations, scope, ctx);
            body.statements.insert(position, statement);
            position += 1;
        }
        true
    }

    /// Whether the parameter list has a pattern and every pattern can run in the body.
    ///
    /// Why a pattern may only move over parameters after it that cannot be told apart from where
    /// they are: the pattern's defaults and its read of the argument would run after those
    /// parameters' defaults, so a later default with an effect, or one that reads a binding of the
    /// pattern, keeps the refusal. A constant default has no effect.
    pub(super) fn movable_patterns(&self, params: &FormalParameters<'_>) -> bool {
        let mut first = None;
        for (index, parameter) in params.items.iter().enumerate() {
            if is_pattern(&parameter.pattern) {
                if !self.supports_pattern(&parameter.pattern) {
                    return false;
                }
                first.get_or_insert(index);
            } else if !matches!(parameter.pattern, BindingPattern::BindingIdentifier(_)) {
                return false;
            }
            if first.is_some_and(|first| index > first)
                && parameter
                    .initializer
                    .as_ref()
                    .is_some_and(|default| !is_constant(default))
            {
                return false;
            }
        }
        first.is_some()
            && params.rest.as_ref().is_none_or(|rest| {
                matches!(rest.rest.argument, BindingPattern::BindingIdentifier(_))
            })
    }
}

fn is_pattern(pattern: &BindingPattern<'_>) -> bool {
    matches!(
        pattern,
        BindingPattern::ObjectPattern(_) | BindingPattern::ArrayPattern(_)
    )
}

#[derive(Default)]
struct PatternBindings(HashSet<String>);
impl<'a> Visit<'a> for PatternBindings {
    fn visit_binding_identifier(&mut self, identifier: &BindingIdentifier<'a>) {
        self.0.insert(identifier.name.to_string());
    }
}

#[derive(Default)]
struct BodyBindings(HashSet<String>);
impl<'a> Visit<'a> for BodyBindings {
    fn visit_binding_identifier(&mut self, identifier: &BindingIdentifier<'a>) {
        self.0.insert(identifier.name.to_string());
    }
}
struct DefaultReferences<'s> {
    names: &'s HashSet<String>,
    collision: bool,
}
impl<'a> Visit<'a> for DefaultReferences<'_> {
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        // A reference resolved in the parameter environment must not acquire a
        // body-local binding when normalized TypeScript is parsed again.
        self.collision |= self.names.contains(identifier.name.as_str());
    }
}

/// A method whose function is now held as a value is an ordinary property of it.
pub(super) fn held_method(property: &mut ObjectProperty<'_>) {
    if !matches!(property.value, Expression::FunctionExpression(_)) {
        property.method = false;
    }
}

/// For an immediately invoked chain, flatten each checked argument group
/// into the call that already owns the receiver's tag or closure dispatch.
/// The outer invocation evaluates its arguments after every bound prefix.
pub(super) fn held_call<'a>(
    call: &mut CallExpression<'a>,
    facts: &crate::check::FunctionTagFacts,
    arity: usize,
    ctx: &TraverseCtx<'a, ()>,
) {
    use crate::check::FunctionOperation;
    use oxc_span::GetSpan;
    let span = crate::check::SourceSpan {
        start: call.span.start,
        end: call.span.end,
    };
    if let Some(operations) = facts.operations.get(&span) {
        let mut forwarded = None;
        let mut groups = std::vec::Vec::new();
        let mut receivers = std::vec::Vec::new();
        let mut target =
            std::mem::replace(&mut call.callee, Expression::new_null_literal(SPAN, ctx));
        let mut arguments =
            std::mem::replace(&mut call.arguments, Vec::with_capacity_in(arity, ctx));
        let mut bound = operations
            .last()
            .is_some_and(|step| step.operation == FunctionOperation::Bind);
        for step in operations.iter().rev() {
            if bound {
                groups.push(arguments);
                let Expression::CallExpression(inner) = target else {
                    unreachable!()
                };
                let inner = inner.unbox();
                target = inner.callee;
                arguments = inner.arguments;
            }
            let Expression::StaticMemberExpression(member) = target else {
                unreachable!()
            };
            target = member.unbox().object;
            let receiver = arguments.remove(0).into_expression();
            if let Some(width) = step.tuple_width {
                let tuple = arguments.pop().unwrap().into_expression();
                for position in 0..width {
                    let read = tuple_spread_host::tuple_position(
                        tuple.span(),
                        tuple.clone_in_with_semantic_ids(ctx.allocator()),
                        position,
                        ctx,
                    );
                    arguments.push(Argument::from(read));
                }
            } else if step.operation == FunctionOperation::Apply {
                let Some(Argument::ArrayExpression(list)) = arguments.pop() else {
                    unreachable!()
                };
                arguments.extend(
                    list.unbox()
                        .elements
                        .into_iter()
                        .map(|item| Argument::from(item.into_expression())),
                );
            }
            if step.forward_receiver {
                forwarded = Some(receiver);
            } else if let Some(slot) = step.receiver_before {
                receivers.push((slot, receiver));
            }
            bound = true;
        }
        call.callee = target;
        call.arguments.extend(arguments);
        for group in groups.into_iter().rev() {
            call.arguments.extend(group);
        }
        // Reading the callee after a receiver could select a reassigned
        // function. Keep each sequence inside its checked argument slot.
        let mut trailing = None;
        while let Some((slot, receiver)) = receivers.pop() {
            let mut sequence = Vec::new_in(ctx);
            sequence.push(receiver);
            while let Some((_, next)) = receivers.pop_if(|(index, _)| *index == slot) {
                sequence.push(next);
            }
            if slot == call.arguments.len() {
                // This sequence has no value to pass to dispatch. The
                // ordered call pass consumes it after saving earlier operands.
                sequence.push(optional::undefined(ctx));
                trailing = Some(Expression::new_sequence_expression(
                    call.span, sequence, ctx,
                ));
                continue;
            }
            let argument = call.arguments[slot].to_expression_mut();
            let value = std::mem::replace(argument, Expression::new_null_literal(SPAN, ctx));
            let span = value.span();
            sequence.push(value);
            *argument = Expression::new_sequence_expression(span, sequence, ctx);
        }
        let supplied = call.arguments.len();
        complete(&mut call.arguments, arity, ctx);
        if let Some(trailing) = trailing {
            // The remaining fixed-arity arguments are omission placeholders,
            // not evaluation steps of the authored invocation.
            call.arguments.insert(supplied, Argument::from(trailing));
        }
        if let Some(receiver) = forwarded {
            call.arguments.insert(0, Argument::from(receiver));
        }
    } else {
        complete(&mut call.arguments, arity, ctx);
    }
}
