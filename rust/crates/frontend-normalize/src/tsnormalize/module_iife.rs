//! A module-level declarator initialized by a call of a function expression written in it,
//! `const T = (() => { ...; return t; })(args)`, becomes a call of the module function that
//! expression is: the body runs at the same point of the module's evaluation with the same
//! arguments, and the variable takes what it returns.
//!
//! Why a module function and not the expression: the lowering resolves a call to a function of the
//! project, and a call of a function expression has no function to resolve. The parameters and the
//! body keep their nodes, so every fact the checker gave them stays valid; the signature is the
//! checker's for the expression (`CheckedSource::invoked_functions`). An asynchronous or generator
//! function, a named function expression (the name is bound inside it), a generic function and a
//! body that mentions `this` or `arguments` (an arrow reads the module's, a function its own)
//! stay as written.
use super::*;
use crate::check::SourceSpan;
use oxc_ast_visit::Visit;
use oxc_span::GetSpan;

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &CheckedSource,
    bindings: &mut Bindings,
) -> Scoping {
    if checked.invoked_functions.is_empty() {
        return scoping;
    }
    let mut pass = ModuleIife { checked, bindings };
    traverse_mut(&mut pass, allocator, program, scoping, ())
}

struct ModuleIife<'s> {
    checked: &'s CheckedSource,
    bindings: &'s mut Bindings,
}

/// Whether the function reads the `this` or the `arguments` of the function around it.
#[derive(Default)]
struct ReadsEnclosing(bool);

impl<'a> Visit<'a> for ReadsEnclosing {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.0 = true;
    }
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        if identifier.name == "arguments" {
            self.0 = true;
        }
    }
}

fn span_of(span: Span) -> SourceSpan {
    SourceSpan {
        start: span.start,
        end: span.end,
    }
}

/// The function expression the call invokes, through parentheses, when it is one to take.
fn invoked<'b, 'a>(
    call: &'b mut CallExpression<'a>,
    checked: &CheckedSource,
) -> Option<&'b mut Expression<'a>> {
    if call.optional || call.type_arguments.is_some() {
        return None;
    }
    let mut callee = &mut call.callee;
    while matches!(callee, Expression::ParenthesizedExpression(_)) {
        let Expression::ParenthesizedExpression(inner) = callee else {
            unreachable!()
        };
        callee = &mut inner.expression;
    }
    let (span, plain) = match &*callee {
        Expression::ArrowFunctionExpression(arrow) => (
            arrow.span,
            !arrow.r#async && arrow.type_parameters.is_none(),
        ),
        Expression::FunctionExpression(function) => (
            function.span,
            !function.r#async
                && !function.generator
                && function.id.is_none()
                && function.type_parameters.is_none()
                && function.body.is_some(),
        ),
        _ => return None,
    };
    if !plain || !checked.invoked_functions.contains_key(&span_of(span)) {
        return None;
    }
    let mut reads = ReadsEnclosing::default();
    match &*callee {
        Expression::ArrowFunctionExpression(arrow) => reads.visit_arrow_function_expression(arrow),
        Expression::FunctionExpression(function) => {
            reads.visit_function(function, oxc_syntax::scope::ScopeFlags::Function)
        }
        _ => unreachable!(),
    }
    (!reads.0).then_some(callee)
}

impl<'a> Traverse<'a, ()> for ModuleIife<'_> {
    fn enter_program(&mut self, program: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let mut declared = std::vec::Vec::new();
        for (index, statement) in program.body.iter_mut().enumerate() {
            let Statement::VariableDeclaration(declaration) = statement else {
                continue;
            };
            if declaration.declare
                || !matches!(
                    declaration.kind,
                    VariableDeclarationKind::Const | VariableDeclarationKind::Let
                )
            {
                continue;
            }
            for declarator in &mut declaration.declarations {
                if declarator.type_annotation.is_some() {
                    continue;
                }
                let Some(Expression::CallExpression(call)) = &mut declarator.init else {
                    continue;
                };
                let Some(function) = invoked(call, self.checked) else {
                    continue;
                };
                let placeholder = Expression::new_numeric_literal(
                    SPAN,
                    0.0,
                    None,
                    oxc_syntax::number::NumberBase::Decimal,
                    ctx,
                );
                let (start, scope, params, body, signature) =
                    match std::mem::replace(function, placeholder) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            let signature =
                                self.checked.invoked_functions[&span_of(arrow.span)].clone();
                            let arrow = arrow.unbox();
                            let body = match arrow.body {
                                ArrowFunctionBody::FunctionBody(body) => body,
                                expression => {
                                    let expression = expression.into_expression();
                                    let span = expression.span();
                                    let statement = if signature.return_kind
                                        == crate::check::ReturnKind::Void
                                    {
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
                            };
                            let scope = arrow
                                .scope_id
                                .get()
                                .expect("a checked function has a scope");
                            (arrow.span.start, scope, arrow.params, body, signature)
                        }
                        Expression::FunctionExpression(function) => {
                            let signature =
                                self.checked.invoked_functions[&span_of(function.span)].clone();
                            let function = function.unbox();
                            let scope = function
                                .scope_id
                                .get()
                                .expect("a checked function has a scope");
                            let body = function.body.expect("a function expression has a body");
                            (function.span.start, scope, function.params, body, signature)
                        }
                        _ => unreachable!(),
                    };
                let root = ctx.scoping().root_scope_id();
                ctx.scoping_mut().change_scope_parent_id(scope, Some(root));
                let name = ctx.generate_uid_in_root_scope("iife", SymbolFlags::Function);
                let adopted = synthesized_functions::adopt(
                    ctx,
                    self.bindings,
                    name,
                    start,
                    (params, body, scope),
                    signature,
                );
                let arguments = std::mem::replace(&mut call.arguments, Vec::new_in(ctx));
                let span = call.span;
                let mut replaced = adopted.call(ctx, self.bindings, arguments);
                if let Expression::CallExpression(replaced) = &mut replaced {
                    replaced.span = span;
                }
                declarator.init = Some(replaced);
                declared.push((index, adopted.statement));
            }
        }
        // Back to front, so an earlier index stays where it was counted.
        for (index, statement) in declared.into_iter().rev() {
            program.body.insert(index, statement);
        }
    }
}
