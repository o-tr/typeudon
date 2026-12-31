//! `(() => expression)()` as the expression, and `(() => { ... })();` as the block.
//!
//! The call target is no project function, so the lowering has nothing to call. A zero-parameter
//! arrow that is invoked where it is written runs its body once in the scope around it, which is
//! what the body written there does as well. Why a block body is taken only as a statement and
//! without `return`: a value-returning body needs a result slot the statement form does not have,
//! and a `var` or function declaration would leave the block's scope, which the arrow's own did not.
use super::*;

/// The arrow of a call that passes it nothing and whose parameters cannot bind anything.
pub(super) fn invoked_arrow_call<'b, 'a>(
    call: &'b CallExpression<'a>,
) -> Option<&'b ArrowFunctionExpression<'a>> {
    if call.optional || call.type_arguments.is_some() || !call.arguments.is_empty() {
        return None;
    }
    let Expression::ArrowFunctionExpression(arrow) = call.callee.without_parentheses() else {
        return None;
    };
    (!arrow.r#async
        && arrow.type_parameters.is_none()
        && arrow.params.items.is_empty()
        && arrow.params.rest.is_none())
    .then_some(&**arrow)
}

fn invoked_arrow<'b, 'a>(
    expression: &'b mut Expression<'a>,
) -> Option<&'b mut ArrowFunctionExpression<'a>> {
    let Expression::CallExpression(call) = expression else {
        return None;
    };
    invoked_arrow_call(call)?;
    let Expression::ArrowFunctionExpression(arrow) = call.callee.without_parentheses_mut() else {
        unreachable!("the authenticated call targets an arrow");
    };
    Some(&mut **arrow)
}

/// Whether the statements declare something that belongs to the function around a block or return.
struct Escapes(bool);

impl<'a> oxc_ast_visit::Visit<'a> for Escapes {
    fn visit_return_statement(&mut self, _: &ReturnStatement<'a>) {
        self.0 = true;
    }
    fn visit_variable_declaration(&mut self, it: &VariableDeclaration<'a>) {
        if it.kind == VariableDeclarationKind::Var {
            self.0 = true;
        }
        oxc_ast_visit::walk::walk_variable_declaration(self, it);
    }
    fn visit_function(&mut self, it: &Function<'a>, _: oxc_semantic::ScopeFlags) {
        // A nested function's own `return` and `var` stay inside it, but its declaration is a
        // binding of the arrow's scope.
        if it.is_declaration() {
            self.0 = true;
        }
    }
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    fn visit_class(&mut self, _: &Class<'a>) {}
}

impl<'a> ClassNormalization<'_, 'a> {
    pub(super) fn invoked_arrow_expression(
        &mut self,
        expression: &mut Expression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> bool {
        let Some(arrow) = invoked_arrow(expression) else {
            return false;
        };
        let Some(body) = arrow.body.as_expression_mut() else {
            return false;
        };
        let value = std::mem::replace(body, Expression::new_null_literal(SPAN, ctx));
        *expression = value;
        self.bindings.inlined_invoked_arrows = true;
        true
    }

    pub(super) fn invoked_arrow_statement(
        &mut self,
        statement: &mut Statement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Statement::ExpressionStatement(expression) = statement else {
            return;
        };
        let span = expression.span;
        let Some(arrow) = invoked_arrow(&mut expression.expression) else {
            return;
        };
        let scope = arrow.scope_id.get();
        let ArrowFunctionBody::FunctionBody(body) = &mut arrow.body else {
            return;
        };
        if !typeudon_frontend_registration::shared::directives_are_inert(&body.directives) {
            return;
        }
        let mut escapes = Escapes(false);
        for inner in &body.statements {
            oxc_ast_visit::Visit::visit_statement(&mut escapes, inner);
        }
        if escapes.0 {
            return;
        }
        let statements = std::mem::replace(&mut body.statements, Vec::new_in(ctx));
        *statement = match scope {
            Some(scope) => {
                Statement::new_block_statement_with_scope_id(span, statements, scope, ctx)
            }
            None => Statement::new_block_statement(span, statements, ctx),
        };
        self.bindings.inlined_invoked_arrows = true;
    }
}
