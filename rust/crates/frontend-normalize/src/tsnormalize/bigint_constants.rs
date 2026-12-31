//! A `let` that holds a bigint literal and is never written is a `const`.
//!
//! Why this is not left to the lowering: a bigint exponent, shift count or divisor has to be
//! proved in range, and the proof reads the literal of a `const`. A `let` that nothing writes holds
//! the same literal at every read, but the lowering has no write information, so the declaration
//! is spelled as the `const` it is. The program was type-checked as written, so the narrower
//! literal type of a `const` is not seen by the checker.
use oxc_ast::ast::*;
use oxc_syntax::operator::UnaryOperator;
use oxc_traverse::TraverseCtx;

/// Rewrites the declaration when every declarator is a name initialized by a bigint literal that
/// nothing writes. Returns whether it did.
pub(super) fn constant_lets<'a>(
    declaration: &mut VariableDeclaration<'a>,
    ctx: &TraverseCtx<'a, ()>,
) -> bool {
    if declaration.kind != VariableDeclarationKind::Let
        || declaration.declare
        || declaration.declarations.is_empty()
    {
        return false;
    }
    let all_constant = declaration.declarations.iter().all(|declarator| {
        let BindingPattern::BindingIdentifier(binding) = &declarator.id else {
            return false;
        };
        let Some(symbol) = binding.symbol_id.get() else {
            return false;
        };
        declarator.init.as_ref().is_some_and(is_bigint_literal)
            && ctx
                .scoping()
                .get_resolved_reference_ids(symbol)
                .iter()
                .all(|&reference| !ctx.scoping().get_reference(reference).is_write())
    });
    if all_constant {
        declaration.kind = VariableDeclarationKind::Const;
    }
    all_constant
}

fn is_bigint_literal(expression: &Expression<'_>) -> bool {
    match expression.get_inner_expression() {
        Expression::BigIntLiteral(_) => true,
        Expression::UnaryExpression(unary) => {
            unary.operator == UnaryOperator::UnaryNegation
                && matches!(
                    unary.argument.get_inner_expression(),
                    Expression::BigIntLiteral(_)
                )
        }
        _ => false,
    }
}
