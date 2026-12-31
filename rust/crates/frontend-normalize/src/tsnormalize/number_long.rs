//! `UdonTypeConverters.numberToUdonLong(3.7)` as the `toUdonLong(3n)` it stands for.
//!
//! Only a literal argument is rewritten here, to the exact integer the stub passes on, since the
//! converter clamps to the type's range. Any other argument stays a call that the backend lowers
//! with the stub's semantics (`number_predicates.rs`).
use super::*;
use oxc_span::GetSpan;
use oxc_syntax::number::BigintBase;
use oxc_syntax::operator::UnaryOperator;
use typeudon_semantics::constant::evaluate_source;

/// The Number a constant expression has.
pub(super) fn constant_number(expression: &Expression<'_>) -> Option<f64> {
    evaluate_source(expression, &mut |_| None)?.number()
}

impl<'a> ClassNormalization<'_, 'a> {
    pub(super) fn number_to_long(
        &mut self,
        expression: &mut Expression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Expression::CallExpression(call) = expression else {
            return;
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return;
        };
        let property_span = member.property.span;
        let property = SourceOffset(property_span.start);
        let Some(&unsigned) = self
            .checked
            .host_calls
            .number_long_calls
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        else {
            return;
        };
        let [argument] = call.arguments.as_mut_slice() else {
            return;
        };
        let Some(value) = argument.as_expression().and_then(constant_number) else {
            return;
        };
        if !value.is_finite() {
            return;
        }
        let truncated = value.trunc();
        let magnitude = if unsigned && truncated < 0.0 {
            0.0
        } else {
            truncated.abs()
        };
        let digits = ctx.allocator().alloc_str(&format!("{magnitude:.0}")) as &str;
        let span = argument.span();
        let mut literal =
            Expression::new_big_int_literal(span, digits, None, BigintBase::Decimal, ctx);
        if !unsigned && truncated < 0.0 {
            literal =
                Expression::new_unary_expression(span, UnaryOperator::UnaryNegation, literal, ctx);
        }
        *argument = Argument::from(literal);
        let name = if unsigned {
            "toUdonULong"
        } else {
            "toUdonLong"
        };
        if let Expression::StaticMemberExpression(member) = &mut call.callee {
            member.property = IdentifierName::new(property_span, name, ctx);
        }
        self.bindings.number_long_rewritten.insert(property);
    }
}
