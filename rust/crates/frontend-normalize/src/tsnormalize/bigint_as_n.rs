//! `BigInt.asUintN(64, x)` and `BigInt.asIntN(64, x)` with a literal width as the bigint
//! arithmetic they stand for: `x & (2n ** 64n - 1n)`, and for the signed form
//! `((x & mask) ^ 2n ** 63n) - 2n ** 63n`, which sign-extends the width bit without reading `x`
//! twice.
//!
//! Only an integer literal width in `0..=64` is rewritten: a computed width could have an effect
//! to keep in order, and a wider one is not a value the target's bigint carries, so both keep the
//! call and its diagnostic. The call is authenticated by the checker's declaration, so a
//! project's own `asUintN` is not touched.
use super::number_long::constant_number;
use super::*;
use oxc_syntax::operator::BinaryOperator;

const MAX_WIDTH: u32 = 64;

impl<'a> ClassNormalization<'_, 'a> {
    pub(super) fn bigint_as_n(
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
        if member.optional || call.optional || call.type_arguments.is_some() {
            return;
        }
        let Some(&signed) = self
            .checked
            .host_calls
            .bigint_as_n_calls
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        else {
            return;
        };
        let span = call.span;
        let [width, value] = call.arguments.as_mut_slice() else {
            return;
        };
        if width.is_spread() || value.is_spread() {
            return;
        }
        let Some(bits) = width.as_expression().and_then(constant_number) else {
            return;
        };
        if bits.fract() != 0.0 || !(0.0..=f64::from(MAX_WIDTH)).contains(&bits) {
            return;
        }
        let bits = bits as u32;
        let value = std::mem::replace(
            value,
            Argument::from(Expression::new_null_literal(span, ctx)),
        );
        let value = value.into_expression();
        let literal = |value: u128, ctx: &mut TraverseCtx<'a, ()>| {
            let digits = ctx.allocator().alloc_str(&value.to_string()) as &str;
            Expression::new_big_int_literal(span, digits, None, BigintBase::Decimal, ctx)
        };
        let mask = literal((1u128 << bits) - 1, ctx);
        let mut result =
            Expression::new_binary_expression(span, value, BinaryOperator::BitwiseAnd, mask, ctx);
        if signed && bits > 0 {
            let sign = 1u128 << (bits - 1);
            let flipped = Expression::new_binary_expression(
                span,
                result,
                BinaryOperator::BitwiseXOR,
                literal(sign, ctx),
                ctx,
            );
            result = Expression::new_binary_expression(
                span,
                flipped,
                BinaryOperator::Subtraction,
                literal(sign, ctx),
                ctx,
            );
        }
        *expression = result;
        self.bindings.rewritten_string_calls = true;
    }
}
