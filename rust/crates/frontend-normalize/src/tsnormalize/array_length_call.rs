//! `Array<T>(n)` as the `new Array<T>(n)` it stands for: ECMAScript's `Array` called as a function
//! constructs the same array, so the lowering of the construction covers both spellings.
//!
//! The checker records the call, by its start, with the construction's element kind only where the
//! callee is the library's `Array` and the resolved signature is its one-type-argument length
//! signature or its variadic signature invoked with no items, so a project function named `Array`
//! is not rewritten.
use super::*;

impl<'a> ClassNormalization<'_, 'a> {
    pub(super) fn array_length_call(
        &mut self,
        expression: &mut Expression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Expression::CallExpression(call) = expression else {
            return;
        };
        if call.optional
            || !matches!(call.callee, Expression::Identifier(_))
            || !self.checked.arrays.array_constructors.contains_key(
                &typeudon_frontend_registration::site::Site::of_oxc_span(call.span),
            )
        {
            return;
        }
        let span = call.span;
        let callee = std::mem::replace(&mut call.callee, Expression::new_null_literal(span, ctx));
        let type_arguments = call.type_arguments.take();
        let arguments = std::mem::replace(&mut call.arguments, Vec::new_in(ctx));
        *expression = Expression::new_new_expression(span, callee, type_arguments, arguments, ctx);
        self.bindings.rewritten_array_calls = true;
    }
}
