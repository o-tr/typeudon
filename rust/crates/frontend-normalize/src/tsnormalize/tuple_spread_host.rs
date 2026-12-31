//! A tuple of checked width held in a variable, spread into the arguments of a call to a member, written
//! as its positions: `a.includes(...t)` is `a.includes(t[0])`.
//!
//! Why here and not where the lowering expands the positions of a project call: a host call
//! checks the number of its arguments on the written list in many places, and a spread would
//! count as one.
use super::*;

impl<'a> ClassNormalization<'_, 'a> {
    pub(super) fn tuple_spread_host(
        &mut self,
        expression: &mut Expression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Expression::CallExpression(call) = expression else {
            return;
        };
        // The ordered path already records its generated bindings. A direct
        // expansion can be the only edit that needs printing.
        if self.expand_host_spreads(call, ctx) {
            self.bindings.rewritten_array_calls = true;
        }
    }

    pub(super) fn expand_host_spreads(
        &mut self,
        call: &mut CallExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> bool {
        if !matches!(call.callee, Expression::StaticMemberExpression(_)) {
            return false;
        }
        let spreads = |argument: &Argument<'a>, this: &Self| -> Option<usize> {
            let Argument::SpreadElement(spread) = argument else {
                return None;
            };
            if !matches!(&spread.argument, Expression::Identifier(_)) {
                return None;
            }
            let at = this.bindings.tuple_spread_site(&spread.argument);
            this.checked.host_calls.call_tuple_spreads.get(&at).copied()
        };
        if !call
            .arguments
            .iter()
            .any(|argument| spreads(argument, self).is_some())
        {
            return false;
        }
        let arguments = std::mem::replace(&mut call.arguments, Vec::new_in(ctx));
        for argument in arguments {
            match spreads(&argument, self) {
                Some(length) => {
                    let Argument::SpreadElement(spread) = argument else {
                        continue;
                    };
                    let spread = spread.unbox();
                    for position in 0..length {
                        let read = tuple_position(
                            spread.span,
                            spread.argument.clone_in_with_semantic_ids(ctx.allocator()),
                            position,
                            ctx,
                        );
                        call.arguments.push(Argument::from(read));
                    }
                }
                None => call.arguments.push(argument),
            }
        }
        true
    }
}

pub(super) fn tuple_position<'a>(
    span: oxc_span::Span,
    object: Expression<'a>,
    position: usize,
    ctx: &TraverseCtx<'a, ()>,
) -> Expression<'a> {
    Expression::new_computed_member_expression(
        span,
        object,
        Expression::new_numeric_literal(
            span,
            position as f64,
            None,
            oxc_syntax::number::NumberBase::Decimal,
            ctx,
        ),
        false,
        ctx,
    )
}
