//! A rest parameter that is an array pattern over a tuple, `...[a, b = 1, [c]]: [A, B?, [C]]`,
//! written as the parameters its positions are: a call passes a tuple's positions as arguments, so
//! both take them the same way.
//!
//! The checker lists the positions as the parameters of the function's signature
//! (`CheckedSource::rest_tuples` names the parameters that it did so for), and the arguments of
//! every call were mapped by TypeScript onto the rest parameter as written, so this pass runs
//! after the check and only changes where the names are declared. A position the pattern leaves
//! out, or holds as a hole, stays a parameter that the body does not read.
use super::*;
use oxc_span::GetSpan;

impl ClassNormalization<'_, '_> {
    pub(super) fn expand_rest_tuple<'a>(
        &mut self,
        params: &mut FormalParameters<'a>,
        scope: Option<ScopeId>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Some(rest) = &params.rest else {
            return;
        };
        let Some(scope) = scope else {
            return;
        };
        let Some(expansion) = self
            .checked
            .rest_tuples
            .get(&SourceOffset(rest.span.start))
            .cloned()
        else {
            return;
        };
        let span = rest.span;
        let Some(rest) = params.rest.take() else {
            return;
        };
        let FormalParameterRest {
            rest,
            type_annotation,
            ..
        } = rest.unbox();
        let BindingPattern::ArrayPattern(pattern) = rest.argument else {
            unreachable!("the checker lists only array patterns")
        };
        // Why the source span, not a printed name: earlier lexical-home normalization
        // may have renamed this actual retained type declaration and its references.
        let annotations = type_annotation
            .as_ref()
            .filter(|annotation| {
                let span = annotation.type_annotation.span();
                expansion.written_type
                    == Some(crate::check::SourceSpan {
                        start: span.start,
                        end: span.end,
                    })
            })
            .map(|annotation| {
                synthesized_functions::TuplePositionAnnotations::new(
                    annotation,
                    &expansion.optional,
                )
            });
        let mut elements = pattern.unbox().elements.into_iter();
        for (position, optional) in expansion.optional.into_iter().enumerate() {
            let element = elements.next().flatten();
            let (pattern, initializer, element_span) = match element {
                Some(BindingPattern::AssignmentPattern(default)) => {
                    let default = default.unbox();
                    (default.left, Some(default.right), default.span)
                }
                Some(other) => {
                    let element_span = other.span();
                    (other, None, element_span)
                }
                None => (
                    ctx.generate_uid("rest", scope, SymbolFlags::FunctionScopedVariable)
                        .create_binding_pattern(ctx),
                    None,
                    span,
                ),
            };
            let type_annotation = annotations
                .as_ref()
                .map(|annotation| annotation.at(position, ctx));
            let optional = optional && initializer.is_none();
            params.items.push(FormalParameter::new(
                element_span,
                Vec::new_in(ctx),
                pattern,
                type_annotation,
                initializer.map(|initializer| oxc_allocator::Box::new_in(initializer, ctx)),
                optional,
                None,
                false,
                false,
                ctx,
            ));
        }
    }
}
