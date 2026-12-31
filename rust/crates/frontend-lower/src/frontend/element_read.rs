//! Indexed reads from a captured array. The capture always has a check, even when no
//! iteration runs or the only use of a retained iterator is a read of `done`. A read asks
//! again for a proof that a store since the capture can end.
use super::*;
use oxc_span::Span;

pub(super) use h::{ElementProof, IndexPresence as Presence};

pub(super) fn iterator_presence(fact: crate::check::ArrayIteratorCall) -> Presence {
    if fact.hands_on_elements() {
        Presence::NeedsProof(ElementProof::NeverLacking)
    } else {
        Presence::BoundaryChecked
    }
}

/// Only the binding whose requirement was placed can supply the indexed operand.
#[derive(Clone, Copy)]
pub(super) struct ElementSource(h::CapturedElements);

impl ElementSource {
    pub(super) fn capture(
        builder: &mut Builder<'_>,
        array: &h::Binding,
        presence: Presence,
        checks: &mut Vec<h::Stmt>,
        span: Span,
    ) -> Self {
        Self(h::CapturedElements::capture(
            array.id,
            presence,
            checks,
            Builder::origin(span),
            || {
                (
                    builder.next_expression_id(),
                    builder.next_expression_id(),
                    builder.next_statement_id(),
                )
            },
        ))
    }

    pub(super) fn boundary_checked(array: &h::Binding) -> Self {
        Self(h::CapturedElements::boundary_checked(array.id))
    }

    pub(super) fn at(self, builder: &mut Builder<'_>, index: h::Expr, span: Span) -> h::Expr {
        let kind = self
            .0
            .at(builder.next_expression_id(), Builder::origin(span), index);
        builder.synthetic(kind, span)
    }

    pub(super) fn at_position(
        self,
        builder: &mut Builder<'_>,
        position: &h::Binding,
        span: Span,
    ) -> h::Expr {
        let index = builder.read(position, span);
        self.at(builder, index, span)
    }
}
