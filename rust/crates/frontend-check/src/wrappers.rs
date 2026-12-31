//! The wrappers around an expression that leave its run-time value: what an expression is
//! without them, and where it stands with them. A caller that must not look through some of
//! them names the set; no caller lists kinds.

use crate::{
    check::SourceSpan,
    site::{Expr, Site},
};
use oxc_ast::ast::{Expression, TSType, TSTypeParameterInstantiation};
use oxc_ast_visit::{Visit, walk};
use tsrs_ast::{Node, OuterExpressionKinds};
pub use tsrs_ast::{is_outer_expression, skip_outer_expressions};
use tsrs_core::P;

pub const PARENTHESES: OuterExpressionKinds = OuterExpressionKinds::Parentheses;

/// Without `as` and `<T>`, which can give the operand another type.
pub const TYPED: OuterExpressionKinds = PARENTHESES
    .union(OuterExpressionKinds::Satisfies)
    .union(OuterExpressionKinds::NonNullAssertions);

pub const ANY: OuterExpressionKinds = PARENTHESES.union(OuterExpressionKinds::Assertions);

/// The outermost of `node` and the wrappers of `kinds` around it.
pub fn outer(mut node: P<Node>, kinds: OuterExpressionKinds) -> P<Node> {
    while let Some(parent) = node.parent()
        && is_outer_expression(parent, kinds)
    {
        node = parent;
    }
    node
}

/// [`TYPED`] for the tree of the lowering, whose own `without_parentheses` and
/// `get_inner_expression` answer [`PARENTHESES`] and [`ANY`].
pub fn typed<'e, 'a>(mut expression: &'e Expression<'a>) -> &'e Expression<'a> {
    loop {
        expression = match expression {
            Expression::ParenthesizedExpression(inner) => &inner.expression,
            Expression::TSSatisfiesExpression(inner) => &inner.expression,
            Expression::TSNonNullExpression(inner) => &inner.expression,
            _ => return expression,
        };
    }
}

/// Source-owned edges of a sequence's extra assertion/satisfies wrapper path.
/// Pure parentheses need no new receipt. The existing ANY traversal excludes
/// instantiation and preserves each wrapper as a distinct authored expression.
pub(crate) fn sequence_edges(source: &str, inner: P<Node>) -> Vec<(Site<Expr>, SourceSpan)> {
    let end = outer(inner, ANY);
    if end == outer(inner, PARENTHESES) {
        return Vec::new();
    }
    let mut edges = Vec::new();
    let mut child = inner;
    while child != end {
        let Some(parent) = child
            .parent()
            .filter(|parent| parent.expression() == Some(child))
        else {
            return Vec::new();
        };
        let (Some(parent_site), Some(child_site)) = (
            Site::of_tsrs_expr(source, parent),
            Site::of_tsrs_expr(source, child),
        ) else {
            return Vec::new();
        };
        edges.push((
            parent_site,
            SourceSpan {
                start: child_site.start(),
                end: child_site.end(),
            },
        ));
        child = parent;
    }
    edges
}

/// Commit the authored sequence site and its complete extra wrapper edges.
/// A disputed parent edge is permanently unproved.
pub fn record_ordered_sequence(
    facts: &mut crate::check::ErasedFacts,
    source: &str,
    inner: P<Node>,
    site: Site<Expr>,
    value: Option<P<Node>>,
) {
    let value = value
        .and_then(|value| Site::of_tsrs_expr(source, value))
        .map(|value| SourceSpan {
            start: value.start(),
            end: value.end(),
        });
    facts
        .ordered_sequences
        .entry(site)
        .and_modify(|known| {
            if *known != value {
                *known = None;
            }
        })
        .or_insert(value);
    for (outer, child) in sequence_edges(source, inner) {
        facts
            .ordered_sequence_wrappers
            .entry(outer)
            .and_modify(|known| {
                if *known != Some(child) {
                    *known = None;
                }
            })
            .or_insert(Some(child));
    }
}

/// Check the corresponding Oxc wrapper-owned path without enumerating wrapper
/// kinds again. The caller names the exact existing inner expression and must
/// authenticate each authored edge. Types and type arguments are not values.
/// The visitor stops at that inner node rather than walking its operands.
pub fn matches_authored_path<'a>(
    expression: &Expression<'a>,
    inner: &Expression<'a>,
    edge: impl FnMut(&Expression<'a>) -> Option<SourceSpan>,
) -> bool {
    struct Path<'e, 'a, F> {
        inner: &'e Expression<'a>,
        edge: F,
        next: Option<SourceSpan>,
        valid: bool,
        reached: bool,
    }
    impl<'a, F: FnMut(&Expression<'a>) -> Option<SourceSpan>> Visit<'a> for Path<'_, 'a, F> {
        fn visit_expression(&mut self, expression: &Expression<'a>) {
            if !self.valid {
                return;
            }
            let site = Site::of_oxc_expr(expression);
            if self.reached
                || self.next.take().is_some_and(|expected| {
                    expected
                        != SourceSpan {
                            start: site.start(),
                            end: site.end(),
                        }
                })
            {
                self.valid = false;
                return;
            }
            if std::ptr::eq(expression, self.inner) {
                self.reached = true;
                return;
            }
            self.next = (self.edge)(expression);
            if self.next.is_none() {
                self.valid = false;
                return;
            }
            walk::walk_expression(self, expression);
        }
        fn visit_ts_type(&mut self, _: &TSType<'a>) {}
        fn visit_ts_type_parameter_instantiation(&mut self, _: &TSTypeParameterInstantiation<'a>) {}
    }
    let mut path = Path {
        inner,
        edge,
        next: None,
        valid: true,
        reached: false,
    };
    path.visit_expression(expression);
    path.valid && path.reached && path.next.is_none()
}
