//! Checked short-circuit comparisons: the absent path of a member chain is
//! undefined. The shared authored comparison proof establishes its actual result.
use super::*;
use crate::site::{Expr, Site};

#[derive(Clone, Copy, Debug)]
pub struct Comparison {
    pub chain: Site<Expr>,
    pub other: Site<Expr>,
    pub strict: bool,
    pub unequal: bool,
    pub absent: bool,
}

impl Comparison {
    /// Authenticate the original comparison operands, including the instance
    /// of a copied generic body. A transformed neighbour cannot claim this fact.
    pub fn chain_on_left(&self, binary: &oxc_ast::ast::BinaryExpression<'_>) -> Option<bool> {
        use oxc_span::GetSpan;
        use oxc_syntax::operator::BinaryOperator;
        if binary.operator
            != match (self.strict, self.unequal) {
                (true, true) => BinaryOperator::StrictInequality,
                (true, false) => BinaryOperator::StrictEquality,
                (false, true) => BinaryOperator::Inequality,
                (false, false) => BinaryOperator::Equality,
            }
        {
            return None;
        }
        let instance = Site::<Expr>::of_oxc_span(binary.span()).instance();
        let chain = self.chain.in_instance(instance);
        let other = self.other.in_instance(instance);
        let left = Site::of_oxc_expr(&binary.left);
        let right = Site::of_oxc_expr(&binary.right);
        if left == chain && right == other {
            Some(true)
        } else if right == chain && left == other {
            Some(false)
        } else {
            None
        }
    }
}

fn optional_operand(node: P<Node>) -> bool {
    wrappers::skip_outer_expressions(node, wrappers::PARENTHESES)
        .flags()
        .contains(tsrs_ast::NodeFlags::OptionalChain)
}

pub fn register(checker: &mut Checker, node: P<Node>, source: &str, checked: &mut CheckedSource) {
    if node.kind() != Kind::BinaryExpression {
        return;
    }
    let binary = node.as_binary_expression();
    let (chain, other) = if optional_operand(binary.left()) {
        (binary.left(), binary.right())
    } else if optional_operand(binary.right()) {
        (binary.right(), binary.left())
    } else {
        return;
    };
    let Some(result) =
        super::tested::absent_comparison(checker, binary.operator_token().kind(), other)
    else {
        return;
    };
    let (Some(site), Some(chain), Some(other)) = (
        Site::of_tsrs_expr(source, node),
        Site::of_tsrs_expr(source, chain),
        Site::of_tsrs_expr(source, other),
    ) else {
        return;
    };
    checked.erased.optional_guard_comparisons.insert(
        site,
        Comparison {
            chain,
            other,
            strict: result.strict,
            unequal: result.unequal,
            absent: result.absent,
        },
    );
}
