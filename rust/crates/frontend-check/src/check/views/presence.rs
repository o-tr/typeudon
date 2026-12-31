use super::*;

/// Whether `node` is the operand of a `typeof`, which asks what is there and takes no value of it.
/// Why not in an optional chain: the chain is rewritten to a conditional, so the lowering of
/// `typeof` would no longer see the member and would answer with the type of the presence value.
pub(super) fn is_typeof_operand(node: P<Node>) -> bool {
    if node.flags().contains(tsrs_ast::NodeFlags::OptionalChain) {
        return false;
    }
    let mut below = node;
    while let Some(above) = below.parent() {
        match above.kind() {
            Kind::ParenthesizedExpression => below = above,
            kind => return kind == Kind::TypeOfExpression,
        }
    }
    false
}
