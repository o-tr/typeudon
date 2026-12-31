//! The binding a checked name occurrence uses, rather than the property shorthand creates.

use tsrs_ast::{Kind, Node, Symbol};
use tsrs_checker::Checker;
use tsrs_core::P;

/// A shorthand's name uses its value symbol; its default and other children use their own
/// ordinary lookup. Keep that lookup with the caller, including its existing memoization.
pub fn use_symbol(
    checker: &mut Checker,
    node: P<Node>,
    ordinary: impl FnOnce(&mut Checker, P<Node>) -> Option<P<Symbol>>,
) -> Option<P<Symbol>> {
    if let Some(parent) = shorthand_name(node) {
        checker.get_shorthand_assignment_value_symbol(Some(parent))
    } else {
        ordinary(checker, node)
    }
}

/// A shorthand name is an actual value occurrence, not the property name or
/// a type-only reference. The checker can follow the associated value symbol.
pub fn shorthand_name(node: P<Node>) -> Option<P<Node>> {
    node.parent().filter(|parent| {
        parent.kind() == Kind::ShorthandPropertyAssignment && parent.name() == Some(node)
    })
}
