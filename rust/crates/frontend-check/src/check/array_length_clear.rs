use super::*;

// `xs.length = 0` on an array: the assignment that empties it. Why only a proven zero: any other
// length shorter than the array removes the tail, but one longer extends it with holes, which an
// array here cannot hold next to present elements, and no length is known for the array to tell
// the two apart. The emptied array is what `xs.splice(0)` leaves, so it lowers to that.
pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    array_targets: arrays::Targets,
    library: &host_registry::LibraryDeclarations,
    source: &str,
    checked: &mut CheckedSource,
) {
    // The assignment is a statement: used as a value it is the number 0 in Node, where the splice
    // it lowers to gives the removed elements.
    if node.kind() != Kind::BinaryExpression
        || node
            .parent()
            .is_none_or(|parent| parent.kind() != Kind::ExpressionStatement)
    {
        return;
    }
    let binary = node.as_binary_expression();
    if binary.operator_token().kind() != Kind::EqualsToken
        || binary.left().kind() != Kind::PropertyAccessExpression
    {
        return;
    }
    let member = binary.left().as_property_access_expression();
    if !arrays::is_array_length(checker, library, member.name(), member.expression())
        || integer_literals::positive_zero(checker, binary.right())
            != Some(integer_literals::ZeroKind::Number)
    {
        return;
    }
    let receiver = crate::check::element_types::type_at(checker, member.expression());
    if arrays::element_leaf(checker, receiver, array_targets).is_err() {
        return;
    }
    if let Some(site) = crate::site::Site::of_tsrs(source, member.name()) {
        checked.host_calls.array_length_clears.insert(site);
    }
}
