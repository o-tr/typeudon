use super::*;
use crate::files::GlobalPosition as _;

// `xs[xs.length] = v;` as a statement on an array: the store one past the last element, which is
// `xs.push(v)`. Why only the index written as the receiver's own `length`: any other index past
// the end leaves holes between the elements, which an array here cannot hold next to present
// elements (a store past the end stays refused). Why the value must run no project code: `v` is
// evaluated after the index, so a call in it that changes the array would move the position the
// store lands on, which `push` takes after `v`. Used as a value the store is `v` and `push` is the
// new length, so only the statement is rewritten.
pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    array_targets: arrays::Targets,
    library: &host_registry::LibraryDeclarations,
    code: &code_free::ProjectCode,
    source: &str,
    checked: &mut CheckedSource,
) {
    if node.kind() != Kind::BinaryExpression
        || node
            .parent()
            .is_none_or(|parent| parent.kind() != Kind::ExpressionStatement)
    {
        return;
    }
    let binary = node.as_binary_expression();
    if binary.operator_token().kind() != Kind::EqualsToken
        || binary.left().kind() != Kind::ElementAccessExpression
        || binary.left().question_dot_token().is_some()
    {
        return;
    }
    let target = binary.left().as_element_access_expression();
    let index = target.argument_expression();
    if index.kind() != Kind::PropertyAccessExpression
        || index.question_dot_token().is_some()
        || !arrays::is_array_length(
            checker,
            library,
            index.as_property_access_expression().name(),
            index.as_property_access_expression().expression(),
        )
    {
        return;
    }
    let receiver = target.expression();
    let length_of = index.as_property_access_expression().expression();
    let text = |node: P<Node>| -> Option<&str> {
        let (start, end) = (node.global_pos()?, node.global_end()?);
        source.get(tsrs_scanner::skip_trivia(source, start) as usize..end as usize)
    };
    if !code.runs_none(checker, receiver, array_targets, library)
        || !code.runs_none(checker, binary.right(), array_targets, library)
        || text(receiver).is_none_or(|receiver| text(length_of) != Some(receiver))
    {
        return;
    }
    let ty = crate::check::element_types::type_at(checker, receiver);
    if arrays::element_leaf(checker, ty, array_targets).is_err() {
        return;
    }
    // The `push` the statement becomes has no name in the source, so it takes the place of the
    // `length` it replaces, whose offset no other fact of the call uses.
    if let Some(assignment) = crate::site::Site::of_tsrs_expr(source, node)
        && let Some(site) =
            crate::site::Site::of_tsrs(source, index.as_property_access_expression().name())
    {
        checked.references.array_appends.insert(assignment, site);
        checked.host_calls.array_push_calls.insert(site);
    }
}
