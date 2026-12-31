//! A rest parameter that is an array pattern over a tuple without a rest element,
//! `...[a, b]: [A, B?]`, takes the positions of the tuple as its arguments, so its signature is
//! the one of `a: A, b?: B`. Why the signature is stated here and not by the rewrite of the text:
//! TypeScript maps every call, a spread of a tuple included, onto the rest parameter as written, and
//! the normalization turns the parameter into positional ones after the check.
use super::*;
use crate::files::GlobalPosition as _;

/// The types of the positions a rest parameter declares and whether each is optional, when its
/// pattern names no more positions than the tuple has and none is a rest element.
pub(super) fn positions(
    checker: &mut Checker,
    parameter: P<Node>,
    ty: P<Type>,
) -> Option<Vec<(P<Type>, bool)>> {
    if parameter.kind() != Kind::Parameter
        || parameter
            .as_parameter_declaration()
            .dot_dot_dot_token()
            .is_none()
    {
        return None;
    }
    let pattern = parameter
        .name()
        .filter(|name| name.kind() == Kind::ArrayBindingPattern)?;
    let flags = fixed_flags(ty)?;
    let elements = pattern.as_binding_pattern().elements().nodes();
    if elements.len() > flags.len() {
        return None;
    }
    for (index, element) in elements.iter().enumerate() {
        if element.kind() != Kind::BindingElement {
            continue;
        }
        let element = element.as_binding_element();
        // A nested pattern at an optional position has no value to read when it is left out, and one
        // with a default would be a parameter with a pattern for its name.
        let named = element
            .name()
            .is_some_and(|name| name.kind() == Kind::Identifier);
        if element.dot_dot_dot_token().is_some()
            || (!named
                && (flags[index] == ElementFlags::Optional || element.initializer().is_some()))
        {
            return None;
        }
    }
    tuple_parameters(checker, ty, &flags)
}

fn fixed_flags(ty: P<Type>) -> Option<Vec<ElementFlags>> {
    if ty.flags() != TypeFlags::Object
        || !ty.object_flags().intersects(ObjectFlags::Reference)
        || !ty
            .target()
            .is_some_and(|target| target.object_flags().intersects(ObjectFlags::Tuple))
    {
        return None;
    }
    let flags = ty.target()?.as_tuple_type().element_flags();
    if flags.is_empty()
        || flags
            .iter()
            .any(|flag| !(*flag == ElementFlags::Required || *flag == ElementFlags::Optional))
    {
        return None;
    }
    Some(flags)
}

fn tuple_parameters(
    checker: &mut Checker,
    ty: P<Type>,
    flags: &[ElementFlags],
) -> Option<Vec<(P<Type>, bool)>> {
    let arguments = crate::type_arguments(checker, ty);
    if arguments.len() != flags.len() {
        return None;
    }
    Some(
        arguments
            .iter()
            .zip(flags)
            .map(|(argument, flag)| (*argument, *flag == ElementFlags::Optional))
            .collect(),
    )
}

/// The source rest tuple's *type-level* positional signature. The binding
/// rewrite keeps its stricter pattern proof above. A fixed identifier tuple
/// has the same checked call domain, with no optional/rest/variadic tail.
pub(super) fn printable_positions(
    checker: &mut Checker,
    parameter: P<Node>,
    ty: P<Type>,
) -> Option<Vec<(P<Type>, bool)>> {
    if let Some(positions) = positions(checker, parameter, ty) {
        return Some(positions);
    }
    if parameter.kind() != Kind::Parameter
        || parameter
            .as_parameter_declaration()
            .dot_dot_dot_token()
            .is_none()
        || parameter.name()?.kind() != Kind::Identifier
    {
        return None;
    }
    let flags = fixed_flags(ty)?;
    if flags.iter().any(|flag| *flag != ElementFlags::Required) {
        return None;
    }
    tuple_parameters(checker, ty, &flags)
}

/// The rest parameters of the program that `positions` expands, by where each starts, with whether
/// each position is optional.
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) {
    for &node in nodes {
        if node.kind() != Kind::Parameter
            || node
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_none()
        {
            continue;
        }
        let ty = crate::check::element_types::type_at(checker, node);
        let (Some(positions), Some(start)) = (positions(checker, node, ty), node.global_pos())
        else {
            continue;
        };
        let written_type = node
            .type_node()
            .filter(|annotation| checker.get_type_from_type_node_exported(*annotation) == ty)
            .and_then(|annotation| mixed_reads::span(annotation, source));
        checked.rest_tuples.insert(
            SourceOffset(tsrs_scanner::skip_trivia(source, start)),
            RestTupleExpansion {
                optional: positions.iter().map(|(_, optional)| *optional).collect(),
                written_type,
            },
        );
    }
}
