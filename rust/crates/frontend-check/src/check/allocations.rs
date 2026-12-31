//! A fresh allocation needs a checked contract which does not expose Any.
use super::*;

pub fn contains_any(checker: &mut Checker, ty: P<Type>, seen: &mut HashSet<P<Type>>) -> bool {
    if ty.flags().intersects(TypeFlags::Any) {
        return true;
    }
    if !seen.insert(ty) {
        return false;
    }
    if ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        return ty.types().iter().any(|ty| contains_any(checker, *ty, seen));
    }
    ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && crate::type_arguments(checker, ty)
            .iter()
            .any(|ty| contains_any(checker, *ty, seen))
}

/// The declared type of `const a: T[] = <allocation>.fill(v)` when `node` is that allocation.
/// Why the declaration and not the call's context: `fill` returns its receiver, so a `T[]` binding
/// of the result names the element type the allocation has no context for, and a context that
/// is not a declaration's annotation (an argument, a return) is not a type the author wrote
/// for this array. Why the resolved `fill` is compared: a project `fill` is not the library's.
pub fn filled_annotation(
    checker: &mut Checker,
    array_fill: Option<P<Node>>,
    node: P<Node>,
) -> Option<P<Type>> {
    let access = node.parent().filter(|access| {
        access.kind() == Kind::PropertyAccessExpression
            && access.expression() == Some(node)
            && access.question_dot_token().is_none()
    })?;
    let call = access
        .parent()
        .filter(|call| call.kind() == Kind::CallExpression && call.expression() == Some(access))?;
    if call.question_dot_token().is_some()
        || array_fill.is_none()
        || checker.get_resolved_signature_exported(call).declaration() != array_fill
    {
        return None;
    }
    let declaration = call.parent().filter(|declaration| {
        declaration.kind() == Kind::VariableDeclaration
            && declaration.initializer() == Some(call)
            && declaration.type_node().is_some()
    })?;
    let annotation = declaration.type_node()?;
    Some(checker.get_type_from_type_node_exported(annotation))
}

/// The type the annotation gives `node` when it is, or sits inside the literal structure of, the
/// value `fill` stores into an untyped allocation: the checker's own context there is `any`, as the
/// allocation is an `any[]` to it, and `new Array<T>(n).fill(..)` would have typed the value (and the
/// array elements and property values of a literal in it) from the element type `T`.
pub fn filled_value_context(
    checker: &mut Checker,
    array_fill: Option<P<Node>>,
    node: P<Node>,
) -> Option<P<Type>> {
    let parent = node.parent()?;
    match parent.kind() {
        Kind::CallExpression if parent.arguments().first() == Some(&node) => {
            let callee = parent
                .expression()
                .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
            let declared = filled_annotation(checker, array_fill, callee.expression()?)?;
            reference_target(declared)?;
            crate::type_arguments(checker, declared).first().copied()
        }
        Kind::ParenthesizedExpression => filled_value_context(checker, array_fill, parent),
        Kind::ArrayLiteralExpression => {
            let context = filled_value_context(checker, array_fill, parent)?;
            reference_target(context)?;
            let arguments = crate::type_arguments(checker, context);
            if super::arrays::is_fixed_tuple(context) {
                // A tuple types each position on its own; a spread before this one moves it.
                let elements = parent.as_array_literal_expression().elements().nodes();
                let position = elements.iter().position(|element| *element == node)?;
                if elements[..position]
                    .iter()
                    .any(|element| element.kind() == Kind::SpreadElement)
                {
                    return None;
                }
                return arguments.get(position).copied();
            }
            // Optional and rest positions of a tuple are not typed by one argument.
            if reference_target(context)?
                .object_flags()
                .intersects(ObjectFlags::Tuple)
            {
                return None;
            }
            arguments.first().copied()
        }
        Kind::PropertyAssignment if parent.initializer() == Some(node) => {
            let context = filled_value_context(checker, array_fill, parent.parent()?)?;
            let name = checker
                .get_symbol_at_location_exported(parent.name()?)?
                .name()
                .to_owned();
            let property = checker
                .get_properties_of_type_exported(context)
                .iter()
                .copied()
                .find(|property| property.name() == name)?;
            Some(crate::check::element_types::symbol_type(checker, property))
        }
        _ => None,
    }
}

/// The generic target of a type reference; any other type has none (`target()` panics on it).
fn reference_target(ty: P<Type>) -> Option<P<Type>> {
    (ty.flags() == TypeFlags::Object && ty.object_flags().intersects(ObjectFlags::Reference))
        .then(|| ty.target())
        .flatten()
}

/// The WeakMap form that the shared Map table cannot represent is refused with its own
/// diagnostic. An assertion of a WeakMap to a Map would expose `keys`/`forEach` that a real WeakMap throws on:
/// the emitted value is one undifferentiated table, so the exposure is rejected instead.
pub(super) fn validate_weak_maps(
    checker: &mut Checker,
    nodes: &[P<Node>],
    maps: &maps::Declarations,
    weak_maps: &maps::Declarations,
) -> Result<()> {
    let map_targets = maps.targets(checker);
    let weak_target = weak_maps.target(checker);
    for node in nodes.iter().copied() {
        match node.kind() {
            Kind::AsExpression | Kind::TypeAssertionExpression
                if let Some(inner) = node.expression()
                    && weak_target.is_some()
                    && map_targets.iter().any(Option::is_some) =>
            {
                let inner_target =
                    reference_target(crate::check::element_types::type_at(checker, inner));
                let asserted_target =
                    reference_target(crate::check::element_types::type_at(checker, node));
                if inner_target == weak_target
                    && asserted_target.is_some()
                    && map_targets.contains(&asserted_target)
                {
                    typeudon_hir::bail_unsupported!(
                        "asserting a WeakMap to a Map or ReadonlyMap is unsupported: a WeakMap cannot be enumerated"
                    );
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// The library declarations an `Array` allocation is matched against.
pub(super) struct ArrayLibrary<'a> {
    pub signatures: &'a [P<Node>],
    pub fill: Option<P<Node>>,
}

/// The checker resolved this invocation to the canonical library Array constructor
/// and one of the signatures the consumer accepts. Consumers still decide the
/// element representation and arguments; this is only the constructor identity.
pub fn resolves_array_constructor(
    checker: &mut Checker,
    node: P<Node>,
    array_symbol: Option<P<tsrs_ast::Symbol>>,
    signatures: &[P<Node>],
) -> bool {
    array_symbol.is_some()
        && node.expression().is_some_and(|callee| {
            callee.kind() == Kind::Identifier
                && super::registration::SymbolAt::symbol_at(checker, callee) == array_symbol
        })
        && checker
            .get_resolved_signature_exported(node)
            .declaration()
            .is_some_and(|signature| signatures.contains(&signature))
}

/// The checked generic Array invocation describes the existing length construction,
/// or the zero-item instance of the authenticated variadic overload. Nonempty
/// variadic calls are not length constructions.
pub fn resolves_array_length_or_empty(
    checker: &mut Checker,
    node: P<Node>,
    host: &super::host_registry::HostRegistry,
) -> bool {
    resolves_array_constructor(
        checker,
        node,
        host.core.array_constructor_symbol,
        &host.library.array_length_signatures,
    ) || (node.arguments().is_empty()
        && !(node.kind() == Kind::CallExpression && node.question_dot_token().is_some())
        && resolves_array_constructor(
            checker,
            node,
            host.core.array_constructor_symbol,
            &host.library.array_empty_item_signatures,
        ))
}

/// The concrete carrier supplied by a fresh zero-element allocation. An empty
/// literal gets its element contract from context, not its inferred never[].
fn empty_carrier(
    checker: &mut Checker,
    allocation: P<Node>,
    host: &super::host_registry::HostRegistry,
) -> Option<P<Type>> {
    if element_types::declares_empty_array(allocation) {
        let context =
            checker.get_contextual_type_exported(allocation, tsrs_checker::ContextFlags::None)?;
        return (host.core.array_targets.reference_readonly(context) == Some(false))
            .then_some(context);
    }
    if !tsrs_ast::is_call_or_new_expression(allocation)
        || !allocation.arguments().is_empty()
        || (allocation.kind() == Kind::CallExpression && allocation.question_dot_token().is_some())
    {
        return None;
    }
    if resolves_array_length_or_empty(checker, allocation, host) {
        let ty = element_types::type_at(checker, allocation);
        return arrays::is_canonical(ty, host.core.array_targets).then_some(ty);
    }
    host.library.sets.declared_constructor(checker, allocation)
}

/// Only publish the allocation and its reads together. A single write, capture
/// or other escape from any holder defeats the proof for the whole allocation.
fn opaque_uses(
    checker: &mut Checker,
    nodes: &[P<Node>],
    allocation: P<Node>,
    carrier: P<Type>,
) -> Option<Vec<P<Node>>> {
    use super::value_flow::{self, Sink};
    use crate::wrappers::{TYPED, outer};
    let owner = tsrs_ast::get_containing_function(allocation)?;
    let mut pending = vec![allocation];
    let mut uses = Vec::new();
    while let Some(value) = pending.pop() {
        let Sink::Initializes(binding) = value_flow::sink(outer(value, TYPED)) else {
            return None;
        };
        uses.push(value);
        if value_flow::opaque_const(checker, binding) {
            let reads = value_flow::constant_reads(checker, nodes, binding)?;
            if !reads.into_iter().all(|read| {
                let read = outer(read, TYPED);
                tsrs_ast::get_containing_function(read) == Some(owner)
                    && (matches!(value_flow::sink(read), Sink::Compared)
                        || value_flow::unused_preserves_opaque_reference(read))
            }) {
                return None;
            }
        } else {
            held_literal::constant_initializer(binding)?;
            let name = binding
                .name()
                .filter(|name| tsrs_ast::is_identifier(*name))?;
            let reads = value_flow::constant_reads(checker, nodes, binding)?;
            if element_types::type_at(checker, name) != carrier
                || reads.is_empty()
                || reads.iter().any(|&read| {
                    tsrs_ast::get_containing_function(read) != Some(owner)
                        || element_types::type_at(checker, read) != carrier
                })
            {
                return None;
            }
            pending.extend(reads);
        }
    }
    Some(uses)
}

pub(super) fn opaque_empty_collections(
    checker: &mut Checker,
    nodes: &[P<Node>],
    body: &[P<Node>],
    host: &super::host_registry::HostRegistry,
) -> HashSet<P<Node>> {
    let mut certified = HashSet::default();
    for &allocation in body {
        if let Some(carrier) = empty_carrier(checker, allocation, host)
            && let Some(uses) = opaque_uses(checker, nodes, allocation, carrier)
        {
            certified.extend(uses);
        }
    }
    certified
}

pub(super) fn validate(
    checker: &mut Checker,
    nodes: &[P<Node>],
    array_symbol: Option<P<tsrs_ast::Symbol>>,
    array_library: ArrayLibrary<'_>,
    arrays: arrays::Targets,
    maps: &maps::Declarations,
    map_target: Option<P<Type>>,
) -> Result<()> {
    for node in nodes
        .iter()
        .copied()
        .filter(|node| node.kind() == Kind::NewExpression)
    {
        let (kind, ty) =
            if resolves_array_constructor(checker, node, array_symbol, array_library.signatures) {
                let ty = crate::check::element_types::type_at(checker, node);
                if !arrays::is_canonical(ty, arrays) {
                    continue;
                }
                ("Array", ty)
            } else if let Some(ty) = maps.declared_constructor(checker, node) {
                if map_target.is_none() || ty.target() != map_target {
                    continue;
                }
                ("Map", ty)
            } else {
                continue;
            };
        if !contains_any(checker, ty, &mut HashSet::default()) {
            continue;
        }
        if kind == "Array"
            && filled_annotation(checker, array_library.fill, node)
                .is_some_and(|ty| !contains_any(checker, ty, &mut HashSet::default()))
        {
            continue;
        }
        // This is independent of the supported runtime representation. A real
        // non-Any context may still be an unsupported union, return or field.
        if checker
            .get_contextual_type_exported(node, ContextFlags::None)
            .is_some_and(|context| !contains_any(checker, context, &mut HashSet::default()))
        {
            continue;
        }
        typeudon_hir::bail_unsupported!(
            "uncontextualized {kind} allocation exposes any; use explicit type arguments or a non-any contextual type"
        );
    }
    Ok(())
}
