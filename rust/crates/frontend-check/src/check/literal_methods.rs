use super::*;
use crate::files::GlobalPosition as _;

#[allow(clippy::too_many_arguments)]
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    read: &[P<Node>],
    decisions: &mut layout_decisions::LayoutDecisions,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    source: &str,
    checked: &mut CheckedSource,
) -> Result<()> {
    let source_nodes: std::cell::LazyCell<HashSet<_>, _> =
        std::cell::LazyCell::new(|| nodes.iter().copied().collect());
    for method in read.iter().copied().filter(|node| {
        matches!(
            node.kind(),
            Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor
        ) && node
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::ObjectLiteralExpression)
    }) {
        if records::retained_callable_kind(checker, method).is_none() {
            continue;
        }
        let owner = method.parent().unwrap();
        let owner_ty = crate::check::element_types::type_at(checker, owner);
        let binding_shape = owner
            .parent()
            .filter(|parent| parent.kind() == Kind::VariableDeclaration)
            .and_then(|declaration| declaration.name())
            .and_then(|name| crate::site::Site::of_tsrs_ident(source, name))
            .and_then(|site| checked.locals.local_types.get(&site))
            .and_then(|carrier| match carrier.payload {
                Some(crate::hir::PayloadKind::Object(shape)) => Some(shape),
                _ => None,
            });
        let literal_shape = owner
            .global_pos()
            .and_then(|offset| records.shape_of_literal_owner_offset(offset));
        let Some(shape) = binding_shape
            .or(literal_shape)
            .or_else(|| records.shape_at_object_literal(checker, owner, udon_int))
            .or_else(|| records.shape(checker, owner_ty, udon_int))
        else {
            continue;
        };
        let Some(start) = method.name().and_then(|name| name.global_pos()) else {
            continue;
        };
        let authored = SourceOffset(tsrs_scanner::skip_trivia(source, start));
        if checked.accessors.literal_methods.contains_key(&authored) {
            continue;
        }
        if captures_outer_binding(checker, method, |declaration| {
            source_nodes.contains(declaration)
        }) {
            typeudon_hir::bail_unsupported!(
                "object literal methods cannot capture outer variable bindings"
            );
        }
        if method.kind() != Kind::MethodDeclaration {
            checked
                .accessors
                .literal_accessors
                .insert(SourceOffset(tsrs_scanner::skip_trivia(source, start)));
        }
        let authored = SourceOffset(tsrs_scanner::skip_trivia(source, start));
        checked.accessors.literal_methods.insert(authored, shape);
        decisions.keep(method);
    }
    let dead_nodes = super::dead_accessor_delete::collect(checker, nodes, source, checked);
    references(
        checker,
        read,
        records,
        udon_int,
        source,
        checked,
        &dead_nodes,
    )?;
    Ok(())
}

/// Publish the method layout from a complete checked ordinary storage
/// receipt. A bare literal allocation is not a printable transport carrier.
pub fn project_registered_storage(
    checked: &mut CheckedSource,
    literal: crate::site::Site<crate::site::Expr>,
    shape: ShapeId,
    projection: &super::type_projection::PrintableType,
) {
    use super::type_projection::PrintableMethodKind;
    if checked.object_facts.record_literals.get(&literal) != Some(&shape) {
        return;
    }
    let Some((_, methods)) = projection.registered_record_members() else {
        return;
    };
    for method in methods {
        if method.kind == PrintableMethodKind::Method
            && let Some(owner) = checked.accessors.literal_methods.get_mut(&method.authored)
        {
            *owner = shape;
        }
    }
}

#[derive(Clone, Copy)]
pub struct Accessor {
    pub shape: ShapeId,
    pub get: u32,
    pub set: u32,
}

fn references(
    checker: &mut Checker,
    nodes: &[P<Node>],
    records: &records::Records,
    udon_int: Option<P<Type>>,
    source: &str,
    checked: &mut CheckedSource,
    dead_nodes: &HashSet<P<Node>>,
) -> Result<()> {
    let accessor_shapes: HashSet<_> = checked
        .accessors
        .literal_accessors
        .iter()
        .map(|id| checked.accessors.literal_methods[id])
        .collect();
    // Every check and fact below is about a literal that has an accessor.
    if accessor_shapes.is_empty() {
        return Ok(());
    }
    for &node in nodes {
        if dead_nodes.contains(&node) {
            continue;
        }
        let computed_member = node.kind() == Kind::ElementAccessExpression
            && super::literal_keys::computed_member_name(
                source,
                node.as_element_access_expression().argument_expression,
                checked,
            )
            .is_some();
        if (matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression | Kind::SpreadAssignment
        ) || node.kind() == Kind::ElementAccessExpression && !computed_member)
            && let Some(expression) = node.expression()
        {
            let ty = crate::check::element_types::type_at(checker, expression);
            if records
                .shape(checker, ty, udon_int)
                .is_some_and(|shape| accessor_shapes.contains(&shape))
            {
                typeudon_hir::bail_unsupported!(
                    "accessor objects do not support descriptor-erasing assertions, spreads or computed access"
                );
            }
        }
        if node.kind() == Kind::VariableDeclaration
            && node
                .name()
                .is_some_and(|name| name.kind() == Kind::ObjectBindingPattern)
            && let Some(initializer) = node.initializer()
        {
            let ty = crate::check::element_types::type_at(checker, initializer);
            if records
                .shape(checker, ty, udon_int)
                .is_some_and(|shape| accessor_shapes.contains(&shape))
            {
                typeudon_hir::bail_unsupported!("accessor object destructuring is unsupported");
            }
        }
        if matches!(
            node.kind(),
            Kind::ObjectLiteralExpression | Kind::Identifier | Kind::CallExpression
        ) && let Some(context) = checker.get_contextual_type_exported(node, ContextFlags::None)
        {
            let ty = crate::check::element_types::type_at(checker, node);
            if let Some(shape) = records.shape(checker, ty, udon_int)
                && accessor_shapes.contains(&shape)
                && records.shape(checker, context, udon_int) != Some(shape)
            {
                let start = node.global_pos().unwrap_or(0);
                let end = node.global_end().unwrap_or(start);
                if !crate::site::outside_instance_body(start, end) {
                    typeudon_hir::bail_unsupported!(
                        "accessor objects must retain their exact descriptor shape"
                    );
                }
            }
        }
        let (receiver, name_site, symbol) = if node.kind() == Kind::PropertyAccessExpression {
            let member = node.as_property_access_expression();
            let Some(symbol) = checker.get_symbol_at_location_exported(member.name()) else {
                continue;
            };
            (
                member.expression(),
                crate::site::Site::of_tsrs(source, member.name()),
                symbol,
            )
        } else if computed_member {
            let access = node.as_element_access_expression();
            let key = access.argument_expression;
            let Some(name) = super::literal_keys::computed_member_name(source, key, checked) else {
                continue;
            };
            let receiver_type = crate::check::element_types::type_at(checker, access.expression());
            let receiver_type = checker.get_non_nullable_type(receiver_type);
            let Some(symbol) = checker.get_property_of_type_exported(receiver_type, &name) else {
                continue;
            };
            (
                access.expression(),
                crate::site::Site::of_tsrs(source, key),
                symbol,
            )
        } else {
            continue;
        };
        let declarations = symbol.declarations();
        let Some(get) = declarations.iter().find(|d| d.kind() == Kind::GetAccessor) else {
            continue;
        };
        let Some(get) = get.name().and_then(|n| n.global_pos()) else {
            continue;
        };
        let get = tsrs_scanner::skip_trivia(source, get);
        if !checked
            .accessors
            .literal_accessors
            .contains(&SourceOffset(get))
        {
            continue;
        }
        let set = declarations
            .iter()
            .find(|d| d.kind() == Kind::SetAccessor)
            .and_then(|d| d.name())
            .and_then(|n| n.global_pos())
            .map(|n| tsrs_scanner::skip_trivia(source, n))
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "literal accessors require a getter/setter pair".to_string(),
                )
            })?;
        let shape = checked.accessors.literal_methods[&SourceOffset(get)];
        let ty = crate::check::element_types::type_at(checker, receiver);
        if records.shape(checker, ty, udon_int) != Some(shape) {
            typeudon_hir::bail_unsupported!(
                "accessor receiver must retain its literal descriptor shape"
            );
        }
        if let Some(write) = crate::check::value_flow::write_of(node) {
            if write.node.kind() != Kind::BinaryExpression {
                typeudon_hir::bail_unsupported!(
                    "accessor delete and update expressions are unsupported"
                );
            }
            let discarded = !write.in_pattern
                && write
                    .node
                    .parent()
                    .is_some_and(|p| p.kind() == Kind::ExpressionStatement);
            if !discarded {
                typeudon_hir::bail_unsupported!(
                    "accessor assignments must be discarded statements"
                );
            }
            let operator = write.node.as_binary_expression().operator_token().kind();
            if !matches!(
                operator,
                Kind::EqualsToken
                    | Kind::PlusEqualsToken
                    | Kind::MinusEqualsToken
                    | Kind::AsteriskEqualsToken
                    | Kind::SlashEqualsToken
                    | Kind::PercentEqualsToken
            ) {
                typeudon_hir::bail_unsupported!("unsupported accessor assignment operator");
            }
        }
        if let Some(site) = name_site {
            checked.accessors.accessor_references.insert(
                site,
                Accessor {
                    shape,
                    get: crate::site::checker_offset(get),
                    set: crate::site::checker_offset(set),
                },
            );
        }
    }
    Ok(())
}

/// Whether executing this body reads or writes a binding from an outer project frame.
pub(super) fn captures_outer_binding(
    checker: &mut Checker,
    function: P<Node>,
    in_source: impl Fn(&P<Node>) -> bool,
) -> bool {
    unrepresented_outer_binding(checker, function, |_, _, binding| in_source(&binding))
}

pub fn unrepresented_outer_binding(
    checker: &mut Checker,
    function: P<Node>,
    mut unrepresented: impl FnMut(&mut Checker, P<Node>, P<Node>) -> bool,
) -> bool {
    let mut body = Vec::new();
    collect_nodes(function, &mut body);
    for node in body {
        if node.kind() != Kind::Identifier {
            continue;
        }
        let shorthand = node
            .parent()
            .filter(|parent| parent.kind() == Kind::ShorthandPropertyAssignment);
        if shorthand.is_none() && tsrs_ast::is_declaration_name(node) {
            continue;
        }
        let symbol = if shorthand.is_some() {
            checker.get_shorthand_assignment_value_symbol(shorthand)
        } else {
            checker.get_symbol_at_location_exported(node)
        };
        let Some(symbol) = symbol else {
            continue;
        };
        // Outlined methods have their own frame. Outer local slots cannot
        // stand in for a closure environment, including default parameters.
        // Library/host declarations have no project frame to capture; the
        // ordinary host authentication still determines their capability.
        if symbol.declarations().iter().any(|declaration| {
            matches!(
                declaration.kind(),
                Kind::VariableDeclaration | Kind::Parameter | Kind::BindingElement
            ) && !inside(*declaration, function)
                && unrepresented(checker, node, *declaration)
        }) {
            return true;
        }
    }
    false
}

fn inside(mut node: P<Node>, owner: P<Node>) -> bool {
    loop {
        if node == owner {
            return true;
        }
        let Some(parent) = node.parent() else {
            return false;
        };
        node = parent;
    }
}

/// The object-literal or class method registered for the call at this member site.
pub fn object_method_target_for_member(
    checked: &CheckedSource,
    member: &oxc_ast::ast::StaticMemberExpression<'_>,
) -> Option<crate::check::ObjectMethodTarget> {
    let site = crate::site::Site::of_oxc(member);
    checked
        .project_calls
        .object_method_calls
        .get(&site)
        .copied()
}
