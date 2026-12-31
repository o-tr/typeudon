use super::*;
use crate::wrappers;

/// Whether declarations name plain data properties rather than accessors or methods.
pub(super) fn plain_data_declarations(declarations: &[P<Node>]) -> bool {
    !declarations.is_empty()
        && declarations.iter().all(|declaration| {
            matches!(
                declaration.kind(),
                Kind::PropertySignature | Kind::PropertyDeclaration
            )
        })
}

pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    input: &source::SourceInventory<'_>,
    checked: &mut CheckedSource,
    project: &project_types::ProjectTypes,
    listings: &mut class_keys::KeyListings,
    udon_int: Option<P<Type>>,
) {
    if node.kind() != Kind::DeleteExpression {
        return;
    }
    let source = input.text;
    let records = &project.records;
    let Some(statement) = node.parent() else {
        return;
    };
    if statement.kind() != Kind::ExpressionStatement {
        return;
    }
    let Some(mut target) = node.expression() else {
        return;
    };
    target = wrappers::skip_outer_expressions(target, wrappers::PARENTHESES);
    if target.kind() != Kind::PropertyAccessExpression || target.question_dot_token().is_some() {
        return;
    }
    // `delete (accessorObject as { value?: number }).value` is the form `dead_accessor_delete`
    // recognizes, and an assignment would run the accessor's setter.
    let mut object = target.expression();
    while let Some(inner) = object
        && matches!(
            inner.kind(),
            Kind::ParenthesizedExpression | Kind::AsExpression | Kind::TypeAssertionExpression
        )
    {
        if inner.kind() != Kind::ParenthesizedExpression {
            return;
        }
        object = inner.expression();
    }
    let Some(name) = target.name() else {
        return;
    };
    checked
        .object_facts
        .deleted_names
        .insert(name.text().to_owned());
    let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
        return;
    };
    let declarations = symbol.declarations();
    if !symbol.flags().intersects(SymbolFlags::Optional) || !plain_data_declarations(declarations) {
        return;
    }
    if let (Some(object), Some(site)) = (object, crate::site::Site::of_tsrs_expr(source, node))
        && let Some(ty) = declared_types::declared_value(checker, object)
    {
        if let Some(field) =
            in_operator::optional_field(checker, records, ty, udon_int, name.text())
        {
            checked.references.record_deletes.insert(site, field);
            return;
        }
        // A later generic merge can revoke a widened record's same-key layout proof.
        if object.kind() == Kind::Identifier
            && checker
                .get_symbol_at_location_exported(object)
                .is_some_and(|symbol| {
                    let declarations = symbol.declarations();
                    !declarations.is_empty()
                        && declarations.iter().all(|declaration| {
                            matches!(
                                declaration.kind(),
                                Kind::Parameter | Kind::VariableDeclaration
                            )
                        })
                })
            && let Some(field) = in_operator::same_key_widened_delete_field(
                checker,
                records,
                ty,
                udon_int,
                name.text(),
                &checked.object_facts,
            )
        {
            checked.references.record_deletes.insert(site, field);
        }
    }
    checked
        .object_facts
        .deleted_shapes
        .extend(records.class_shapes_declaring(checker, name.text(), declarations));
    if let Some(object) = object {
        // Why no delete where the type is not known: the shape that loses the field is unknown.
        let Some(ty) = declared_types::declared_value(checker, object) else {
            return;
        };
        if let Some(shape) = records
            .shape(checker, ty, udon_int)
            .or_else(|| records.class_shape(ty))
        {
            checked.object_facts.deleted_shapes.insert(shape);
        }
    }
    if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
        // An interface signature alone does not identify a physical presence cell.
        // Match the exact source declaration used for field reads and spread.
        let field = (|| {
            let [declaration] = declarations else {
                return None;
            };
            if declaration.kind() != Kind::PropertyDeclaration
                || declaration.question_token().is_none()
            {
                return None;
            }
            let receiver = object?;
            let (owner, shape) = if receiver.kind() == Kind::ThisKeyword {
                let this_binding::This::Instance { class, .. } = this_binding::this_at(receiver)
                else {
                    return None;
                };
                let &(_, ty, shape) = project
                    .source_shapes
                    .iter()
                    .find(|(owner, _, _)| *owner == class)?;
                if project.records.view_types.contains_key(&ty) {
                    return None;
                }
                (class, shape)
            } else {
                let (owner, shape, class) =
                    listings.exact_class(checker, project, input, receiver)?;
                if !class.keys.optional_own.contains(name.text()) {
                    return None;
                }
                (owner, shape)
            };
            if declaration.parent() != Some(owner) {
                return None;
            }
            let field = registration::source_field(project, input, owner, shape, *declaration)?;
            Some(ObjectFieldTarget { shape, field })
        })();
        checked.references.optional_deletes.insert(site, field);
    }
}
