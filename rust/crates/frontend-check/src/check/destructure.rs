use super::*;
use crate::check::registration::SymbolAt;

// Admit only exact source record data fields. Accessors, optional properties,
// computed keys and nested/rest patterns need their own normalization contracts.
#[allow(clippy::too_many_arguments)]
pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    records: &records::Records,
    udon_int: Option<P<Type>>,
    array_targets: arrays::Targets,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    hierarchy: &project_types::ProjectTypes,
    fields: &[(P<Node>, u32)],
    source: &str,
    checked: &mut CheckedSource,
) {
    if !matches!(
        node.kind(),
        Kind::VariableDeclaration | Kind::Parameter | Kind::BindingElement
    ) {
        return;
    }
    let Some(pattern) = node
        .name()
        .filter(|n| n.kind() == Kind::ObjectBindingPattern)
    else {
        return;
    };
    let ty = if node.kind() == Kind::Parameter {
        crate::check::element_types::type_at(checker, node)
    } else if node.kind() == Kind::BindingElement {
        // The value the element holds, which the normalization binds to a root of its own: the key
        // or position it reads, or its default where that is `undefined`.
        crate::check::element_types::type_at(checker, pattern)
    } else if let Some(initializer) = node.initializer() {
        crate::check::element_types::type_at(checker, initializer)
    } else {
        let Some(loop_node) = node
            .parent()
            .filter(|p| p.kind() == Kind::VariableDeclarationList)
            .and_then(|p| p.parent())
            .filter(|p| p.kind() == Kind::ForOfStatement)
        else {
            return;
        };
        let loop_node = loop_node.as_for_in_or_of_statement();
        // The elements a generator yields: the loop is written out as the generator's body after
        // the check (`generator_loops`), and the pattern reads the element as it is typed. So does
        // the pattern of a `for await`, whose element may be the value of a Promise.
        let looped = &checked.held_iterators.looped;
        if iterates_generator(checker, loop_node.expression(), source, looped)
            || loop_node.await_modifier().is_some()
        {
            crate::check::element_types::type_at(checker, pattern)
        } else {
            let array = crate::check::element_types::type_at(checker, loop_node.expression());
            if !arrays::is_canonical(array, array_targets) {
                return;
            }
            let Some(element) = arrays::array_item_type(checker, array) else {
                return;
            };
            element
        }
    };
    // `this` has the polymorphic `this` type, so it is matched through the class it appears in.
    let enclosing = node
        .initializer()
        .filter(|i| node.kind() != Kind::BindingElement && i.kind() == Kind::ThisKeyword)
        .and_then(|i| {
            let mut at = i.parent();
            while let Some(current) = at {
                // A function or object literal binds its own `this`, which is no instance of
                // the class around it.
                if matches!(
                    current.kind(),
                    Kind::ObjectLiteralExpression
                        | Kind::FunctionDeclaration
                        | Kind::FunctionExpression
                ) {
                    return None;
                }
                if matches!(
                    current.kind(),
                    Kind::ClassDeclaration | Kind::ClassExpression
                ) {
                    return Some(current);
                }
                at = current.parent();
            }
            None
        });
    if let Some((class, class_ty, shape)) = source_shapes.iter().find(|(class, class_ty, _)| {
        enclosing.map_or(*class_ty == ty, |enclosing| enclosing == *class)
    }) {
        class_instance(
            checker,
            *class_ty,
            pattern,
            *class,
            *shape,
            enclosing.is_some(),
            hierarchy,
            fields,
            source,
            checked,
        );
        return;
    }
    let Some(shape) = records.shape(checker, ty, udon_int) else {
        return;
    };
    let mut fields = Vec::new();
    let mut shapes = Vec::new();
    let mut rests = Vec::new();
    if !collect(
        checker,
        udon_int,
        records,
        pattern,
        shape,
        source,
        &mut fields,
        &mut shapes,
        &mut rests,
    ) {
        return;
    }
    checked.locals.object_rests.extend(rests);
    if !fields.is_empty() || !shapes.is_empty() {
        checked.locals.destructuring_shapes.extend(shapes);
        checked.locals.destructuring_fields.extend(fields);
    }
}

/// Whether a loop over `expression` iterates a call of a generator function or method of the
/// program: `expression` calls it by its name, or is the variable that stands for the call
/// (`HeldIterators::looped`).
pub fn iterates_generator(
    checker: &mut Checker,
    expression: P<Node>,
    source: &str,
    looped: &HashSet<InstancePosition>,
) -> bool {
    if stands_for_call(expression, source, looped) {
        return true;
    }
    if expression.kind() != Kind::CallExpression {
        return false;
    }
    let callee = expression.as_call_expression().expression();
    let symbol = match callee.kind() {
        Kind::Identifier => checker.symbol_at(callee),
        Kind::PropertyAccessExpression => super::called_body::possible_symbol(checker, callee),
        _ => None,
    };
    symbol.is_some_and(|symbol| {
        symbol
            .declarations()
            .iter()
            .any(|declaration| match declaration.kind() {
                Kind::FunctionDeclaration => declaration
                    .as_function_declaration()
                    .asterisk_token()
                    .is_some(),
                Kind::MethodDeclaration => declaration
                    .as_method_declaration()
                    .asterisk_token()
                    .is_some(),
                _ => false,
            })
    })
}

/// Whether `name` is of a variable that stands for the call that starts it.
pub fn stands_for_call(name: P<Node>, source: &str, looped: &HashSet<InstancePosition>) -> bool {
    let name = tsrs_ast::skip_parentheses(name);
    name.kind() == Kind::Identifier
        && offset_of(name, source)
            .is_some_and(|at| looped.contains(&InstancePosition::authored(at)))
}

/// The keys of a pattern made only of plain `key` and `key: name` elements, each with the declared
/// field it reads (accepted by `owns`). A default, a nested pattern or a rest would need a record
/// to hold the intermediate value, so any of them makes the pattern unsupported.
fn plain_keys(
    checker: &mut Checker,
    ty: P<Type>,
    pattern: P<Node>,
    fields: &[(P<Node>, u32)],
    source: &str,
    owns: &dyn Fn(P<Node>) -> bool,
) -> Option<Vec<(crate::site::Site<crate::site::Ident>, u32)>> {
    let mut found = Vec::new();
    for element in pattern.as_binding_pattern().elements().nodes() {
        if element.kind() != Kind::BindingElement
            || element.as_binding_element().dot_dot_dot_token().is_some()
            || element.initializer().is_some()
            || element.name().is_none_or(|n| n.kind() != Kind::Identifier)
        {
            return None;
        }
        let key = element
            .property_name_or_name()
            .filter(|n| n.kind() == Kind::Identifier)?;
        let symbol = checker.get_property_of_type_exported(ty, key.text())?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        if !owns(*declaration) {
            return None;
        }
        let (_, identity) = fields.iter().find(|(seed, _)| seed == declaration)?;
        found.push((crate::site::Site::of_tsrs_ident(source, key)?, *identity));
    }
    (!found.is_empty()).then_some(found)
}

/// `const { a, b: c } = instance` of a project class reads the instance's declared data fields, as
/// `instance.a` does. `this` is no record whichever class it is in (a behaviour's fields are not
/// an object's), so its keys are read from `this` itself and the lowering picks the target.
#[allow(clippy::too_many_arguments)]
fn class_instance(
    checker: &mut Checker,
    ty: P<Type>,
    pattern: P<Node>,
    class: P<Node>,
    shape: ShapeId,
    is_this: bool,
    hierarchy: &project_types::ProjectTypes,
    fields: &[(P<Node>, u32)],
    source: &str,
    checked: &mut CheckedSource,
) {
    let owns = |declaration: P<Node>| {
        !declaration.modifier_flags().contains(ModifierFlags::Static)
            && (declaration.kind() == Kind::PropertyDeclaration
                && hierarchy.declares_for(class, declaration.parent())
                || declaration.parent().is_some_and(|parent| {
                    tsrs_ast::is_parameter_property_declaration(declaration, parent)
                        && parent.parent() == Some(class)
                }))
    };
    let Some(found) = plain_keys(checker, ty, pattern, fields, source, &owns) else {
        return;
    };
    if is_this {
        for (key, field) in found {
            checked
                .locals
                .this_destructuring_fields
                .insert(key, ObjectFieldTarget { shape, field });
        }
        return;
    }
    let Some(pattern_site) = crate::site::Site::of_tsrs_node(source, pattern) else {
        return;
    };
    checked
        .locals
        .destructuring_shapes
        .insert(pattern_site, shape);
    for (key, field) in found {
        checked.object_facts.object_field_references.insert(
            InstancePosition::authored(key.start()),
            ObjectFieldTarget { shape, field },
        );
    }
}

type FieldFact = (
    crate::site::Site<crate::site::Ident>,
    (ObjectFieldTarget, ValueType),
);

/// The facts of `pattern` read from a record of `shape`: each key's field, and, for a nested
/// pattern, the pattern's own record. False when any element is not a plain `key` or `key: name`
/// or `key: pattern` (a default allowed) of a field of the shape. The pattern an element holds is
/// registered by its own element, which reads the value the key holds.
#[allow(clippy::too_many_arguments)]
fn collect(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    records: &records::Records,
    pattern: P<Node>,
    shape: ShapeId,
    source: &str,
    fields: &mut Vec<FieldFact>,
    shapes: &mut Vec<(crate::site::Site<crate::site::ObjectPattern>, ShapeId)>,
    rests: &mut Vec<(crate::site::Site<crate::site::Ident>, ObjectRest)>,
) -> bool {
    let Some(pattern_site) = crate::site::Site::of_tsrs_node(source, pattern) else {
        return false;
    };
    let elements = pattern.as_binding_pattern().elements().nodes();
    let mut named = Vec::new();
    for (index, element) in elements.iter().enumerate() {
        if element.kind() == Kind::BindingElement
            && element.as_binding_element().dot_dot_dot_token().is_some()
        {
            // A rest is the last element of a pattern: a copy of the other fields.
            let Some(name) = element
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
            else {
                return false;
            };
            if index + 1 != elements.len() || element.initializer().is_some() {
                return false;
            }
            let Some(rest) = rest_copy(checker, udon_int, records, name, shape, &named, source)
            else {
                return false;
            };
            let Some(name_site) = crate::site::Site::of_tsrs_ident(source, name) else {
                return false;
            };
            rests.push((name_site, rest));
            continue;
        }
        if element.kind() != Kind::BindingElement {
            return false;
        }
        let Some(name) = element.name() else {
            return false;
        };
        let Some(key) = element
            .property_name_or_name()
            .filter(|n| n.kind() == Kind::Identifier)
        else {
            return false;
        };
        let Some(field) = records.shapes[&shape]
            .fields
            .iter()
            .find(|f| f.name == key.text())
        else {
            return false;
        };
        named.push(key.text().to_string());
        let Some(key_site) = crate::site::Site::of_tsrs_ident(source, key) else {
            return false;
        };
        fields.push((
            key_site,
            (
                ObjectFieldTarget {
                    shape,
                    field: field.identity,
                },
                field.ty,
            ),
        ));
        match name.kind() {
            Kind::Identifier => {}
            // `key: pattern` reads the field, then destructures the value it holds.
            Kind::ObjectBindingPattern | Kind::ArrayBindingPattern => {}
            _ => return false,
        }
    }
    if !pattern.as_binding_pattern().elements().nodes().is_empty() {
        shapes.push((pattern_site, shape));
    }
    true
}

/// The record a rest binding is: the fields of `shape` that the pattern did not name, with the
/// same types, in a record of their own. Why exactly that set: TypeScript types the rest as the
/// properties left over, and a layout that holds anything else would copy something Node's rest
/// does not have or drop something it does.
fn rest_copy(
    checker: &mut Checker,
    udon_int: Option<P<Type>>,
    records: &records::Records,
    name: P<Node>,
    shape: ShapeId,
    named: &[String],
    source: &str,
) -> Option<ObjectRest> {
    let _ = source;
    let ty = crate::check::element_types::type_at(checker, name);
    let rest_shape = records.shape(checker, ty, udon_int)?;
    let remaining: Vec<_> = records.shapes[&shape]
        .fields
        .iter()
        .filter(|field| !named.contains(&field.name))
        .collect();
    let rest = &records.shapes[&rest_shape].fields;
    // The normalized program spells each field as `name: root.name`, which only an identifier
    // allows.
    if remaining.is_empty()
        || remaining.len() != rest.len()
        || rest
            .iter()
            .any(|field| !oxc_syntax::identifier::is_identifier_name(&field.name))
    {
        return None;
    }
    let mut copies = Vec::new();
    for field in rest {
        let origin = remaining.iter().find(|origin| {
            origin.name == field.name && origin.ty == field.ty && !origin.optional
        })?;
        copies.push(RestCopy {
            name: field.name.clone(),
            from: origin.identity,
            to: field.identity,
        });
    }
    Some(ObjectRest {
        source: shape,
        shape: rest_shape,
        copies,
    })
}
