use super::registration::SymbolAt;
use super::*;

// `'key' in o` for an optional field reads the record's presence of that field; any other test of a
// record or a class is answered by the lowering from what the lowered program makes. Why nothing
// answers it from the type alone: the keys an object holds change at run time.
//
// A name is also `in` an object through its prototype: the members of `Object.prototype`.
pub const OBJECT_PROTOTYPE: [&str; 12] = [
    "constructor",
    "toString",
    "toLocaleString",
    "valueOf",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "__proto__",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
];

pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
    metadata_error: &mut Option<anyhow::Error>,
    (records, udon_int, listings, nodes): (
        &records::Records,
        Option<P<Type>>,
        &mut super::class_keys::KeyListings,
        &[P<Node>],
    ),
    installed: &HashSet<P<Node>>,
) {
    if node.kind() != Kind::BinaryExpression {
        return;
    }
    let binary = node.as_binary_expression();
    if binary.operator_token().kind() != Kind::InKeyword {
        return;
    }
    if binary.left().kind() == Kind::PrivateIdentifier {
        record_private_static_in(
            checker,
            binary,
            node,
            source,
            checked,
            metadata_error,
            installed,
        );
        return;
    }
    let Some(key) = super::literal_keys::constant_key(checker, binary.left()) else {
        return;
    };
    let Some(site) = crate::site::Site::of_tsrs_expr(source, node) else {
        return;
    };
    if binary.right().kind() == Kind::Identifier
        && let Some(ty) = declared_types::declared_value(checker, binary.right())
        && let Some(target) = optional_slot(checker, records, ty, udon_int, &key, SlotUse::Presence)
    {
        checked.references.property_presence.insert(site, target);
    } else if let Some(listing) = listings.of(checker, records, udon_int, nodes, binary.right()) {
        checked
            .object_facts
            .in_listings
            .insert(site, (listing, key));
    }
}

/// A private static brand test `#name in value`: the field is on its declaring class alone, so a
/// value of another type never has it. A variable is still evaluated (so a read of an
/// uninitialized binding throws). The class itself carries the field only after installation.
fn record_private_static_in(
    checker: &mut Checker,
    binary: &tsrs_ast::BinaryExpression,
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
    metadata_error: &mut Option<anyhow::Error>,
    installed: &HashSet<P<Node>>,
) {
    let Some(symbol) = checker.symbol_at(binary.left()) else {
        return;
    };
    let declarations = symbol.declarations();
    if declarations.is_empty()
        || !declarations
            .iter()
            .all(|declaration| declaration.modifier_flags().contains(ModifierFlags::Static))
    {
        return;
    }
    let right = binary.right();
    let Some(site) = crate::site::Site::of_tsrs_expr(source, node) else {
        return;
    };
    let Some(right_symbol) = (right.kind() == Kind::Identifier)
        .then(|| checker.symbol_at(right))
        .flatten()
    else {
        metadata_error.get_or_insert_with(|| {
            typeudon_hir::Unsupported::reject(
                "an ECMAScript-private static member of a base class is not tested with `in` except on a variable",
            )
        });
        return;
    };
    let own_class = right_symbol.declarations().iter().any(|declaration| {
        declarations
            .iter()
            .any(|field| field.parent() == Some(*declaration))
    });
    if own_class {
        if let Some(field) = private_members::static_brand_field(checker, right)
            && installed.contains(&field)
            && let this_binding::This::Class { member } = this_binding::this_at(node)
            && member.kind() == Kind::MethodDeclaration
            && inheritance::member_declaring_owner(member) == field.parent()
            && hierarchy::is_in_no_function(node, member)
        {
            checked
                .references
                .private_static_in
                .insert(site, PrivateStaticTest::Constant(true));
            return;
        }
        metadata_error.get_or_insert_with(|| {
            typeudon_hir::Unsupported::reject(
                "an ECMAScript-private static member of a base class is not tested with `in` except on a variable",
            )
        });
        return;
    }
    let truthy_check = !right_symbol
        .flags()
        .intersects(SymbolFlags::Class | SymbolFlags::Function);
    checked.references.private_static_in.insert(
        site,
        if truthy_check {
            PrivateStaticTest::EvaluateThenFalse
        } else {
            PrivateStaticTest::Constant(false)
        },
    );
}

/// A static name of an optional plain data property on a present exact record.
pub(super) fn optional_field(
    checker: &mut Checker,
    records: &records::Records,
    ty: P<Type>,
    udon_int: Option<P<Type>>,
    key: &str,
) -> Option<ObjectFieldTarget> {
    optional_slot(checker, records, ty, udon_int, key, SlotUse::Delete)
}

/// A delete on a widened record can use the dedicated checked operation only
/// when the finalized physical shape has the full declared data key set.
/// Do not use this to admit additional `in` expressions.
pub(super) fn same_key_widened_delete_field(
    checker: &mut Checker,
    records: &records::Records,
    ty: P<Type>,
    udon_int: Option<P<Type>>,
    key: &str,
    facts: &ObjectFacts,
) -> Option<ObjectFieldTarget> {
    optional_slot(
        checker,
        records,
        ty,
        udon_int,
        key,
        SlotUse::WidenedDelete(facts),
    )
}

enum SlotUse<'a> {
    Presence,
    Delete,
    WidenedDelete(&'a ObjectFacts),
}

fn optional_slot(
    checker: &mut Checker,
    records: &records::Records,
    ty: P<Type>,
    udon_int: Option<P<Type>>,
    key: &str,
    usage: SlotUse<'_>,
) -> Option<ObjectFieldTarget> {
    if checker.get_non_nullable_type(ty) != ty || OBJECT_PROTOTYPE.contains(&key) {
        return None;
    }
    let shape = records.shape(checker, ty, udon_int)?;
    match (records.widened.contains(&shape), &usage) {
        (true, SlotUse::WidenedDelete(facts))
            if facts.preserves_record_key_set(shape)
                && !records.shared.contains(&shape)
                && records.class_type(shape).is_none() => {}
        (false, SlotUse::Presence | SlotUse::Delete) => {}
        _ => return None,
    }
    let field = records.shapes.get(&shape)?.fields.iter().find(|field| {
        field.name == key
            && field.ty.undefined
            && match usage {
                SlotUse::Presence => field.may_be_absent(),
                SlotUse::Delete => field.optional,
                SlotUse::WidenedDelete(_) => {
                    field.optional && field.mutable && field.role == records::FieldRole::Declared
                }
            }
    })?;
    Some(ObjectFieldTarget {
        shape,
        field: field.identity,
    })
}
