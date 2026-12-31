use super::*;
use crate::check::arrays::Targets;
use crate::check::types::array_kind;
use crate::wrappers;

/// What `array_kind` reads to type the elements of an iterated array.
pub type ArrayFacts<'a> = (
    Targets,
    Option<P<Type>>,
    &'a [(P<Node>, P<Type>, ShapeId)],
    &'a records::Records,
);

// An array lists the positions below its length. Why not another object's keys from its type: the
// type does not say which keys the object holds or in what order they were added, so only the
// object's layout is recorded and the lowered program is asked (`class_keys::KeyListings`).
pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    (array_targets, udon_int, source_shapes, records): ArrayFacts<'_>,
    (listings, nodes): (&mut class_keys::KeyListings, &[P<Node>]),
    checked: &mut CheckedSource,
) {
    if node.kind() != Kind::ForInStatement {
        return;
    }
    let Some(site) = crate::site::Site::of_tsrs_node(source, node) else {
        return;
    };
    let expression = node.as_for_in_or_of_statement().expression();
    let Some(ty) = declared_types::declared_value(checker, expression) else {
        return;
    };
    if is_array_without_stored_undefined(checker, expression, ty, array_targets)
        && let Ok(kind) = array_kind(checker, ty, array_targets, udon_int, source_shapes, records)
    {
        checked
            .object_facts
            .for_in_arrays
            .insert(site, ValueType::array(kind));
    } else if let Some(listing) = listings.of(checker, records, udon_int, nodes, expression) {
        checked.object_facts.for_in_listings.insert(site, listing);
    }
}

/// An array whose own keys are the positions below its length that do not read as `undefined`.
/// Why not one whose elements may be `undefined`: a stored `undefined` has a key and a hole has
/// none, and the value read from either is the same.
///
/// The type answers for what other programs store: they are held to the type the author wrote, and
/// a call of a method whose type hides a missed read is refused (`inferred_returns::hidden_missed_read`). Why
/// not for this program: an element type inferred from a read does not say that the read may miss,
/// so whoever skips holes also asks `ArrayRequireNoUndefinedStoredHere`. A read whose element type
/// lost its `undefined` to a test is refused (`literal_reads.rs`).
///
/// `ty` is the type the array is lowered at. Why the author's type of `expression` is asked too: an
/// `unknown[]` is lowered at the element type its callers pass, while its stores were checked
/// against `unknown`.
pub fn is_array_without_stored_undefined(
    checker: &mut Checker,
    expression: P<Node>,
    ty: P<Type>,
    array_targets: Targets,
) -> bool {
    let written = checker.get_type_at_location(expression);
    let written = checker.get_non_nullable_type(written);
    states_elements_without_undefined(checker, ty, array_targets)
        && states_elements_without_undefined(checker, written, array_targets)
}

/// Whether `ty` is an array type whose element type rules `undefined` out. Only the author's type
/// can be asked alone: see [`is_array_without_stored_undefined`].
pub fn states_elements_without_undefined(
    checker: &mut Checker,
    ty: P<Type>,
    array_targets: Targets,
) -> bool {
    if !super::arrays::is_canonical(ty, array_targets)
        || super::arrays::is_heterogeneous_tuple(checker, ty)
    {
        return false;
    }
    crate::type_arguments(checker, ty)
        .iter()
        .all(|element| !nullability::may_be_undefined(*element))
}

/// The ordinary object-literal allocation that a const binding always holds. A type annotation
/// can affect what the checker reports about the value, but it cannot replace the allocation.
/// For example, deleting a key on this receiver cannot delete a key of a class instance.
pub(super) fn fresh_const_literal(
    checker: &mut Checker,
    identifier: P<Node>,
) -> Option<(P<Node>, P<Node>)> {
    let [variable] = checker
        .get_symbol_at_location_exported(identifier)
        .map(|symbol| symbol.declarations())?
    else {
        return None;
    };
    // `satisfies` only checks the literal, which stays the value.
    let mut initializer = super::held_literal::constant_initializer(*variable)?;
    initializer = wrappers::skip_outer_expressions(initializer, wrappers::TYPED);
    (initializer.kind() == Kind::ObjectLiteralExpression).then_some((*variable, initializer))
}

/// Every member is `name: value` or `name`, with a name written out: a spread, a method, an
/// accessor or a computed key would add or hide properties the type does not show in order.
pub fn has_only_plain_properties(literal: P<Node>) -> bool {
    let mut plain = true;
    literal.for_each_child(&mut |member| {
        plain &= matches!(
            member.kind(),
            Kind::PropertyAssignment | Kind::ShorthandPropertyAssignment
        ) && member.name().is_some_and(|name| {
            matches!(name.kind(), Kind::Identifier | Kind::StringLiteral)
                || name.kind() == Kind::NumericLiteral
        });
        false
    });
    plain
}

/// The keys of the object a project `enum` of numbers makes, in the order `Object.keys` lists them:
/// each member name, and for each member the text of its value, which maps back to the name
/// (`E[E.A = 0] = "A"`). Only whole values below 2^31 in magnitude are listed. A value two members share is one key.
pub fn enum_keys(
    checker: &mut Checker,
    argument: P<Node>,
    enum_declarations: &[P<Node>],
    read_before_last_declaration: impl Fn(P<tsrs_ast::Symbol>) -> bool,
) -> Option<Vec<String>> {
    let symbol = checker.get_symbol_at_location_exported(argument)?;
    // Why not an enum of a function body read before its last declaration: each declaration adds
    // its members when control reaches it, so the list of all of them is not what the read sees.
    // Why not an ambient enum: no object exists for it at run time.
    if !symbol.declarations().iter().all(|declaration| {
        enum_declarations.contains(declaration)
            && !declaration
                .modifier_flags()
                .contains(ModifierFlags::Ambient)
    }) || read_before_last_declaration(symbol)
    {
        return None;
    }
    let mut keys: Vec<String> = Vec::new();
    for declaration in symbol.declarations() {
        for member in declaration.as_enum_declaration().members().nodes() {
            let tsrs_checker::LiteralValue::Number(value) = checker.get_constant_value(*member)?
            else {
                return None;
            };
            let value = value.0;
            if value.fract() != 0.0 || value.abs() >= 2147483648.0 {
                return None;
            }
            let name = member.name()?.text().to_owned();
            // Two members of one value share the reverse key.
            for key in [name, typeudon_hir::constant::number_text(value)] {
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
        }
    }
    crate::integer_keys::order_keys(&mut keys, |name| name.as_str());
    Some(keys)
}
