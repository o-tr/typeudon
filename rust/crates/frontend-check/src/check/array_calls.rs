//! The calls of a method of the default library's arrays and maps.
//!
//! A call is one when the property name resolves to a method signature of the default library's
//! `Array`, typed array, `Map` or `ReadonlyMap` interface. Why not the spelled name: a class of the program may
//! declare its own `sort` or `map`, which means something else and must not be treated as the
//! array's.
use super::*;
use crate::files::GlobalPosition as _;

/// The starts of the names of those calls among the nodes the checked-source pass already walked, recorded in
/// `checked` for the layers that read its facts.
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) {
    let calls = names(checker, nodes, source);
    checked.library_sort_calls = calls
        .iter()
        .filter(|(_, name)| SORTS.contains(&name.as_str()))
        .map(|(start, _)| InstancePosition::authored(*start))
        .collect();
    checked.library_array_calls = calls.into_keys().map(InstancePosition::authored).collect();
}

/// The library's methods that sort in place or on a copy.
const SORTS: [&str; 2] = ["sort", "toSorted"];

/// The interfaces whose methods are the library's array and map calls: arrays, typed arrays and
/// maps. Looked up once as the default library's own global symbols, so a program's interface of
/// the same name that is not merged into them is a different symbol.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LibraryFamily {
    OrdinaryArray,
    Other,
}

const FAMILY: [(LibraryFamily, &str); 17] = [
    (LibraryFamily::OrdinaryArray, "Array"),
    (LibraryFamily::OrdinaryArray, "ReadonlyArray"),
    (LibraryFamily::Other, "ConcatArray"),
    (LibraryFamily::Other, "Int8Array"),
    (LibraryFamily::Other, "Uint8Array"),
    (LibraryFamily::Other, "Uint8ClampedArray"),
    (LibraryFamily::Other, "Int16Array"),
    (LibraryFamily::Other, "Uint16Array"),
    (LibraryFamily::Other, "Int32Array"),
    (LibraryFamily::Other, "Uint32Array"),
    (LibraryFamily::Other, "Float16Array"),
    (LibraryFamily::Other, "Float32Array"),
    (LibraryFamily::Other, "Float64Array"),
    (LibraryFamily::Other, "BigInt64Array"),
    (LibraryFamily::Other, "BigUint64Array"),
    (LibraryFamily::Other, "Map"),
    (LibraryFamily::Other, "ReadonlyMap"),
];

/// Whether `name`, the member of a call, is a method of the library's collections.
pub(super) fn is_library_collection_method(checker: &mut Checker, name: P<Node>) -> bool {
    library_method(
        checker,
        name,
        FAMILY
            .iter()
            .map(|(_, name)| name)
            .chain(&["Set", "ReadonlySet"]),
    )
}

/// Whether the selected method is on the ordinary Array or ReadonlyArray interface.
/// Typed array map coerces its callback result; it does not hold the returned object.
pub(super) fn is_library_ordinary_array_method(checker: &mut Checker, name: P<Node>) -> bool {
    library_method(
        checker,
        name,
        FAMILY
            .iter()
            .filter_map(|(family, name)| (*family == LibraryFamily::OrdinaryArray).then_some(name)),
    )
}

fn library_method<'a>(
    checker: &mut Checker,
    name: P<Node>,
    family: impl Iterator<Item = &'a &'static str>,
) -> bool {
    let owners: Vec<P<Node>> = family
        .filter_map(|name| checker.get_global_symbol_exported(name, SymbolFlags::Type, None))
        .flat_map(|symbol| symbol.declarations().to_vec())
        .collect();
    checker
        .get_symbol_at_location_exported(name)
        .is_some_and(|symbol| is_member_of(symbol.declarations(), name, &owners))
}

/// Why a different file from the call: a declaration of the program's own that merges into one of
/// these interfaces is not the library's method.
fn is_member_of(declarations: &[P<Node>], call: P<Node>, owners: &[P<Node>]) -> bool {
    let call_file = tsrs_ast::get_source_file_of_node(call);
    !declarations.is_empty()
        && declarations.iter().all(|declaration| {
            declaration.kind() == Kind::MethodSignature
                && tsrs_ast::get_source_file_of_node(*declaration)
                    .is_some_and(|file| Some(file) != call_file)
                && declaration
                    .parent()
                    .is_some_and(|owner| owners.contains(&owner))
        })
}

fn names(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
) -> std::collections::HashMap<u32, String> {
    let owners: Vec<P<Node>> = FAMILY
        .iter()
        .map(|(_, name)| name)
        .filter_map(|name| checker.get_global_symbol_exported(name, SymbolFlags::Type, None))
        .flat_map(|symbol| symbol.declarations().to_vec())
        .collect();
    let mut starts = std::collections::HashMap::new();
    for call in nodes {
        if call.kind() != Kind::CallExpression {
            continue;
        }
        let Some(callee) = call
            .expression()
            .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
        else {
            continue;
        };
        let name = callee.as_property_access_expression().name();
        let Some(symbol) = super::called_body::declared_symbol(checker, callee) else {
            continue;
        };
        let library_array = is_member_of(symbol.declarations(), *call, &owners);
        if library_array
            && let Some(start) = name
                .global_pos()
                .map(|at| tsrs_scanner::skip_trivia(source, at))
        {
            starts.insert(start, symbol.name().to_owned());
        }
    }
    starts
}
