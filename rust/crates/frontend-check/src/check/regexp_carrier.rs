//! The effective result/declaration carrier of a match array written with one of the default
//! library's standard names.
//!
//! Upstream TypeScript declares `RegExpExecArray` and `RegExpMatchArray` as non-generic arrays
//! of strings. This compiler's library records a capture that may take no part as a `string |
//! undefined` element, so the checker's calls return an internal instantiation of those interfaces
//! whose element type says whether an absent capture is possible. A declaration that writes the
//! standard non-generic annotation asks for the library type, not for the compiler's internal
//! type argument; refusing it, or silently replacing its elements with total strings, would lose
//! the actual capture presence the call already proved.
//!
//! This owner derives the declaration's effective type from the checker's checked result of its
//! actual initializer: the declared match array keeps its nullability and library declaration
//! identity, while its element type is the actual one when that includes `undefined`. No cast,
//! no blanket optional element, and no assertion that a group is always present. The same function
//! is the checker callback; the registration and lowering read the effective symbol type it gives.
use super::library_identity::only_default_library_declarations_where;
use super::regexp_patterns::MATCH_ARRAYS;
use super::*;

/// What the checker proved about a match array's element carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ElementCarrier {
    /// Every capturing group of the matched result took part: every entry is a string.
    Present,
    /// A capturing group may take no part: an entry is a string or a present `undefined`.
    Optional,
}

/// The authenticated library match array in `ty`.
struct MatchArray {
    target: P<Type>,
    element: ElementCarrier,
}

/// Makes a declaration whose annotation names the default library's match array use the
/// effective element carrier of its actual initializer. Called by the checker before it types
/// the variable, so every read, alias and guard sees the same carrier.
pub(crate) fn effective_declared_type(
    checker: &mut Checker,
    declaration: P<Node>,
    declared: P<Type>,
) -> Option<P<Type>> {
    if declaration.kind() != Kind::VariableDeclaration
        || declaration.flags().intersects(tsrs_ast::NodeFlags::Ambient)
    {
        return None;
    }
    let name = declaration.name()?;
    if name.kind() != Kind::Identifier {
        return None;
    }
    let initializer = declaration.initializer()?;
    let (declared_present, declared_null, declared_undefined) = split_carrier_union(declared);
    let [declared_present] = declared_present.as_slice() else {
        return None;
    };
    let program = checker.program();
    let declared_carrier = match_array(checker, program, *declared_present)?;
    if declared_carrier.element != ElementCarrier::Present {
        return None;
    }
    let actual = checker.get_type_of_expression_without_context(initializer);
    let (actual_present, _, _) = split_carrier_union(actual);
    if actual_present.is_empty() {
        return None;
    }
    let mut optional = false;
    for &part in &actual_present {
        let carrier = match_array(checker, program, part)?;
        optional |= carrier.element == ElementCarrier::Optional;
    }
    if !optional {
        return None;
    }
    let string = checker.get_string_type();
    let undefined = checker.get_undefined_type();
    let element = checker.get_union_type_exported(&[string, undefined]);
    let present = checker.create_type_reference(declared_carrier.target, &[element]);
    let mut members = vec![present];
    if declared_null {
        members.push(checker.get_null_type());
    }
    if declared_undefined {
        members.push(undefined);
    }
    Some(checker.get_union_type_exported(&members))
}

/// The present members of a carrier union, and whether it also admits `null` or `undefined`.
fn split_carrier_union(ty: P<Type>) -> (Vec<P<Type>>, bool, bool) {
    if ty.flags().intersects(TypeFlags::Union) {
        let mut present = Vec::new();
        let mut null = false;
        let mut undefined = false;
        for &member in ty.types() {
            if member.flags() == TypeFlags::Null {
                null = true;
            } else if member
                .flags()
                .intersects(TypeFlags::Undefined | TypeFlags::Void)
            {
                undefined = true;
            } else if member.flags() != TypeFlags::Never {
                present.push(member);
            }
        }
        return (present, null, undefined);
    }
    if ty.flags() == TypeFlags::Null {
        return (Vec::new(), true, false);
    }
    if ty
        .flags()
        .intersects(TypeFlags::Undefined | TypeFlags::Void)
    {
        return (Vec::new(), false, true);
    }
    if ty.flags() == TypeFlags::Never {
        return (Vec::new(), false, false);
    }
    (vec![ty], false, false)
}

/// The authenticated default-library match array interface of `ty`, with its element carrier.
fn match_array(
    checker: &mut Checker,
    program: &dyn tsrs_checker::Program,
    ty: P<Type>,
) -> Option<MatchArray> {
    if ty.flags() != TypeFlags::Object || !ty.object_flags().intersects(ObjectFlags::Reference) {
        return None;
    }
    let symbol = ty.symbol()?;
    let name = symbol.name();
    if !MATCH_ARRAYS.contains(&name) {
        return None;
    }
    if !only_default_library_declarations_where(symbol.declarations(), |path| {
        program.is_source_file_default_library(path)
    }) {
        return None;
    }
    let target = ty.target()?;
    let [element] = checker.get_type_arguments_exported(ty) else {
        return None;
    };
    let element = element_carrier(checker, *element)?;
    Some(MatchArray { target, element })
}

/// Whether `ty` is `string` or the union of `string` and `undefined` the library records.
fn element_carrier(checker: &mut Checker, ty: P<Type>) -> Option<ElementCarrier> {
    let string = checker.get_string_type();
    let undefined = checker.get_undefined_type();
    if ty == string {
        return Some(ElementCarrier::Present);
    }
    if ty.flags().intersects(TypeFlags::Union) {
        let mut has_string = false;
        let mut has_undefined = false;
        for &member in ty.types() {
            if member == string {
                has_string = true;
            } else if member == undefined
                || member
                    .flags()
                    .intersects(TypeFlags::Undefined | TypeFlags::Void)
            {
                has_undefined = true;
            } else {
                return None;
            }
        }
        if has_string && has_undefined {
            return Some(ElementCarrier::Optional);
        }
    }
    None
}
