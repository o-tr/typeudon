//! The definitions of this module that the shared checks also read; the rest is in the same module of
//! `typeudon-frontend-registration`.

use super::*;

/// Whether every value of `ty` is a primitive, so none can be an array or a thenable. `boolean` is the union of
/// `true` and `false`, so a union counts when each of its members does.
pub fn never_an_array(ty: P<Type>) -> bool {
    let primitive = TypeFlags::StringLike
        | TypeFlags::NumberLike
        | TypeFlags::BooleanLike
        | TypeFlags::BigIntLike
        | TypeFlags::Null
        | TypeFlags::Undefined;
    if ty.flags().contains(TypeFlags::Union) {
        ty.types().iter().all(|member| never_an_array(*member))
    } else {
        !ty.flags().is_empty() && primitive.contains(ty.flags())
    }
}

/// Whether no value of `ty` can be a thenable: a primitive, or an object type that declares no
/// `then`. The program is the whole world, so a class or record without one has no instance with
/// one; an interface says nothing about the classes that implement it, which the backend refuses
/// where it can still see the shapes.
pub fn never_a_thenable(checker: &mut Checker, ty: P<Type>) -> bool {
    if ty.flags().contains(TypeFlags::Union) {
        return ty
            .types()
            .iter()
            .all(|member| never_a_thenable(checker, *member));
    }
    never_an_array(ty)
        || (ty.flags().contains(TypeFlags::Object)
            && checker.get_property_of_type_exported(ty, "then").is_none())
}

/// The symbol an identifier use stands for. Why not `get_symbol_at_location_exported` alone: for the
/// name of a shorthand `{ o }` it answers with the property, so a use of the variable there would
/// not be seen.
pub fn use_symbol(checker: &mut Checker, node: P<Node>) -> Option<P<tsrs_ast::Symbol>> {
    crate::symbol_uses::use_symbol(checker, node, |checker, node| checker.symbol_at(node))
}

/// Whether a value of `ty` is or holds a function: in a member of a union, a type argument (an
/// array, a tuple, a map, a Promise) or a property that the project declares. A handle of a
/// behaviour or a host object is a reference, and holds none. A class instance is asked about its
/// members only where `instances` says so: a layout carries none.
pub fn holds_function(
    checker: &mut Checker,
    native: &crate::check::host_registry::NativeDeclarations,
    instances: bool,
    ty: P<Type>,
    seen: &mut HashSet<P<Type>>,
) -> bool {
    if native.crossing_handles.contains(&ty)
        || native
            .native_types
            .iter()
            .any(|(declared, kind)| *declared == ty && matches!(kind, NativeKind::External(_)))
    {
        return false;
    }
    // Why true: a type this deep is one that expands without end, which nothing here can clear.
    if seen.len() > 1000 {
        return true;
    }
    if ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        return ty
            .types()
            .to_vec()
            .into_iter()
            .any(|member| holds_function(checker, native, instances, member, seen));
    }
    if !ty.flags().intersects(TypeFlags::Object) || !seen.insert(ty) {
        return false;
    }
    // Why true: this many object types is a type that expands without end, which nothing here
    // can clear. Members of a union of literals are no object types and are not counted.
    if seen.len() > 1000 {
        return true;
    }
    if !checker
        .get_signatures_of_type_exported(ty, SignatureKind::Call)
        .is_empty()
    {
        return true;
    }
    if ty.object_flags().intersects(ObjectFlags::Reference)
        && crate::type_arguments(checker, ty)
            .to_vec()
            .into_iter()
            .any(|argument| holds_function(checker, native, instances, argument, seen))
    {
        return true;
    }
    if !instances
        && ty.symbol().is_some_and(|symbol| {
            symbol
                .value_declaration()
                .is_some_and(|declaration| declaration.kind() == Kind::ClassDeclaration)
        })
    {
        return false;
    }
    let library = tsrs_vfs::bundled::lib_path();
    checker
        .get_properties_of_type_exported(ty)
        .to_vec()
        .into_iter()
        .any(|property| {
            let declared_by_library = property.declarations().first().is_some_and(|declaration| {
                tsrs_ast::get_source_file_of_node(*declaration)
                    .is_some_and(|file| file.file_name().starts_with(&library))
            });
            if declared_by_library {
                return false;
            }
            let ty = checker.get_type_of_symbol_exported(property);
            holds_function(checker, native, instances, ty, seen)
        })
}
