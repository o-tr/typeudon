//! The one read of a type's arguments from the checker.

use tsrs_checker::{Checker, ObjectFlags, Type, TypeFlags};
use tsrs_core::P;

/// The type arguments of `ty`, or none where it is no type reference.
///
/// Why every read goes through here: the checker panics on any other type, and a type a caller
/// expects to be `Set<T>` or `Generator<T>` can be an intersection a test narrowed it to, or the
/// `{}` of a result the libraries have no type for.
pub fn type_arguments(checker: &mut Checker, ty: P<Type>) -> &'static [P<Type>] {
    if ty.flags().intersects(TypeFlags::Object)
        && ty.object_flags().intersects(ObjectFlags::Reference)
    {
        checker.get_type_arguments_exported(ty)
    } else {
        &[]
    }
}
