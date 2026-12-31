//! Whether a value of a checker type may be `null`, be `undefined`, or neither, before
//! lowering. Beside [`super::declared_types`], which says which type to ask about. After
//! lowering the analysis of the typed IR answers for each read.

use super::*;

/// The types that say nothing of the value: it may be `null`, `undefined` or neither. A type
/// parameter is one whatever its constraint; a caller that can use the constraint asks about it.
/// The `this` type is not: see `may_be`.
const OPEN: TypeFlags = TypeFlags::AnyOrUnknown.union(TypeFlags::InstantiableNonPrimitive);

pub fn may_be_null(ty: P<Type>) -> bool {
    may_be(ty, OPEN.union(TypeFlags::Null))
}

/// `void` counts: it is what a function that returns nothing answers.
pub fn may_be_undefined(ty: P<Type>) -> bool {
    may_be(ty, OPEN.union(TypeFlags::Undefined).union(TypeFlags::Void))
}

/// Whether a value of the written type `ty` says that it may be `undefined`, taken at its
/// constraint. `unknown` says nothing: it is what an element moved within an `unknown[]` has, and
/// storage decides it.
pub(super) fn says_undefined(checker: &mut Checker, ty: P<Type>) -> bool {
    if ty.flags() == TypeFlags::Unknown {
        return false;
    }
    let constraint = checker.get_base_constraint_of_type(ty).unwrap_or(ty);
    may_be_undefined(constraint)
}

pub(super) fn may_be_absent(ty: P<Type>) -> bool {
    may_be_null(ty) || may_be_undefined(ty)
}

/// A union may be what any member may be; a value of an intersection has to be of every member.
fn may_be(ty: P<Type>, admitting: TypeFlags) -> bool {
    if ty.flags().intersects(TypeFlags::Union) {
        ty.types().iter().any(|member| may_be(*member, admitting))
    } else if ty.flags().intersects(TypeFlags::Intersection) {
        ty.types().iter().all(|member| may_be(*member, admitting))
    } else if ty.flags().intersects(TypeFlags::TypeParameter)
        && ty.as_type_parameter().is_this_type()
    {
        // `this` is a type parameter to the checker, but the value is the receiver.
        false
    } else {
        ty.flags().intersects(admitting)
    }
}

/// Whether `ty` names `undefined`: it is that type, or a union with it as a member. Unlike
/// [`may_be_undefined`], `any`, `unknown`, `void` and type parameters do not name it.
pub fn states_undefined(ty: P<Type>) -> bool {
    declared_types::members(&ty)
        .iter()
        .copied()
        .any(is_undefined)
}

/// Whether `ty` is the type `null` itself, not a union that holds it.
pub fn is_null(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Null
}

/// Whether `ty` is the type `undefined` itself.
pub fn is_undefined(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Undefined
}

/// Whether `ty` is the type `null` or the type `undefined`: the member of a union that a caller
/// leaves out to take the rest.
pub fn is_nullish(ty: P<Type>) -> bool {
    is_null(ty) || is_undefined(ty)
}

/// Whether a value of the type `ty`, one member of a union, can only be absent: `null`,
/// `undefined` or `void`, which is `undefined` at run time.
pub(super) fn is_absent(ty: P<Type>) -> bool {
    is_null(ty) || declares_no_value(ty)
}

/// The members of `ty` other than the type `undefined`.
pub fn beside_undefined(ty: P<Type>) -> Vec<P<Type>> {
    declared_types::members(&ty)
        .iter()
        .copied()
        .filter(|member| !is_undefined(*member))
        .collect()
}

/// The members of `ty` other than `null` and `undefined`.
pub(super) fn beside_nullish(ty: P<Type>) -> Vec<P<Type>> {
    declared_types::members(&ty)
        .iter()
        .copied()
        .filter(|member| !is_nullish(*member))
        .collect()
}

/// Whether every member of `ty` is `void`, `undefined` or `never`, so that there is no value to
/// read. Why apart from [`may_be_undefined`]: a `() => void` function may return a value, which
/// no reader of a `void` result takes.
pub fn declares_no_value(ty: P<Type>) -> bool {
    declared_types::members(&ty).iter().all(|member| {
        member
            .flags()
            .intersects(TypeFlags::Void | TypeFlags::Undefined | TypeFlags::Never)
    })
}
