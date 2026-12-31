//! Typed extern identities for the families the code generator builds from a runtime value kind.
//! The ABI string comes from `typeudon_externs::ExternId`; a name that is not a type the compiler
//! emits stops compilation here instead of producing a signature no catalog row describes.
use typeudon_externs::{Element, ExternId, Scalar, Ty};

fn ty(system_name: &str) -> Ty {
    Ty::from_system_name(system_name).expect("an emitted System type")
}

fn element(system_name: &str) -> Element {
    Element::from_name(system_name).expect("an emitted array element type")
}

/// `Convert.To{name}` of a boxed value: `name` is `Int32`, `String`, ...
pub(crate) fn unbox(system_name: &str) -> String {
    ExternId::convert(ty(system_name), Ty::Object).signature()
}

pub(crate) fn array_get(element_name: &str) -> String {
    ExternId::array_get(element(element_name)).signature()
}

pub(crate) fn array_set(element_name: &str) -> String {
    ExternId::array_set(element(element_name)).signature()
}

pub(crate) fn array_new(element_name: &str) -> String {
    ExternId::array_new(element(element_name)).signature()
}

/// `System{Left}.__op_{operator}__System{Left}_System{Right}__System{Result}`.
pub(crate) fn operator(operator: &str, left: &str, right: &str, result: &str) -> String {
    let scalar = |name| Scalar::from_name(name).expect("an emitted scalar type");
    ExternId::operator(operator, scalar(left), scalar(right), scalar(result)).signature()
}

pub(crate) fn math_unary(name: &str) -> String {
    ExternId::math_unary(name).signature()
}

/// A `String` member with no parameter: `ToLowerInvariant`.
pub(crate) fn string_transform(method: &str) -> String {
    ExternId::string_member(method, &[], Ty::String).signature()
}

/// A `String` member taking a `char[]`: `Trim`, `TrimStart`, `TrimEnd`.
pub(crate) fn string_trim(method: &str) -> String {
    let chars = Ty::Array(Element::Scalar(Scalar::Char));
    ExternId::string_member(method, &[chars], Ty::String).signature()
}
