//! The definitions of this module that the shared checks also read; the rest is in the same module of
//! `typeudon-frontend-registration`.

use super::*;

/// A string key that the ordinary literal element-access normalization
/// can print as a record member without changing inherited/private syntax.
pub fn is_record_string_key(text: &str) -> bool {
    text != "__proto__" && !text.starts_with('#')
}

/// The field of the layout `shape` of `class` that the instance property `declaration` is.
pub fn source_field(
    project: &ProjectTypes,
    input: &SourceInventory,
    class: P<Node>,
    shape: ShapeId,
    declaration: P<Node>,
) -> Option<u32> {
    if declaration.modifier_flags().contains(ModifierFlags::Static)
        || !(declaration.kind() == Kind::PropertyDeclaration
            || crate::check::method_fields::is_slot(declaration)
            || declaration.kind() == Kind::Parameter)
    {
        return None;
    }
    let owner = project.member_shape(class, shape, declaration)?;
    input
        .fields
        .iter()
        .chain(&input.all_fields)
        .find(|(seed, _)| *seed == declaration)
        .map(|(_, field)| crate::check::shape_member(owner, *field))
}
