//! The `private name!: T[]` and list fields that start from an empty value.

use crate::check::library_identity::DeclaredClass;
use crate::definite_assignment::{ClassIndexes, proven_field};
use oxc_ast::ast::*;
use oxc_span::GetSpan;
use std::collections::HashMap;

/// The class the field's written type stands for, by the checker.
fn field_class<'c>(
    field: &PropertyDefinition<'_>,
    field_classes: &'c HashMap<u32, DeclaredClass>,
) -> Option<&'c DeclaredClass> {
    // An instance copy of a class keeps the offsets of the authored field.
    field_classes.get(&typeudon_frontend_registration::site::text_offset(
        field.key.span().start,
    ))
}

/// Whether a `private name!: T[]` field (written `Array`, or `UdonList<E>` written with its
/// type argument) is proved assigned before it is read, and so starts as an empty value.
///
/// The field representation has no unassigned state and an array has no zero value to stand in for
/// it. Where `definite_assignment` proves that no read can see the field unassigned, the initial
/// value is never observed, so the field may start as `[]` (or `new UdonList<E>()`): Node and the
/// compiled program behave the same. Why only `private` and only a written `T[]` or list (not a type alias of it): another
/// class can read a `protected` field, which the proof (one class) does not see, and an alias or a
/// tuple has no empty literal that is known to fit. The list is the stub's class by
/// identity: a project class of the same name has no empty value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProvedArrayDefault {
    Array,
    List,
}

/// See `ProvedArrayDefault`.
pub fn proved_array_default<'b, 'a>(
    indexes: &ClassIndexes<'b, 'a>,
    class: &'b Class<'a>,
    field: &PropertyDefinition<'a>,
    entry: Option<&str>,
    field_classes: &HashMap<u32, DeclaredClass>,
) -> Option<ProvedArrayDefault> {
    let annotation = field.type_annotation.as_ref()?;
    if !field.definite
        || field.value.is_some()
        || field.declare
        || field.r#override
        || field.readonly
        || !proven_field(indexes, class, field, entry)
    {
        return None;
    }
    if matches!(annotation.type_annotation, TSType::TSArrayType(_)) {
        Some(ProvedArrayDefault::Array)
    } else if matches!(field_class(field, field_classes), Some(DeclaredClass::Library { name, aliased: false }) if name == "UdonList")
    {
        Some(ProvedArrayDefault::List)
    } else {
        None
    }
}
