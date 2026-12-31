//! A proved `private name!: T[]` or `UdonList<E>` field starts from an empty value, written into
//! the checked AST. The array has no zero value the field slot could stand in for, and the proof
//! (`definite_defaults` in frontend-support) shows that nothing observes the value.

use super::*;
use crate::definite_assignment::ClassIndexes;
use crate::definite_defaults::{ProvedArrayDefault, proved_array_default};
use typeudon_frontend_registration::top_level;

/// What the pass needs from the driver.
#[derive(Clone, Default)]
pub struct DefaultFacts {
    /// The entry method the host was asked to run, if one was selected.
    pub entry: Option<String>,
    /// The class that each `!` field's written type stands for, by where the field's name starts.
    pub field_classes:
        std::collections::HashMap<u32, crate::check::library_identity::DeclaredClass>,
}

/// One field to start from its empty value.
struct ArrayDefault<'a> {
    /// The class, by where it starts, and the field element in its body.
    class: u32,
    index: usize,
    kind: ProvedArrayDefault,
    /// The start of the `[]` or `new UdonList<E>()` the field starts from.
    start: u32,
    /// The list field's written type arguments, cloned from its annotation.
    type_arguments: Option<oxc_allocator::Box<'a, TSTypeParameterInstantiation<'a>>>,
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    facts: &DefaultFacts,
    bindings: &mut Bindings,
) -> Scoping {
    let defaults = record(allocator, program, checked, facts, bindings);
    if defaults.is_empty() {
        return scoping;
    }
    write(allocator, program, &defaults);
    // The `UdonList` references written above are new nodes.
    super::generator_loops::rebuilt(program)
}

/// Finds the proved fields and records what the lowering stores for each.
fn record<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    checked: &mut CheckedSource,
    facts: &DefaultFacts,
    bindings: &mut Bindings,
) -> std::vec::Vec<ArrayDefault<'a>> {
    let mut defaults = std::vec::Vec::new();
    // The shared synthetic-identity counter: the literals take identities past the program's
    // own spans.
    let mut next = checked.view_facts.next_synthetic;
    let indexes = ClassIndexes::default();
    for class in top_level::classes(program) {
        for (index, element) in class.body.body.iter().enumerate() {
            let ClassElement::PropertyDefinition(field) = element else {
                continue;
            };
            let Some(kind) = proved_array_default(
                &indexes,
                class,
                field,
                facts.entry.as_deref(),
                &facts.field_classes,
            ) else {
                continue;
            };
            let PropertyKey::StaticIdentifier(name) = &field.key else {
                continue;
            };
            let Some(&ty) = checked
                .object_facts
                .field_types
                .get(&SourceOffset(name.span.start))
            else {
                continue;
            };
            // A proved field whose empty value the lowering cannot store keeps its refusal; the
            // start value is written either way.
            let start = next;
            next += 1;
            match (kind, ty.payload) {
                (ProvedArrayDefault::Array, Some(crate::hir::PayloadKind::Array(element))) => {
                    bindings
                        .default_array_literals
                        .insert(SourceOffset(start), element);
                }
                (ProvedArrayDefault::List, Some(crate::hir::PayloadKind::List(kind))) => {
                    bindings
                        .default_list_constructions
                        .insert(SourceOffset(start), kind);
                }
                _ => {}
            }
            bindings
                .default_fields
                .insert(SourceOffset(name.span.start), ty);
            let type_arguments = match (&kind, &field.type_annotation) {
                (ProvedArrayDefault::List, Some(annotation)) => match &annotation.type_annotation {
                    TSType::TSTypeReference(reference) => reference
                        .type_arguments
                        .as_ref()
                        .map(|arguments| arguments.clone_in(allocator)),
                    _ => None,
                },
                _ => None,
            };
            defaults.push(ArrayDefault {
                class: class.span.start,
                index,
                kind,
                start,
                type_arguments,
            });
        }
    }
    checked.view_facts.next_synthetic = next;
    defaults
}

fn write<'a>(allocator: &'a Allocator, program: &mut Program<'a>, defaults: &[ArrayDefault<'a>]) {
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    for statement in &mut program.body {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let start = class.span.start;
        for default in defaults.iter().filter(|default| default.class == start) {
            let ClassElement::PropertyDefinition(field) = &mut class.body.body[default.index]
            else {
                unreachable!("a default is recorded for a field element")
            };
            let span = Span::new(default.start, default.start);
            field.definite = false;
            field.value = Some(match default.kind {
                ProvedArrayDefault::Array => {
                    Expression::new_array_expression(span, Vec::new_in(&builder), &builder)
                }
                ProvedArrayDefault::List => Expression::new_new_expression(
                    span,
                    Expression::new_identifier(span, "UdonList", &builder),
                    default
                        .type_arguments
                        .as_ref()
                        .map(|arguments| arguments.clone_in(allocator)),
                    Vec::new_in(&builder),
                    &builder,
                ),
            });
        }
    }
}
