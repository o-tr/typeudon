//! The owner slots and helper constructors for `@SubBehaviour` fields of helper classes on the
//! checked AST. The check planned the field paths and refusals; this pass writes the declarations
//! and records the facts the lowering reads for them.
use super::*;
use crate::check::{
    HostSymbol, MethodSignature, ParameterSignature, ReturnKind, SourceOffset,
    SubBehaviourHelperPlan, SubBehaviourHelpersPlan, SubBehaviourPartPlan,
    SubBehaviourStatementPlan,
};
use crate::hir::{FieldId, FunctionId, ShapeId};
use oxc_ast::builder::AstBuilder;
use oxc_span::SourceType;
use std::collections::HashMap;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::top_level;

struct ParsedHelper<'a> {
    ctor: Option<MethodDefinition<'a>>,
    annotations: std::vec::Vec<Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>>,
}

fn top_level_class_mut<'p, 'a>(
    program: &'p mut Program<'a>,
    class_id: u32,
) -> Option<&'p mut Class<'a>> {
    top_level::classes_mut(program).find(|class| {
        class
            .id
            .as_ref()
            .is_some_and(|id| id.span.start == class_id)
    })
}

fn forward_span(next: &mut u32, len: u32) -> Span {
    let span = Span::new(*next, *next + len.max(1));
    *next += len.max(1);
    span
}

fn statement_text(statement: &SubBehaviourStatementPlan) -> String {
    match statement {
        SubBehaviourStatementPlan::Own {
            field_name, param, ..
        } => format!(" this.{field_name} = {param};"),
        SubBehaviourStatementPlan::Nested {
            field_name,
            class_name,
            args,
            ..
        } => format!(
            " this.{field_name} = new {class_name}({});",
            args.join(", ")
        ),
    }
}

fn record_constructor_facts(
    helper: &SubBehaviourHelperPlan,
    ctor: &MethodDefinition<'_>,
    checked: &mut CheckedSource,
    ctor_starts: &HashMap<u32, u32>,
) -> anyhow::Result<()> {
    let body = ctor
        .value
        .body
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("generated helper constructor has no body"))?;
    if body.statements.len() != helper.statements.len() {
        return Err(anyhow::anyhow!(
            "generated helper constructor statement count mismatch"
        ));
    }
    let shape = ShapeId(helper.class_id);
    for (statement, planned) in body.statements.iter().zip(&helper.statements) {
        let Statement::ExpressionStatement(statement) = statement else {
            return Err(anyhow::anyhow!(
                "generated helper constructor statement is not an expression statement"
            ));
        };
        let Expression::AssignmentExpression(assignment) = &statement.expression else {
            return Err(anyhow::anyhow!(
                "generated helper constructor statement is not an assignment"
            ));
        };
        let AssignmentTarget::StaticMemberExpression(target) = &assignment.left else {
            return Err(anyhow::anyhow!(
                "generated helper constructor stores to a member"
            ));
        };
        let field_key = match planned {
            SubBehaviourStatementPlan::Own { field_key, .. }
            | SubBehaviourStatementPlan::Nested { field_key, .. } => *field_key,
        };
        checked.object_facts.object_field_references.insert(
            InstancePosition::from_oxc(target.property.span.start),
            ObjectFieldTarget {
                shape,
                field: field_key,
            },
        );
        if let SubBehaviourStatementPlan::Nested {
            target_class_id, ..
        } = planned
        {
            let Expression::NewExpression(new) = &assignment.right else {
                return Err(anyhow::anyhow!(
                    "generated helper constructor does not build the nested helper"
                ));
            };
            let target_shape = ShapeId(*target_class_id);
            checked
                .object_facts
                .object_new_shapes
                .insert(InstancePosition::from_oxc(new.span.start), target_shape);
            let target_ctor = *ctor_starts.get(target_class_id).ok_or_else(|| {
                anyhow::anyhow!("nested helper has no generated constructor identity")
            })?;
            checked.project_calls.constructor_calls.insert(
                typeudon_frontend_registration::site::Site::of_oxc_new(new),
                FunctionId(target_ctor),
            );
        }
    }
    Ok(())
}

fn parse_generated_classes<'a>(
    allocator: &'a Allocator,
    plan: &SubBehaviourHelpersPlan,
    base: u32,
) -> anyhow::Result<(
    std::vec::Vec<ParsedHelper<'a>>,
    std::vec::Vec<std::vec::Vec<PropertyDefinition<'a>>>,
    u32,
)> {
    let mut text = " ".repeat(base as usize);
    for helper in &plan.helpers {
        text.push_str("class __SBHelper { constructor(");
        for (index, param) in helper.params.iter().enumerate() {
            if index > 0 {
                text.push(',');
            }
            text.push_str(&param.name);
            text.push_str(": ");
            text.push_str(&param.ty);
        }
        text.push_str(") {");
        for statement in &helper.statements {
            text.push_str(&statement_text(statement));
        }
        text.push_str(" }");
        let mut annotations = 0usize;
        for part in &helper.parts {
            if let SubBehaviourPartPlan::Nested {
                class_name,
                annotated: false,
                ..
            } = part
            {
                text.push_str(&format!(
                    " private readonly __sb_ann_{annotations}: {class_name};"
                ));
                annotations += 1;
            }
        }
        text.push_str(" }\n");
    }
    for owner in &plan.owners {
        text.push_str("class __SBOwner {");
        for slot in &owner.slots {
            text.push_str(&format!(
                " @{} private readonly {}!: {};",
                plan.marker, slot.name, slot.ty
            ));
        }
        text.push_str(" }\n");
    }
    let text: &'a str = allocator.alloc_str(&text);
    let parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(anyhow::anyhow!(
            "invalid generated sub-behaviour helper: {}",
            typeudon_frontend_registration::location::diagnostic_messages(
                parsed.diagnostics.iter()
            )
        ));
    }
    let mut parsed_classes: std::vec::Vec<Class<'a>> = std::vec::Vec::new();
    for statement in parsed.program.body {
        if let Statement::ClassDeclaration(class) = statement {
            parsed_classes.push(class.unbox());
        }
    }
    if parsed_classes.len() != plan.helpers.len() + plan.owners.len() {
        return Err(anyhow::anyhow!(
            "generated sub-behaviour class count mismatch"
        ));
    }
    let base_next = base + u32::try_from(text.len().saturating_sub(base as usize)).unwrap_or(0) + 1;
    let mut parsed_classes = parsed_classes.into_iter();
    let mut parsed_helpers: std::vec::Vec<ParsedHelper<'a>> =
        std::vec::Vec::with_capacity(plan.helpers.len());
    for _ in &plan.helpers {
        let class = parsed_classes
            .next()
            .ok_or_else(|| anyhow::anyhow!("generated helper class missing"))?;
        let mut ctor = None;
        let mut annotations = std::vec::Vec::new();
        for element in class.body.unbox().body {
            match element {
                ClassElement::MethodDefinition(method) => {
                    let method = method.unbox();
                    if method.kind == MethodDefinitionKind::Constructor {
                        ctor = Some(method);
                    }
                }
                ClassElement::PropertyDefinition(field) => {
                    let mut field = field.unbox();
                    annotations.push(field.type_annotation.take());
                }
                _ => {}
            }
        }
        parsed_helpers.push(ParsedHelper {
            ctor: Some(
                ctor.ok_or_else(|| anyhow::anyhow!("generated helper constructor missing"))?,
            ),
            annotations,
        });
    }
    let mut parsed_owners: std::vec::Vec<std::vec::Vec<PropertyDefinition<'a>>> =
        std::vec::Vec::with_capacity(plan.owners.len());
    for _ in &plan.owners {
        let class = parsed_classes
            .next()
            .ok_or_else(|| anyhow::anyhow!("generated owner class missing"))?;
        let mut fields = std::vec::Vec::new();
        for element in class.body.unbox().body {
            if let ClassElement::PropertyDefinition(field) = element {
                fields.push(field.unbox());
            }
        }
        parsed_owners.push(fields);
    }
    Ok((parsed_helpers, parsed_owners, base_next))
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
) -> anyhow::Result<(Scoping, bool)> {
    let Some(plan) = checked.sub_behaviour_helpers.clone() else {
        return Ok((scoping, false));
    };
    if plan.helpers.is_empty() && plan.owners.is_empty() {
        return Ok((scoping, false));
    }
    let base = checked.view_facts.next_synthetic;
    let (mut parsed_helpers, parsed_owners, base_next) =
        parse_generated_classes(allocator, &plan, base)?;
    let builder = AstBuilder::new(allocator);
    // The constructor each generated construction names, including the ones already written.
    let mut ctor_starts: HashMap<u32, u32> = HashMap::default();
    for (helper, parsed) in plan.helpers.iter().zip(&parsed_helpers) {
        let start = helper.constructor_start.unwrap_or_else(|| {
            parsed
                .ctor
                .as_ref()
                .expect("generated helper constructor missing")
                .span
                .start
        });
        ctor_starts.insert(helper.class_id, start);
    }
    for (helper, _parsed) in plan.helpers.iter().zip(&parsed_helpers) {
        let start = ctor_starts[&helper.class_id];
        checked.project_calls.constructor_signatures.insert(
            SourceOffset(start),
            MethodSignature {
                parameters: helper
                    .params
                    .iter()
                    .map(|param| ParameterSignature {
                        ty: param.handle_type,
                        stable_reference: false,
                        never: false,
                    })
                    .collect(),
                return_kind: ReturnKind::Void,
                never: false,
            },
        );
    }
    let mut next = base_next;
    for (index, helper) in plan.helpers.iter().enumerate() {
        {
            let ctor = parsed_helpers[index]
                .ctor
                .as_ref()
                .expect("generated helper constructor missing");
            record_constructor_facts(helper, ctor, checked, &ctor_starts)?;
        }
        let class = top_level_class_mut(program, helper.class_id)
            .ok_or_else(|| anyhow::anyhow!("helper class missing"))?;
        let parsed = &mut parsed_helpers[index];
        let mut annotations = std::mem::take(&mut parsed.annotations).into_iter();
        let mut part_map: HashMap<u32, &SubBehaviourPartPlan> = HashMap::default();
        for part in &helper.parts {
            let field_key = match part {
                SubBehaviourPartPlan::Own { field_key }
                | SubBehaviourPartPlan::Nested { field_key, .. } => *field_key,
            };
            part_map.insert(field_key, part);
        }
        for member in &mut class.body.body {
            let ClassElement::PropertyDefinition(field) = member else {
                continue;
            };
            let PropertyKey::StaticIdentifier(name) = &field.key else {
                continue;
            };
            let Some(part) = part_map.get(&name.span.start) else {
                continue;
            };
            field.value = None;
            match part {
                SubBehaviourPartPlan::Own { .. } => {
                    field.decorators = oxc_allocator::Vec::new_in(&allocator);
                }
                SubBehaviourPartPlan::Nested {
                    annotated: false, ..
                } => {
                    field.type_annotation = annotations.next().flatten();
                }
                SubBehaviourPartPlan::Nested {
                    annotated: true, ..
                } => {}
            }
        }
        let parsed_ctor = parsed
            .ctor
            .take()
            .ok_or_else(|| anyhow::anyhow!("generated helper constructor missing"))?;
        if let Some(existing_start) = helper.constructor_start {
            let mut function = parsed_ctor.value.unbox();
            let generated_body = function.body.take();
            let generated_params = function.params;
            let existing = class
                .body
                .body
                .iter_mut()
                .find_map(|member| match member {
                    ClassElement::MethodDefinition(method)
                        if method.kind == MethodDefinitionKind::Constructor
                            && method.span.start == existing_start =>
                    {
                        Some(method)
                    }
                    _ => None,
                })
                .ok_or_else(|| anyhow::anyhow!("helper constructor missing"))?;
            existing.value.params = generated_params;
            if let (Some(body), Some(generated)) = (existing.value.body.as_mut(), generated_body) {
                let generated = generated.unbox();
                let old =
                    std::mem::replace(&mut body.statements, oxc_allocator::Vec::new_in(&allocator));
                let mut combined = oxc_allocator::Vec::new_in(&allocator);
                combined.extend(generated.statements);
                combined.extend(old);
                body.statements = combined;
            }
        } else {
            let old =
                std::mem::replace(&mut class.body.body, oxc_allocator::Vec::new_in(&allocator));
            class
                .body
                .body
                .push(ClassElement::MethodDefinition(oxc_allocator::Box::new_in(
                    parsed_ctor,
                    &allocator,
                )));
            class.body.body.extend(old);
        }
    }
    for (owner, mut parsed_fields) in plan.owners.iter().zip(parsed_owners) {
        let mut slot_keys: std::vec::Vec<u32> = std::vec::Vec::new();
        for field in &mut parsed_fields {
            let PropertyKey::StaticIdentifier(name) = &field.key else {
                return Err(anyhow::anyhow!("generated slot field has no name"));
            };
            slot_keys.push(name.span.start);
            if let Some(decorator) = field.decorators.first()
                && let Expression::Identifier(id) = &decorator.expression
            {
                checked.references.host_references.insert(
                    typeudon_frontend_registration::site::Site::of_oxc_ident(id),
                    HostSymbol::SubBehaviour,
                );
            }
        }
        for (slot, key) in owner.slots.iter().zip(&slot_keys) {
            checked
                .object_facts
                .field_types
                .insert(SourceOffset(*key), slot.handle_type);
        }
        checked.sub_behaviour_slots.insert(
            SourceOffset(owner.site_field_key),
            slot_keys.iter().copied().map(SourceOffset).collect(),
        );
        let class = top_level_class_mut(program, owner.owner_class_id)
            .ok_or_else(|| anyhow::anyhow!("owner class missing"))?;
        let old = std::mem::replace(&mut class.body.body, oxc_allocator::Vec::new_in(&allocator));
        let mut new_body = oxc_allocator::Vec::new_in(&allocator);
        let mut fields = parsed_fields.into_iter();
        let target_ctor = *ctor_starts.get(&owner.target_class_id).ok_or_else(|| {
            anyhow::anyhow!("owner site builds a helper without a generated constructor")
        })?;
        for mut element in old {
            let is_site = matches!(&element,
                ClassElement::PropertyDefinition(field)
                    if matches!(&field.key, PropertyKey::StaticIdentifier(name)
                        if name.span.start == owner.site_field_key));
            if is_site {
                for field in fields.by_ref() {
                    new_body.push(ClassElement::PropertyDefinition(
                        oxc_allocator::Box::new_in(field, &allocator),
                    ));
                }
                let ClassElement::PropertyDefinition(field) = &mut element else {
                    unreachable!("the site is a property")
                };
                let Some(Expression::NewExpression(new)) = field.value.as_mut() else {
                    return Err(anyhow::anyhow!("owner site does not build the helper"));
                };
                let new_span = new.span;
                let mut arguments = oxc_allocator::Vec::new_in(&builder);
                for (slot, key) in owner.slots.iter().zip(&slot_keys) {
                    let member_span = forward_span(&mut next, 2);
                    let property_span =
                        forward_span(&mut next, u32::try_from(slot.name.len()).unwrap_or(1));
                    let this = Expression::new_this_expression(member_span, &builder);
                    let property = IdentifierName::new(
                        property_span,
                        allocator.alloc_str(&slot.name) as &str,
                        &builder,
                    );
                    let member = Expression::new_static_member_expression(
                        member_span,
                        this,
                        property,
                        false,
                        &builder,
                    );
                    checked.references.field_references.insert(
                        typeudon_frontend_registration::site::Site::synthetic(
                            member_span.start,
                            member_span.end,
                        ),
                        FieldId(*key),
                    );
                    arguments.push(Argument::from(member));
                }
                new.arguments = arguments;
                checked.object_facts.object_new_shapes.insert(
                    InstancePosition::from_oxc(new_span.start),
                    ShapeId(owner.target_class_id),
                );
                checked.project_calls.constructor_calls.insert(
                    typeudon_frontend_registration::site::Site::of_oxc_new_span(new_span),
                    FunctionId(target_ctor),
                );
            }
            new_body.push(element);
        }
        class.body.body = new_body;
    }
    checked.view_facts.next_synthetic = next;
    Ok((
        checked
            .argument_literals
            .rebuild_semantic(allocator, program)?,
        true,
    ))
}
