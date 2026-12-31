//! Literal member names in the checked AST. A static member carries the actual property
//! text and its original span, even when that text cannot be printed as an identifier.
//! Restore quoted keys and bracket accesses before printing so the emitted TypeScript
//! still names the same properties.
use crate::check::{CheckedSource, SourceOffset, is_record_string_key};
use crate::hir::ShapeId;
use crate::integer_keys::is_numeric_text;
use oxc_allocator::{Allocator, GetAllocator};
use oxc_ast::ast::*;
use oxc_semantic::Scoping;
use oxc_traverse::{Traverse, TraverseCtx, traverse_mut};
use typeudon_frontend_registration::site::Site;
use typeudon_hir::constant::number_text;

/// The existing numeric key domain shared by classes and object literals.
fn key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StringLiteral(text) => text
            .value
            .as_str()
            .filter(|name| is_numeric_text(name))
            .map(str::to_owned),
        PropertyKey::NumericLiteral(number) => {
            Some(number_text(number.value)).filter(|name| is_numeric_text(name))
        }
        _ => None,
    }
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &CheckedSource,
) -> Scoping {
    traverse_mut(
        &mut IntegerKeys { checked },
        allocator,
        program,
        scoping,
        (),
    )
}

/// Writes the keys and accesses `normalize` renamed back as the string keys they were, which is
/// what a printed program needs. The spans stay, so `normalize` can rename them again.
pub fn restore<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
) -> Scoping {
    traverse_mut(&mut Restore, allocator, program, scoping, ())
}

struct Restore;

fn needs_quotes(name: &str) -> bool {
    // A private member is already represented by its private spelling here.
    is_record_string_key(name) && !oxc_syntax::identifier::is_identifier_name(name)
}

fn written_key<'a>(key: &PropertyKey<'a>, ctx: &TraverseCtx<'a, ()>) -> Option<PropertyKey<'a>> {
    let PropertyKey::StaticIdentifier(name) = key else {
        return None;
    };
    needs_quotes(name.name.as_str()).then(|| {
        PropertyKey::StringLiteral(oxc_allocator::Box::new_in(
            StringLiteral::new(name.span, name.name.as_str(), None, ctx),
            ctx,
        ))
    })
}

fn written_access<'a>(
    property: &IdentifierName<'a>,
    ctx: &TraverseCtx<'a, ()>,
) -> Option<Expression<'a>> {
    needs_quotes(property.name.as_str())
        .then(|| Expression::new_string_literal(property.span, property.name.as_str(), None, ctx))
}

impl<'a> Traverse<'a, ()> for Restore {
    fn enter_property_definition(
        &mut self,
        field: &mut PropertyDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let Some(key) = written_key(&field.key, ctx) {
            field.key = key;
        }
    }
    fn enter_object_property(
        &mut self,
        property: &mut ObjectProperty<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let Some(key) = written_key(&property.key, ctx) {
            property.key = key;
        }
    }
    fn enter_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Expression::StaticMemberExpression(access) = expression else {
            return;
        };
        let Some(key) = written_access(&access.property, ctx) else {
            return;
        };
        let (span, optional) = (access.span, access.optional);
        let object = std::mem::replace(
            &mut access.object,
            Expression::new_null_literal(oxc_span::SPAN, ctx),
        );
        *expression = Expression::new_computed_member_expression(span, object, key, optional, ctx);
    }
    fn enter_assignment_target(
        &mut self,
        target: &mut AssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let AssignmentTarget::StaticMemberExpression(access) = target else {
            return;
        };
        let Some(key) = written_access(&access.property, ctx) else {
            return;
        };
        let (span, optional) = (access.span, access.optional);
        let object = std::mem::replace(
            &mut access.object,
            Expression::new_null_literal(oxc_span::SPAN, ctx),
        );
        *target = AssignmentTarget::ComputedMemberExpression(oxc_allocator::Box::new_in(
            ComputedMemberExpression::new(span, object, key, optional, ctx),
            ctx,
        ));
    }
    fn enter_simple_assignment_target(
        &mut self,
        target: &mut SimpleAssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let SimpleAssignmentTarget::StaticMemberExpression(access) = target else {
            return;
        };
        let Some(key) = written_access(&access.property, ctx) else {
            return;
        };
        let (span, optional) = (access.span, access.optional);
        let object = std::mem::replace(
            &mut access.object,
            Expression::new_null_literal(oxc_span::SPAN, ctx),
        );
        *target = SimpleAssignmentTarget::ComputedMemberExpression(oxc_allocator::Box::new_in(
            ComputedMemberExpression::new(span, object, key, optional, ctx),
            ctx,
        ));
    }
}

struct IntegerKeys<'c> {
    checked: &'c CheckedSource,
}

fn name_key<'a>(key: &PropertyKey<'a>, ctx: &TraverseCtx<'a, ()>) -> Option<PropertyKey<'a>> {
    let name = key_name(key)?;
    Some(static_key(key, &name, ctx))
}

fn static_key<'a>(key: &PropertyKey<'a>, name: &str, ctx: &TraverseCtx<'a, ()>) -> PropertyKey<'a> {
    let text = ctx.allocator().alloc_str(name) as &str;
    PropertyKey::StaticIdentifier(oxc_allocator::Box::new_in(
        IdentifierName::new(oxc_span::GetSpan::span(key), text, ctx),
        ctx,
    ))
}

impl<'a> Traverse<'a, ()> for IntegerKeys<'_> {
    fn enter_property_definition(
        &mut self,
        field: &mut PropertyDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if field.computed {
            return;
        }
        if let Some(key) = name_key(&field.key, ctx) {
            field.key = key;
        } else if !field.r#static
            && let PropertyKey::StringLiteral(key) = &field.key
            && let Some(name) = key.value.as_str()
            && needs_quotes(name)
            && let oxc_traverse::Ancestor::ClassBody(class) = ctx.ancestor(1)
            && let Some(id) = class.id()
            && self
                .checked
                .object_facts
                .class_field_declaration(ShapeId(id.span.start), name)
                == Some(SourceOffset(key.span.start))
        {
            // A name in the receiver's layout can belong to an inherited declaration.
            // Only its own checked declaration supplies this field's identity.
            field.key = static_key(&field.key, name, ctx);
        }
    }
    fn enter_object_property(
        &mut self,
        property: &mut ObjectProperty<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if !property.computed
            && property.kind == PropertyKind::Init
            && !property.method
            && let Some(key) = name_key(&property.key, ctx)
        {
            property.key = key;
        }
    }
    fn enter_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Expression::ComputedMemberExpression(access) = expression else {
            return;
        };
        if access.optional
            || !self
                .checked
                .object_facts
                .integer_key_accesses
                .contains(&Site::of_oxc_span(oxc_span::GetSpan::span(
                    &access.expression,
                )))
        {
            return;
        }
        let (span, argument) = (access.span, oxc_span::GetSpan::span(&access.expression));
        let name = match &access.expression {
            Expression::StringLiteral(text) => text.value.as_str().unwrap_or_default().to_owned(),
            Expression::NumericLiteral(number) => number_text(number.value),
            _ => return,
        };
        let text = ctx.allocator().alloc_str(&name) as &str;
        let property = IdentifierName::new(argument, text, ctx);
        let object = std::mem::replace(
            &mut access.object,
            Expression::new_null_literal(oxc_span::SPAN, ctx),
        );
        *expression = Expression::new_static_member_expression(span, object, property, false, ctx);
    }
    fn enter_assignment_target(
        &mut self,
        target: &mut AssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let AssignmentTarget::ComputedMemberExpression(access) = target else {
            return;
        };
        let Some((name, argument)) = self.accessed(&access.expression, access.optional) else {
            return;
        };
        let text = ctx.allocator().alloc_str(&name) as &str;
        let property = IdentifierName::new(argument, text, ctx);
        let span = access.span;
        let object = std::mem::replace(
            &mut access.object,
            Expression::new_null_literal(oxc_span::SPAN, ctx),
        );
        *target = AssignmentTarget::StaticMemberExpression(oxc_allocator::Box::new_in(
            StaticMemberExpression::new(span, object, property, false, ctx),
            ctx,
        ));
    }
    fn enter_simple_assignment_target(
        &mut self,
        target: &mut SimpleAssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let SimpleAssignmentTarget::ComputedMemberExpression(access) = target else {
            return;
        };
        let Some((name, argument)) = self.accessed(&access.expression, access.optional) else {
            return;
        };
        let text = ctx.allocator().alloc_str(&name) as &str;
        let property = IdentifierName::new(argument, text, ctx);
        let span = access.span;
        let object = std::mem::replace(
            &mut access.object,
            Expression::new_null_literal(oxc_span::SPAN, ctx),
        );
        *target = SimpleAssignmentTarget::StaticMemberExpression(oxc_allocator::Box::new_in(
            StaticMemberExpression::new(span, object, property, false, ctx),
            ctx,
        ));
    }
}

impl IntegerKeys<'_> {
    /// The name and span of the key literal of an access the check recorded.
    fn accessed(&self, key: &Expression<'_>, optional: bool) -> Option<(String, oxc_span::Span)> {
        let span = oxc_span::GetSpan::span(key);
        if optional
            || !self
                .checked
                .object_facts
                .integer_key_accesses
                .contains(&Site::of_oxc_span(span))
        {
            return None;
        }
        let name = match key {
            Expression::StringLiteral(text) => text.value.as_str().unwrap_or_default().to_owned(),
            Expression::NumericLiteral(number) => number_text(number.value),
            _ => return None,
        };
        Some((name, span))
    }
}
