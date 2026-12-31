//! Writes each method field (`check::method_fields`) as the method it stands for, on the syntax
//! tree, before any pass or the lowering reads the class members.
//!
//! The method keeps the field name's offset as its identity and the arrow's parameters and body, so
//! the facts the type check recorded by offset still name them.
use crate::check::{CheckedSource, ReturnKind, SourceOffset, SourceSpan};
use oxc_allocator::{Allocator, CloneIn};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_span::{ContentEq, GetSpan, SourceType};
use std::collections::{HashMap, HashSet};
use typeudon_frontend_registration::site::{InstancePosition, Site};
use typeudon_frontend_registration::top_level;

/// Returns whether a field was rewritten.
pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> bool {
    if checked.project_calls.method_fields.is_empty() {
        return false;
    }
    let mut results = Results {
        allocator,
        wanted: checked
            .project_calls
            .method_field_results
            .values()
            .copied()
            .collect(),
        found: HashMap::new(),
    };
    results.visit_program(program);
    let mut pass = Methods {
        allocator,
        checked,
        results: results.found,
        changed: false,
    };
    pass.visit_program(program);
    pass.changed
}

/// Copies the result type nodes of the method fields, which an alias may declare elsewhere.
struct Results<'a> {
    allocator: &'a Allocator,
    wanted: HashSet<InstancePosition>,
    found: HashMap<InstancePosition, TSType<'a>>,
}

impl<'a> VisitMut<'a> for Results<'a> {
    fn visit_ts_type(&mut self, ty: &mut TSType<'a>) {
        let at = InstancePosition::from_oxc(ty.span().start);
        if self.wanted.contains(&at) {
            // The outer of two types that start together is visited first.
            self.found
                .entry(at)
                .or_insert_with(|| ty.clone_in_with_semantic_ids(self.allocator));
        }
        walk_mut::walk_ts_type(self, ty);
    }
}

/// Writes each assigned method (`check::method_fields::assigned`) as the field that holds its
/// function. The function keeps the method's span, so the facts recorded for it still name it.
pub fn slots<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> bool {
    if checked.project_calls.method_slots.is_empty() {
        return false;
    }
    let mut pass = Slots {
        allocator,
        checked,
        changed: false,
    };
    pass.visit_program(program);
    pass.changed
}

struct Slots<'a, 'c> {
    allocator: &'a Allocator,
    checked: &'c CheckedSource,
    changed: bool,
}

impl<'a> VisitMut<'a> for Slots<'a, '_> {
    fn visit_class_element(&mut self, element: &mut ClassElement<'a>) {
        if let ClassElement::MethodDefinition(method) = element
            && self
                .checked
                .project_calls
                .method_slots
                .contains(&InstancePosition::from_oxc(method.key.span().start))
        {
            let allocator = self.allocator;
            let builder = &AstBuilder::new(allocator);
            // Why an arrow: `this` in an instance method is the object that holds the slot.
            let function = arrow(builder, &method.value, allocator);
            *element = ClassElement::new_property_definition(
                method.span,
                PropertyDefinitionType::PropertyDefinition,
                oxc_allocator::Vec::new_in(builder),
                method.key.clone_in_with_semantic_ids(allocator),
                None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
                Some(function),
                false,
                method.r#static,
                false,
                false,
                method.r#override,
                false,
                false,
                method.accessibility,
                builder,
            );
            self.changed = true;
        }
        walk_mut::walk_class_element(self, element);
    }
}

/// Authenticate the retained initializer of an actual checked assigned
/// method using the same method-to-arrow conversion that created it.
/// The caller verifies the checked field identity and authored/current span.
pub fn slot_initializer_matches<'a>(
    allocator: &'a Allocator,
    source: &str,
    declaration: SourceSpan,
    origin: SourceSpan,
    actual: &Expression<'a>,
) -> bool {
    const PREFIX: &str = "class __RetainedSlot { ";
    if declaration.start >= declaration.end
        || origin.start < declaration.end
        || origin.start >= origin.end
        || origin
            .end
            .checked_sub(declaration.start)
            .is_none_or(|width| width > 65_536)
    {
        return false;
    }
    let Some(text) = source.get(declaration.start as usize..origin.end as usize) else {
        return false;
    };
    let wrapped = allocator.alloc_str(&format!("{PREFIX}{text} }}"));
    let parsed = oxc_parser::Parser::new(allocator, wrapped, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return false;
    }
    let [Statement::ClassDeclaration(class)] = parsed.program.body.as_slice() else {
        return false;
    };
    let [ClassElement::MethodDefinition(method)] = class.body.body.as_slice() else {
        return false;
    };
    let offset = PREFIX.len() as u32;
    if method.key.span().start != offset
        || method.key.span().end != offset + (declaration.end - declaration.start)
        || method.value.span.start != offset + (origin.start - declaration.start)
        || method.value.span.end != offset + (origin.end - declaration.start)
        || method.value.body.is_none()
    {
        return false;
    }
    actual.content_eq(&arrow(
        &AstBuilder::new(allocator),
        &method.value,
        allocator,
    ))
}

fn arrow<'a>(
    builder: &AstBuilder<'a>,
    function: &Function<'a>,
    allocator: &'a Allocator,
) -> Expression<'a> {
    Expression::new_arrow_function_expression(
        function.span,
        function.r#async,
        function
            .type_parameters
            .clone_in_with_semantic_ids(allocator),
        function.params.clone_in_with_semantic_ids(allocator),
        function.return_type.clone_in_with_semantic_ids(allocator),
        ArrowFunctionBody::FunctionBody(
            function
                .body
                .clone_in_with_semantic_ids(allocator)
                .expect("an assigned method has a body"),
        ),
        builder,
    )
}

struct Methods<'a, 'c> {
    allocator: &'a Allocator,
    checked: &'c CheckedSource,
    results: HashMap<InstancePosition, TSType<'a>>,
    changed: bool,
}

impl<'a> VisitMut<'a> for Methods<'a, '_> {
    fn visit_class_element(&mut self, element: &mut ClassElement<'a>) {
        if let Some(method) = self.method(element) {
            *element = method;
            self.changed = true;
        }
        walk_mut::walk_class_element(self, element);
    }
}

/// A field arrow lost its contextual type when it became a method.
/// Only the retained class copy can select a closed parameter domain.
pub(super) fn copied_method_parameters<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
    copies: &typeudon_frontend_support::generics::ProgramCopies,
    origins: &typeudon_frontend_support::generics::CopyOrigins,
) {
    if checked.locals.printable_parameters.is_empty() || copies.templates.is_empty() {
        return;
    }
    let builder = AstBuilder::new(allocator);
    for statement in &mut program.body {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let Some(copy) = copies.retained_class_copy(origins, class) else {
            continue;
        };
        for member in &mut class.body.body {
            let ClassElement::MethodDefinition(method) = member else {
                continue;
            };
            let owner = InstancePosition::from_oxc(method.key.span().start);
            if owner.instance != copy.instance
                || !checked.project_calls.method_fields.contains(&owner)
            {
                continue;
            }
            retain_parameters(
                checked,
                &mut method.value.params,
                owner.oxc_offset(),
                &builder,
                super::synthesized_functions::scope_free_annotation,
            );
        }
    }
}

/// Once the retained class has its actual scopes, a nominal parameter can
/// name a source root if that exact checked declaration is visible here.
pub(super) fn retain_nominal_parameters<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
    scoping: &oxc_semantic::Scoping,
    roots: &mut super::retained_source::RootTypes,
) -> bool {
    if checked.project_calls.method_fields.is_empty()
        || !checked
            .locals
            .printable_parameters
            .values()
            .any(|projection| {
                matches!(
                    projection,
                    crate::check::type_projection::PrintableType::RootClass(_)
                        | crate::check::type_projection::PrintableType::RootInterface(_)
                )
            })
    {
        return false;
    }
    struct Retain<'a, 'c> {
        allocator: &'a Allocator,
        checked: &'c CheckedSource,
        scoping: &'c oxc_semantic::Scoping,
        roots: &'c mut super::retained_source::RootTypes,
        changed: bool,
    }
    impl<'a> VisitMut<'a> for Retain<'a, '_> {
        fn visit_class_element(&mut self, element: &mut ClassElement<'a>) {
            if let ClassElement::MethodDefinition(method) = element {
                let owner = InstancePosition::from_oxc(method.key.span().start);
                if self.checked.project_calls.method_fields.contains(&owner)
                    && let Some(scope) = method.value.scope_id.get()
                {
                    let builder = AstBuilder::new(self.allocator);
                    self.changed |= retain_parameters(
                        self.checked,
                        &mut method.value.params,
                        owner.oxc_offset(),
                        &builder,
                        |projection, carrier, builder| {
                            self.roots.visible_nominal_annotation(
                                projection,
                                carrier,
                                self.scoping,
                                scope,
                                builder,
                            )
                        },
                    );
                }
            }
            walk_mut::walk_class_element(self, element);
        }
    }
    let mut pass = Retain {
        allocator,
        checked,
        scoping,
        roots,
        changed: false,
    };
    pass.visit_program(program);
    pass.changed
}

/// The arrow keeps its own initializer and explicit annotation. Omission
/// is a call contract, not a question mark on a defaulted declaration.
fn retain_parameters<'a>(
    checked: &CheckedSource,
    params: &mut FormalParameters<'a>,
    field: u32,
    builder: &AstBuilder<'a>,
    mut annotation: impl FnMut(
        &crate::check::type_projection::PrintableType,
        crate::hir::ValueType,
        &AstBuilder<'a>,
    ) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
) -> bool {
    let mut changed = false;
    let signature = checked
        .project_calls
        .method_signatures
        .get(&SourceOffset(field));
    for (index, parameter) in params.items.iter_mut().enumerate() {
        parameter.optional |= parameter.initializer.is_none()
            && checked
                .project_calls
                .method_field_optional_parameters
                .contains(&InstancePosition::from_oxc(parameter.span.start));
        if parameter.type_annotation.is_some() {
            continue;
        }
        let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
            continue;
        };
        let Some(carrier) = signature.and_then(|sig| sig.parameters.get(index)) else {
            continue;
        };
        if Site::of_oxc_binding(name).instance() == InstancePosition::from_oxc(field).instance
            && let Some(projection) = checked
                .locals
                .printable_parameters
                .get(&Site::of_oxc_binding(name))
            && let Some(printed) = annotation(projection, carrier.ty, builder)
        {
            parameter.type_annotation = Some(printed);
            changed = true;
        }
    }
    changed
}

impl<'a> Methods<'a, '_> {
    fn method(&self, element: &ClassElement<'a>) -> Option<ClassElement<'a>> {
        let ClassElement::PropertyDefinition(field) = element else {
            return None;
        };
        let identity = InstancePosition::from_oxc(field.key.span().start);
        if !self.checked.project_calls.method_fields.contains(&identity) {
            return None;
        }
        let Some(Expression::ArrowFunctionExpression(arrow)) = &field.value else {
            return None;
        };
        let allocator = self.allocator;
        let builder = &AstBuilder::new(allocator);
        let body = match &arrow.body {
            ArrowFunctionBody::FunctionBody(body) => body.clone_in_with_semantic_ids(allocator),
            body => {
                let value = body.to_expression().clone_in_with_semantic_ids(allocator);
                let span = value.span();
                // The value of a `void` method's expression body is discarded.
                let void = self
                    .checked
                    .project_calls
                    .method_signatures
                    .get(&SourceOffset(field.key.span().start))
                    .is_some_and(|signature| signature.return_kind == ReturnKind::Void);
                let statement = if void {
                    Statement::new_expression_statement(span, value, builder)
                } else {
                    Statement::new_return_statement(span, Some(value), builder)
                };
                FunctionBody::boxed(
                    span,
                    oxc_allocator::Vec::new_in(builder),
                    oxc_allocator::Vec::from_array_in([statement], builder),
                    builder,
                )
            }
        };
        let mut params = arrow.params.clone_in_with_semantic_ids(allocator);
        retain_parameters(
            self.checked,
            &mut params,
            field.key.span().start,
            builder,
            super::synthesized_functions::scope_free_annotation,
        );
        // The written type's result, a `this` there making each class's copy of the method
        // return its own class.
        let returns = self
            .checked
            .project_calls
            .method_field_results
            .get(&identity)
            .and_then(|at| self.results.get(at))
            .map(|result| {
                TSTypeAnnotation::boxed(
                    result.span(),
                    result.clone_in_with_semantic_ids(allocator),
                    builder,
                )
            });
        let function = Function::boxed(
            arrow.span,
            FunctionType::FunctionExpression,
            None::<BindingIdentifier<'a>>,
            false,
            false,
            false,
            None::<oxc_allocator::Box<'a, TSTypeParameterDeclaration<'a>>>,
            None::<oxc_allocator::Box<'a, TSThisParameter<'a>>>,
            params,
            returns,
            Some(body),
            builder,
        );
        Some(ClassElement::new_method_definition(
            field.span,
            MethodDefinitionType::MethodDefinition,
            oxc_allocator::Vec::new_in(builder),
            field.key.clone_in_with_semantic_ids(allocator),
            function,
            MethodDefinitionKind::Method,
            false,
            false,
            field.r#override,
            false,
            field.accessibility,
            builder,
        ))
    }
}
