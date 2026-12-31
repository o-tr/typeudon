//! The shared ordinary mutable-binding storage declaration. A cell type
//! describes its field; every allocation supplies the location of one binding.
use oxc_ast::ast::*;
use oxc_ast::builder::AstBuilder;
use oxc_span::Span;
use oxc_syntax::operator::AssignmentOperator;

pub const SLOT: &str = "v";

#[derive(Clone, Copy)]
pub struct CellSites {
    pub class: Span,
    pub field: Span,
    pub constructor: Span,
    pub argument: Span,
    pub write: Span,
    pub value: Span,
}

pub fn declaration<'a>(
    builder: &AstBuilder<'a>,
    name: &'a str,
    sites: CellSites,
    field_annotation: Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    parameter_annotation: Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
) -> Statement<'a> {
    let CellSites {
        class,
        field,
        constructor,
        argument,
        write,
        value,
    } = sites;
    let property = ClassElement::new_property_definition(
        field,
        PropertyDefinitionType::PropertyDefinition,
        [],
        PropertyKey::new_static_identifier(field, SLOT, builder),
        field_annotation,
        None,
        false,
        false,
        false,
        false,
        false,
        false,
        false,
        None,
        builder,
    );
    let param = FormalParameter::new(
        argument,
        [],
        BindingPattern::new_binding_identifier(argument, "value", builder),
        parameter_annotation,
        None,
        false,
        None,
        false,
        false,
        builder,
    );
    let params = FormalParameters::boxed(
        argument,
        FormalParameterKind::FormalParameter,
        [param],
        None,
        builder,
    );
    let store = this_field_store(
        builder,
        value,
        write,
        SLOT,
        Expression::new_identifier(value, "value", builder),
    );
    let body = FunctionBody::boxed(Span::new(write.start, value.end), [], [store], builder);
    let method_span = Span::new(constructor.start, value.end);
    let function = Function::boxed(
        method_span,
        FunctionType::FunctionExpression,
        None,
        false,
        false,
        false,
        None,
        None,
        params,
        None,
        Some(body),
        builder,
    );
    let init = ClassElement::new_method_definition(
        method_span,
        MethodDefinitionType::MethodDefinition,
        [],
        PropertyKey::new_static_identifier(constructor, "constructor", builder),
        function,
        MethodDefinitionKind::Constructor,
        false,
        false,
        false,
        false,
        None,
        builder,
    );
    Statement::new_class_declaration(
        Span::new(class.start, value.end),
        ClassType::ClassDeclaration,
        [],
        Some(BindingIdentifier::new(class, name, builder)),
        None,
        None,
        [],
        ClassBody::boxed(Span::new(field.start, value.end), [property, init], builder),
        false,
        false,
        builder,
    )
}

pub fn this_field_store<'a>(
    builder: &AstBuilder<'a>,
    span: Span,
    field_span: Span,
    name: &'a str,
    value: Expression<'a>,
) -> Statement<'a> {
    let target = AssignmentTarget::new_static_member_expression(
        field_span,
        Expression::new_this_expression(field_span, builder),
        IdentifierName::new(field_span, name, builder),
        false,
        builder,
    );
    let assignment = Expression::new_assignment_expression(
        span,
        AssignmentOperator::Assign,
        target,
        value,
        builder,
    );
    Statement::new_expression_statement(span, assignment, builder)
}
