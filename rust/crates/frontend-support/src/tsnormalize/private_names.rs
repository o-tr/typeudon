//! `#name` members as the ordinary `private` members they stand for.
//!
//! TypeScript has already checked the original source, where a `#name` is reachable only inside
//! its class body, so every access is already known to be legal. Renaming keeps the span, which is
//! what the facts of the check are keyed by, and keeps the leading `#` in the name: no identifier
//! can start with one, so the new name cannot collide with a member the source declares.
//!
//! The members are marked `private` by a second step (`mark_private`) that runs after the
//! normalized TypeScript is printed: `private #name` is not valid TypeScript, and that text has to
//! stay comparable with the original in Node.
use oxc_allocator::{Allocator, CloneIn, GetAllocator, Vec as ArenaVec};
use oxc_ast::ast::*;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{Visit, VisitMut, walk_mut};
use oxc_semantic::{Scoping, SemanticBuilder};
use oxc_span::{SPAN, Span};
use oxc_syntax::operator::AssignmentOperator;
use oxc_traverse::{Traverse, TraverseCtx, traverse_mut};
use std::collections::HashMap;
use typeudon_frontend_registration::check::CheckedSource;
use typeudon_frontend_registration::static_receivers::{
    DirectLifts, PrivateLexical, PrivateNameRole, plan_private_homes,
};
use typeudon_frontend_registration::top_level;

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
) -> Scoping {
    checked.private_lexical = PrivateLexical::default();
    // Only actual native names require the private class-table receipt. The
    // ordinary name-only path needs no full semantic node store.
    struct NativeNames(bool);
    impl<'a> Visit<'a> for NativeNames {
        fn visit_private_identifier(&mut self, _: &PrivateIdentifier<'a>) {
            self.0 = true;
        }
    }
    let mut found = NativeNames(false);
    found.visit_program(program);
    if !found.0 {
        return scoping;
    }
    drop(scoping);
    let semantic = SemanticBuilder::new()
        .with_class_table(true)
        .with_build_nodes(true)
        .build(program)
        .semantic;
    checked.private_lexical = PrivateLexical::capture(&semantic);
    let scoping = semantic.into_scoping();
    traverse_mut(
        &mut PrivateNames {
            receipt: &mut checked.private_lexical,
        },
        allocator,
        program,
        scoping,
        (),
    )
}

struct PrivateNames<'r> {
    receipt: &'r mut PrivateLexical,
}

fn public_name<'a>(
    name: &PrivateIdentifier<'a>,
    role: PrivateNameRole,
    receipt: &mut PrivateLexical,
    ctx: &TraverseCtx<'a, ()>,
) -> IdentifierName<'a> {
    let text = ctx
        .allocator()
        .alloc_str(&crate::renamed_private_name(&name.name)) as &str;
    receipt.record_renamed(name, text, role);
    IdentifierName::new(name.span, text, ctx)
}

impl<'a> Traverse<'a, ()> for PrivateNames<'_> {
    fn enter_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Expression::PrivateFieldExpression(field) = expression else {
            return;
        };
        let property = public_name(&field.field, PrivateNameRole::Access, self.receipt, ctx);
        let (span, optional) = (field.span, field.optional);
        let Expression::PrivateFieldExpression(field) =
            std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx))
        else {
            unreachable!()
        };
        let object = field.unbox().object;
        *expression =
            Expression::new_static_member_expression(span, object, property, optional, ctx);
    }
    fn enter_property_definition(
        &mut self,
        field: &mut PropertyDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let PropertyKey::PrivateIdentifier(name) = &field.key {
            field.key = PropertyKey::StaticIdentifier(oxc_allocator::Box::new_in(
                public_name(name, PrivateNameRole::Key, self.receipt, ctx),
                ctx,
            ));
        }
    }
    fn enter_method_definition(
        &mut self,
        method: &mut MethodDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let PropertyKey::PrivateIdentifier(name) = &method.key {
            method.key = PropertyKey::StaticIdentifier(oxc_allocator::Box::new_in(
                public_name(name, PrivateNameRole::Key, self.receipt, ctx),
                ctx,
            ));
        }
    }
    fn enter_assignment_target(
        &mut self,
        target: &mut AssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let AssignmentTarget::PrivateFieldExpression(field) = target else {
            return;
        };
        let property = public_name(&field.field, PrivateNameRole::Access, self.receipt, ctx);
        let (span, optional) = (field.span, field.optional);
        let object = std::mem::replace(&mut field.object, Expression::new_null_literal(SPAN, ctx));
        *target = AssignmentTarget::StaticMemberExpression(oxc_allocator::Box::new_in(
            StaticMemberExpression::new(span, object, property, optional, ctx),
            ctx,
        ));
    }
    fn enter_simple_assignment_target(
        &mut self,
        target: &mut SimpleAssignmentTarget<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let SimpleAssignmentTarget::PrivateFieldExpression(field) = target else {
            return;
        };
        let property = public_name(&field.field, PrivateNameRole::Access, self.receipt, ctx);
        let (span, optional) = (field.span, field.optional);
        let object = std::mem::replace(&mut field.object, Expression::new_null_literal(SPAN, ctx));
        *target = SimpleAssignmentTarget::StaticMemberExpression(oxc_allocator::Box::new_in(
            StaticMemberExpression::new(span, object, property, optional, ctx),
            ctx,
        ));
    }
}

/// The executable reference must not carry a private name outside the
/// lexical class that issued it. Reverse only the actual conversion receipts
/// on a validation clone; neither HIR nor the emitted text is changed. The
/// semantic class table remains the authority for lexical private resolution.
pub fn verify_moved(
    program: &Program<'_>,
    receipt: &PrivateLexical,
    direct: &DirectLifts,
) -> anyhow::Result<()> {
    if !direct.has_private() {
        return Ok(());
    }
    let allocator = Allocator::default();
    let copy = private_validation_copy(&allocator, program, receipt, direct)?;
    let semantic = SemanticBuilder::new()
        .with_class_table(true)
        .with_build_nodes(true)
        .build(&copy)
        .semantic;
    direct.verify_private(&semantic)
}

fn private_validation_copy<'a>(
    allocator: &'a Allocator,
    program: &Program<'_>,
    receipt: &PrivateLexical,
    direct: &DirectLifts,
) -> anyhow::Result<Program<'a>> {
    let mut copy = program.clone_in(allocator);
    let mut pass = PrintablePrivate {
        allocator,
        receipt,
        direct,
        lost: None,
    };
    pass.visit_program(&mut copy);
    if let Some(span) = pass.lost {
        return Err(DirectLifts::lost_private(span));
    }
    Ok(copy)
}

/// A final printable projection may place an actual direct-lift function
/// expression back in its authenticated lexical home. Creation does not
/// evaluate its body or read the class's fields. The same nonexported module
/// name remains the callee, and the direct-call graph proves it cannot be
/// reached before this first static block runs. No class property/getter or
/// receiver substitution is written.
pub fn materialize_homes<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    receipt: &PrivateLexical,
    direct: &DirectLifts,
) -> anyhow::Result<()> {
    if !direct.has_private() {
        return Ok(());
    }
    let validation = Allocator::default();
    let copy = private_validation_copy(&validation, program, receipt, direct)?;
    let semantic = SemanticBuilder::new()
        .with_class_table(true)
        .with_build_nodes(true)
        .build(&copy)
        .semantic;
    let moves = plan_private_homes(&copy, &semantic, direct)?;
    if moves.is_empty() {
        return Ok(());
    }
    // The plan came from the inverse clone. Its statement indices and exact
    // declaration identities must still match this same original printable tree.
    for planned in &moves {
        let Some(Statement::FunctionDeclaration(function)) =
            program.body.get(planned.function_index)
        else {
            return Err(DirectLifts::lost_private(Span::new(
                planned.function_start,
                planned.function_start,
            )));
        };
        if function
            .id
            .as_ref()
            .is_none_or(|id| id.span.start != planned.function_start)
            || program
                .body
                .get(planned.class_index)
                .and_then(top_level::declared_class)
                .is_none_or(|class| class.span != planned.class_span)
        {
            return Err(DirectLifts::lost_private(Span::new(
                planned.function_start,
                planned.function_start,
            )));
        }
    }
    let builder = AstBuilder::new(allocator);
    let mut blocks: HashMap<usize, ArenaVec<'a, Statement<'a>>> = HashMap::new();
    for planned in moves {
        let statement = &mut program.body[planned.function_index];
        let assignment = materialize_function(statement, &builder);
        blocks
            .entry(planned.class_index)
            .or_insert_with(|| ArenaVec::new_in(&builder))
            .push(assignment);
    }
    for (index, body) in blocks {
        let class =
            top_level::declared_class_mut(&mut program.body[index]).expect("checked module class");
        class
            .body
            .body
            .insert(0, ClassElement::new_static_block(SPAN, body, &builder));
    }
    Ok(())
}

fn materialize_function<'a>(
    statement: &mut Statement<'a>,
    builder: &AstBuilder<'a>,
) -> Statement<'a> {
    let Statement::FunctionDeclaration(mut function) =
        std::mem::replace(statement, Statement::new_empty_statement(SPAN, builder))
    else {
        unreachable!("checked direct module function")
    };
    let id = function.id.take().expect("checked direct function name");
    let name = id.name;
    let span = function.span;
    function.r#type = FunctionType::FunctionExpression;
    // An anonymous function assignment keeps recursion through the same
    // module binding; it does not create a second named-function scope.
    let binding = VariableDeclarator::new(
        span,
        BindingPattern::new_binding_identifier(id.span, name, builder),
        None,
        None,
        false,
        builder,
    );
    *statement = Statement::new_variable_declaration(
        span,
        VariableDeclarationKind::Let,
        ArenaVec::from_array_in([binding], builder),
        false,
        builder,
    );
    let expression = Expression::new_assignment_expression(
        SPAN,
        AssignmentOperator::Assign,
        AssignmentTarget::new_assignment_target_identifier(SPAN, name, builder),
        Expression::FunctionExpression(function),
        builder,
    );
    Statement::new_expression_statement(SPAN, expression, builder)
}

struct PrintablePrivate<'a, 'r> {
    allocator: &'a Allocator,
    receipt: &'r PrivateLexical,
    direct: &'r DirectLifts,
    lost: Option<oxc_span::Span>,
}

impl<'a> PrintablePrivate<'a, '_> {
    fn original(
        &self,
        name: &IdentifierName<'_>,
        role: PrivateNameRole,
    ) -> Option<PrivateIdentifier<'a>> {
        let original = self.receipt.original(name.span, name.name.as_str(), role)?;
        let original: &'a str = self.allocator.alloc_str(original);
        Some(PrivateIdentifier::new(
            name.span,
            original,
            &AstBuilder::new(self.allocator),
        ))
    }

    fn key(&self, key: &mut PropertyKey<'a>) {
        if let PropertyKey::StaticIdentifier(name) = key
            && let Some(private) = self.original(name, PrivateNameRole::Key)
        {
            *key = PropertyKey::PrivateIdentifier(oxc_allocator::Box::new_in(
                private,
                &self.allocator,
            ));
        }
    }

    fn access(&self, field: &mut StaticMemberExpression<'a>) -> Option<PrivateFieldExpression<'a>> {
        let name = self.original(&field.property, PrivateNameRole::Access)?;
        let builder = AstBuilder::new(self.allocator);
        let object = std::mem::replace(
            &mut field.object,
            Expression::new_null_literal(SPAN, &builder),
        );
        Some(PrivateFieldExpression::new(
            field.span,
            object,
            name,
            field.optional,
            &builder,
        ))
    }
}

impl<'a> VisitMut<'a> for PrintablePrivate<'a, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Expression::StaticMemberExpression(field) = expression
            && let Some(private) = self.access(field)
        {
            *expression = Expression::PrivateFieldExpression(oxc_allocator::Box::new_in(
                private,
                &self.allocator,
            ));
        }
        walk_mut::walk_expression(self, expression);
    }

    fn visit_property_definition(&mut self, field: &mut PropertyDefinition<'a>) {
        self.key(&mut field.key);
        walk_mut::walk_property_definition(self, field);
    }

    fn visit_method_definition(&mut self, method: &mut MethodDefinition<'a>) {
        self.key(&mut method.key);
        walk_mut::walk_method_definition(self, method);
    }

    fn visit_assignment_target(&mut self, target: &mut AssignmentTarget<'a>) {
        if let AssignmentTarget::StaticMemberExpression(field) = target
            && let Some(private) = self.access(field)
        {
            *target = AssignmentTarget::PrivateFieldExpression(oxc_allocator::Box::new_in(
                private,
                &self.allocator,
            ));
        }
        walk_mut::walk_assignment_target(self, target);
    }

    fn visit_simple_assignment_target(&mut self, target: &mut SimpleAssignmentTarget<'a>) {
        if let SimpleAssignmentTarget::StaticMemberExpression(field) = target
            && let Some(private) = self.access(field)
        {
            *target = SimpleAssignmentTarget::PrivateFieldExpression(oxc_allocator::Box::new_in(
                private,
                &self.allocator,
            ));
        }
        walk_mut::walk_simple_assignment_target(self, target);
    }

    fn visit_identifier_name(&mut self, name: &mut IdentifierName<'a>) {
        // A surviving claimed reference has to have been restored in its
        // exact issued role. A copied offset or substituted name is not a
        // proof and cannot disappear from the private reference inventory.
        if self.direct.expects_private(name.span) {
            self.lost.get_or_insert(name.span);
        }
    }
}

/// Marks every member whose name came from a `#name` as `private`, so nothing exports or
/// synchronises it.
pub fn mark_private(program: &mut Program<'_>) {
    oxc_ast_visit::VisitMut::visit_program(&mut MarkPrivate, program);
}

struct MarkPrivate;

fn renamed(key: &PropertyKey<'_>) -> bool {
    matches!(key, PropertyKey::StaticIdentifier(name) if crate::is_renamed_private_name(&name.name))
}

impl<'a> oxc_ast_visit::VisitMut<'a> for MarkPrivate {
    fn visit_property_definition(&mut self, field: &mut PropertyDefinition<'a>) {
        if renamed(&field.key) {
            field.accessibility = Some(TSAccessibility::Private);
        }
        oxc_ast_visit::walk_mut::walk_property_definition(self, field);
    }
    fn visit_method_definition(&mut self, method: &mut MethodDefinition<'a>) {
        if renamed(&method.key) {
            method.accessibility = Some(TSAccessibility::Private);
        }
        oxc_ast_visit::walk_mut::walk_method_definition(self, method);
    }
}
