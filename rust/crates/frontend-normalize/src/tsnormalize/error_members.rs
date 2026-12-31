//! The methods, getters and constructors of the Error subclasses as module functions of the
//! receiver, and each call, read and construction the checker recorded as a call of its function.
//!
//! ```text
//! class C extends Error { m(a: number) { return this.message + a; } }
//! error.m(1)
//! ```
//! becomes
//! ```text
//! class C extends Error {}
//! function m(receiver, a: number) { return receiver.message + a; }
//! m(error, 1)
//! ```
//! A constructor returns its receiver:
//! ```text
//! class C extends Error { constructor(m: string, public n: number) { super(m); log(n); } }
//! new C("a", 1)
//! ```
//! becomes
//! ```text
//! class C extends Error {}
//! function init(receiver, m: string, n: number) {
//!     receiver.message = m; receiver.n = n; log(n); return receiver;
//! }
//! init(new C(), "a", 1)
//! ```
//! Why the moved nodes keep their spans: the checker's facts are keyed by them.
use super::*;
use crate::hir::{
    BuiltinMember, ERROR_MESSAGE_FIELD, FunctionId, ReceiverInitializationOperation, ScalarKind,
};
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_semantic::ScopeFlags;
use oxc_span::{GetSpan, SPAN};
use typeudon_frontend_registration::site::{InstancePosition, Site};
use typeudon_frontend_registration::top_level;

fn checked_function(at: InstancePosition) -> FunctionId {
    FunctionId(at.oxc_offset())
}

fn function_name(allocator: &Allocator, function: FunctionId) -> &str {
    allocator.alloc_str(&format!("__typeudon_error_member_{}", function.0))
}

fn receiver_name(allocator: &Allocator, function: FunctionId) -> &str {
    allocator.alloc_str(&format!("__typeudon_error_receiver_{}", function.0))
}

/// Returns whether the program changed, so that its scoping has to be rebuilt.
pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &mut CheckedSource,
    receiver_initializations: &mut ReceiverInitializations,
) -> bool {
    let members = &checked.project_calls.error_members;
    if members.is_empty() {
        return false;
    }
    let mut functions = std::vec::Vec::new();
    // The properties the constructors assign by statements written here.
    let mut writes = std::vec::Vec::new();
    for statement in &mut program.body {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let elements = std::mem::replace(&mut class.body.body, Vec::new_in(&allocator));
        for element in elements {
            match element {
                ClassElement::MethodDefinition(method)
                    if members.contains(&InstancePosition::from_oxc(method.key.span().start)) =>
                {
                    let mut method = method.unbox();
                    if method.kind == MethodDefinitionKind::Constructor {
                        constructor_body(
                            allocator,
                            &mut method,
                            checked,
                            &mut writes,
                            receiver_initializations,
                        );
                    }
                    functions.push(function_of(allocator, method));
                }
                element => class.body.body.push(element),
            }
        }
    }
    program.body.extend(functions);
    for (site, member) in writes {
        checked.host_calls.builtin_members.insert(site, member);
    }
    Uses { allocator, checked }.visit_program(program);
    true
}

/// The module function a method or getter becomes: `this` is its first parameter.
fn function_of<'a>(allocator: &'a Allocator, method: MethodDefinition<'a>) -> Statement<'a> {
    let builder = AstBuilder::new(allocator);
    let start = method.key.span().start;
    let function = FunctionId(start);
    // The checker names a capture of `this` by this offset.
    let binding = Span::new(method.key.span().end, method.key.span().end);
    let mut value = method.value.unbox();
    let receiver = receiver_name(allocator, function);
    let mut this = Receiver {
        allocator,
        name: receiver,
    };
    // A parameter default reads the receiver too.
    this.visit_formal_parameters(&mut value.params);
    if let Some(body) = &mut value.body {
        this.visit_function_body(body);
    }
    value.params.items.insert(
        0,
        FormalParameter::new(
            SPAN,
            Vec::new_in(&allocator),
            BindingPattern::new_binding_identifier(binding, receiver, &builder),
            None,
            None,
            false,
            None,
            false,
            false,
            &builder,
        ),
    );
    value.params.kind = FormalParameterKind::FormalParameter;
    value.r#type = FunctionType::FunctionDeclaration;
    value.id = Some(BindingIdentifier::new(
        Span::new(start, start),
        function_name(allocator, function),
        &builder,
    ));
    Statement::FunctionDeclaration(oxc_allocator::Box::new_in(value, &allocator))
}

/// Rewrites the body of a constructor as the body of a function of the cell: `super(..)` runs
/// the constructor above or writes the message, the parameter properties are assigned after it,
/// and the cell is returned.
fn constructor_body<'a>(
    allocator: &'a Allocator,
    method: &mut MethodDefinition<'a>,
    checked: &CheckedSource,
    writes: &mut Writes,
    receiver_initializations: &mut ReceiverInitializations,
) {
    let owner = SourceOffset(method.key.span().start);
    let owner_position = InstancePosition::from_oxc(owner.0);
    let receiver = receiver_name(allocator, FunctionId(owner.0));
    let builder = AstBuilder::new(allocator);
    let mut properties = std::vec::Vec::new();
    for parameter in &mut method.value.params.items {
        if !parameter.has_modifier() {
            continue;
        }
        parameter.accessibility = None;
        parameter.readonly = false;
        if let BindingPattern::BindingIdentifier(name) = &parameter.pattern
            && let Some(&member) = checked
                .project_calls
                .error_parameter_properties
                .get(&InstancePosition::from_oxc(name.span.start))
        {
            writes.push((Site::of_name_span(name.span.start, name.span.end), member));
            properties.push((name.span, name.name.as_str()));
        }
    }
    let Some(body) = &mut method.value.body else {
        return;
    };
    let mut calls = SuperCalls {
        allocator,
        checked,
        receiver,
        owner,
        owner_position,
        writes,
        receiver_initializations,
    };
    let statements = std::mem::replace(&mut body.statements, Vec::new_in(&allocator));
    for mut statement in statements {
        let is_super = matches!(&statement, Statement::ExpressionStatement(statement)
            if matches!(&statement.expression, Expression::CallExpression(call)
                if matches!(call.callee, Expression::Super(_))));
        calls.visit_statement(&mut statement);
        body.statements.push(statement);
        if !is_super {
            continue;
        }
        for &(span, name) in &properties {
            let value = Expression::new_identifier(span, name, &builder);
            body.statements.push(assignment(
                allocator,
                receiver,
                (span, name),
                value,
                SPAN,
                None,
            ));
        }
    }
    body.statements.push(Statement::new_return_statement(
        SPAN,
        Some(Expression::new_identifier(SPAN, receiver, &builder)),
        &builder,
    ));
}

/// `receiver.property = value;`, with the property at `span`, which the checker's fact names.
fn assignment<'a>(
    allocator: &'a Allocator,
    receiver: &'a str,
    (span, property): (Span, &'a str),
    value: Expression<'a>,
    statement_span: oxc_span::Span,
    receipt: Option<(
        &mut ReceiverInitializations,
        NormalizedReceiverInitialization,
    )>,
) -> Statement<'a> {
    let builder = AstBuilder::new(allocator);
    let target = AssignmentTarget::new_static_member_expression(
        span,
        Expression::new_identifier(SPAN, receiver, &builder),
        IdentifierName::new(span, property, &builder),
        false,
        &builder,
    );
    let expression = Expression::new_assignment_expression(
        span,
        AssignmentOperator::Assign,
        target,
        value,
        &builder,
    );
    if let Some((receipts, receipt)) = receipt {
        // The builder above constructed this assignment allocation. Do not identify another
        // expression by its copied span.
        let Expression::AssignmentExpression(assignment) = &expression else {
            unreachable!("the assignment constructor just returned its allocation");
        };
        record_receiver_initialization(receipts, (**assignment).unstable_address(), receipt);
    }
    Statement::new_expression_statement(statement_span, expression, &builder)
}

/// The `super(..)` statements and bare returns of one constructor.
struct SuperCalls<'a, 'b> {
    allocator: &'a Allocator,
    checked: &'b CheckedSource,
    receiver: &'a str,
    owner: SourceOffset,
    owner_position: InstancePosition,
    writes: &'b mut Writes,
    receiver_initializations: &'b mut ReceiverInitializations,
}

pub(super) type ReceiverInitializations =
    HashMap<Address, Option<NormalizedReceiverInitialization>>;

fn record_receiver_initialization(
    receipts: &mut ReceiverInitializations,
    allocation: Address,
    receipt: NormalizedReceiverInitialization,
) {
    receipts
        .entry(allocation)
        .and_modify(|entry| *entry = None)
        .or_insert(Some(receipt));
}

type Writes = std::vec::Vec<(
    Site<typeudon_frontend_registration::site::MemberName>,
    BuiltinMember,
)>;

impl<'a> VisitMut<'a> for SuperCalls<'a, '_> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        walk_mut::walk_statement(self, statement);
        let builder = AstBuilder::new(self.allocator);
        let receiver = || Expression::new_identifier(SPAN, self.receiver, &builder);
        match statement {
            Statement::ReturnStatement(statement) if statement.argument.is_none() => {
                statement.argument = Some(receiver());
            }
            Statement::ExpressionStatement(expression) => {
                let Expression::CallExpression(call) = &mut expression.expression else {
                    return;
                };
                if !matches!(call.callee, Expression::Super(_)) {
                    return;
                }
                let span = call.span;
                let site = Site::of_oxc_span(span);
                // Preserve the checked call's identity on the statement that completes it.
                // A borrowed or generated super spelling is not a receipt.
                if self.checked.project_calls.error_super_owner(site) != Some(self.owner_position) {
                    return;
                }
                if let Some(&owner) = self.checked.project_calls.error_init_calls.get(&site) {
                    let function = checked_function(owner);
                    call.callee = Expression::new_identifier(
                        call.callee.span(),
                        function_name(self.allocator, function),
                        &builder,
                    );
                    call.arguments.insert(0, Argument::from(receiver()));
                    let address = (**call).unstable_address();
                    expression.span = span;
                    record_receiver_initialization(
                        self.receiver_initializations,
                        address,
                        NormalizedReceiverInitialization {
                            owner: self.owner,
                            site,
                            operation: ReceiverInitializationOperation::ProjectBase(function),
                        },
                    );
                } else if let Some(&message) =
                    self.checked.project_calls.error_super_messages.get(&site)
                {
                    let keyword = call.callee.span();
                    let Some(optional) = message else {
                        let empty = Statement::new_empty_statement(call.span, &builder);
                        let Statement::EmptyStatement(marker) = &empty else {
                            unreachable!("the empty constructor just returned its allocation");
                        };
                        record_receiver_initialization(
                            self.receiver_initializations,
                            (**marker).unstable_address(),
                            NormalizedReceiverInitialization {
                                owner: self.owner,
                                site,
                                operation: ReceiverInitializationOperation::Empty,
                            },
                        );
                        *statement = empty;
                        return;
                    };
                    let Some(mut value) = call
                        .arguments
                        .pop()
                        .and_then(|argument| Expression::try_from(argument).ok())
                    else {
                        return;
                    };
                    // The message of an Error given `undefined` stays empty.
                    if optional {
                        value = Expression::new_logical_expression(
                            value.span(),
                            value,
                            LogicalOperator::Coalesce,
                            Expression::new_string_literal(SPAN, "", None, &builder),
                            &builder,
                        );
                    }
                    self.writes.push((
                        Site::of_name_span(keyword.start, keyword.end),
                        BuiltinMember::ErrorField(ERROR_MESSAGE_FIELD, ScalarKind::String),
                    ));
                    *statement = assignment(
                        self.allocator,
                        self.receiver,
                        (keyword, "message"),
                        value,
                        span,
                        Some((
                            &mut *self.receiver_initializations,
                            NormalizedReceiverInitialization {
                                owner: self.owner,
                                site,
                                operation: ReceiverInitializationOperation::MessageStore,
                            },
                        )),
                    );
                }
            }
            _ => {}
        }
    }
    // A return in a function or a class of the body is its own.
    fn visit_function(&mut self, _: &mut Function<'a>, _: ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &mut ArrowFunctionExpression<'a>) {}
    fn visit_class(&mut self, _: &mut Class<'a>) {}
}

/// Replaces `this` of a member body by the receiver parameter.
struct Receiver<'a> {
    allocator: &'a Allocator,
    name: &'a str,
}

impl<'a> VisitMut<'a> for Receiver<'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        if let Expression::ThisExpression(this) = expression {
            let builder = AstBuilder::new(self.allocator);
            *expression = Expression::new_identifier(this.span, self.name, &builder);
        }
    }
    // A function and a class have a `this` of their own.
    fn visit_function(&mut self, _: &mut Function<'a>, _: ScopeFlags) {}
    fn visit_class(&mut self, _: &mut Class<'a>) {}
}

/// Writes each recorded call and read as a call of the member's function.
struct Uses<'a, 'b> {
    allocator: &'a Allocator,
    checked: &'b CheckedSource,
}

impl<'a> Uses<'a, '_> {
    /// Takes the object of `member` as an argument, and the callee that replaces the member.
    fn parts(
        &self,
        member: &mut StaticMemberExpression<'a>,
        function: FunctionId,
    ) -> (Expression<'a>, Argument<'a>) {
        let builder = AstBuilder::new(self.allocator);
        let object = std::mem::replace(
            &mut member.object,
            Expression::new_null_literal(SPAN, &builder),
        );
        let callee = Expression::new_identifier(
            member.span,
            function_name(self.allocator, function),
            &builder,
        );
        (callee, Argument::from(object))
    }
}

impl<'a> VisitMut<'a> for Uses<'a, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        match expression {
            Expression::NewExpression(new) => {
                let Some(&owner) = self
                    .checked
                    .project_calls
                    .error_init_calls
                    .get(&Site::of_oxc_span(new.span))
                else {
                    return;
                };
                let function = checked_function(owner);
                let builder = AstBuilder::new(self.allocator);
                let span = new.span;
                let mut arguments =
                    std::mem::replace(&mut new.arguments, Vec::new_in(&self.allocator));
                let callee = Expression::new_identifier(
                    span,
                    function_name(self.allocator, function),
                    &builder,
                );
                let cell =
                    std::mem::replace(expression, Expression::new_null_literal(SPAN, &builder));
                arguments.insert(0, Argument::from(cell));
                *expression =
                    Expression::new_call_expression(span, callee, None, arguments, false, &builder);
            }
            Expression::CallExpression(call) => {
                if let Some(&owner) = self
                    .checked
                    .project_calls
                    .error_method_calls
                    .get(&Site::of_oxc_call(call))
                    && let Expression::StaticMemberExpression(member) = &mut call.callee
                {
                    let (callee, object) = self.parts(member, checked_function(owner));
                    call.callee = callee;
                    call.arguments.insert(0, object);
                }
            }
            Expression::StaticMemberExpression(member) => {
                let span = member.span;
                let Some(&owner) = self
                    .checked
                    .project_calls
                    .error_getter_reads
                    .get(&Site::of_oxc_span(span))
                else {
                    return;
                };
                let builder = AstBuilder::new(self.allocator);
                let (callee, object) = self.parts(member, checked_function(owner));
                let mut arguments = Vec::new_in(&self.allocator);
                arguments.push(object);
                *expression =
                    Expression::new_call_expression(span, callee, None, arguments, false, &builder);
            }
            _ => {}
        }
    }
}
