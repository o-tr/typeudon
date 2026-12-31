//! What runs when a class is declared, evaluated on the checked AST: a static block as an
//! ECMAScript-private static field whose initializer calls an ECMAScript-private static method
//! that holds its statements, and a computed member name as the identifier it spells.
//!
//! ECMAScript defines the methods of a class before it runs the static field initializers and
//! static blocks one after another in the order they are written, each with the class as `this`
//! (ClassDefinitionEvaluation). A field written where the block was runs at the same point, and
//! the method it calls has the same `this` and `super` as the block, so the checker and lowering
//! see one more static field and method. A static block cannot `return`, `await`, read
//! `arguments` or jump out of itself, so its statements mean the same in a method.
//!
//! A computed name is evaluated when the class is declared. A string, or a `const` declared at
//! the top level before the class that holds one, is known and reading it runs no code and cannot
//! meet the constant before its declaration. A call of a top-level function of the file whose
//! every path returns the same string literal is written as that string, and the call is made
//! once by a declaration standing before the class: ECMAScript evaluates the names in the order
//! the members are written, after the `extends` expression, so this is refused where that order
//! is not kept (a base that is more than a name, or a name that reads the class's own binding,
//! which is uninitialized then). A name that does not spell an identifier, and `"constructor"`,
//! which names a method and not the constructor, are refused, as is every other computed name.
use crate::check::{CheckedSource, MethodSignature, ReturnKind, SourceOffset};
use crate::hir::{FunctionId, ScalarKind, ShapeId, ValueType};
use oxc_allocator::{Allocator, CloneIn};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_semantic::Scoping;
use oxc_span::{GetSpan, Span};
use oxc_syntax::identifier::is_identifier_name;
use oxc_syntax::number::NumberBase;
use std::collections::HashMap;
use typeudon_frontend_registration::site::Site;
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::generics::CopyOrigins;

/// The prefix of the members written for a static block.
pub const BLOCK: &str = "__tu_static_block_";

/// The prefix of the constants that hold what a computed name was evaluated to; a module may
/// consist of declarations only, so a statement that evaluates the name is not an option.
const NAME: &str = "__tu_member_name_";

/// Rewrites the checked `program` and records in `checked` the facts of the members it wrote.
/// Returns whether anything changed.
pub fn normalize<'a>(
    allocator: &'a Allocator,
    source: &str,
    program: &mut Program<'a>,
    scoping: &Scoping,
    checked: &mut CheckedSource,
    copy_origins: &CopyOrigins,
) -> anyhow::Result<bool> {
    let mut planner = Planner {
        allocator,
        source,
        program,
        scoping,
        checked,
        copy_origins,
        top_level: None,
        blocks: 0,
        names: 0,
        members: HashMap::new(),
        blocks_plan: HashMap::new(),
        hoisted: HashMap::new(),
        failure: None,
    };
    planner.plan_program();
    if let Some((at, failure)) = planner.failure {
        let origin = typeudon_hir::Origin {
            start: at.start,
            end: at.end,
        };
        return Err(typeudon_hir::Unsupported::reject_at(origin, failure));
    }
    let Planner {
        members,
        blocks_plan,
        hoisted,
        ..
    } = planner;
    if members.is_empty() && blocks_plan.is_empty() && hoisted.is_empty() {
        return Ok(false);
    }
    let mut applier = Applier {
        allocator,
        builder: AstBuilder::new(allocator),
        checked,
        members,
        blocks_plan,
        hoisted: Some(hoisted),
    };
    applier.run(program);
    Ok(true)
}

struct Hoisted<'a> {
    binding_id: u32,
    name: String,
    expr: Expression<'a>,
}

#[derive(Clone)]
struct BlockPlan {
    field_id: u32,
    method_id: u32,
    call_id: u32,
    field_name: String,
    method_name: String,
    shape: ShapeId,
}

struct Planner<'p, 'a> {
    allocator: &'a Allocator,
    source: &'p str,
    program: &'p Program<'a>,
    scoping: &'p Scoping,
    checked: &'p mut CheckedSource,
    copy_origins: &'p CopyOrigins,
    /// Where the top-level statement being visited starts, and its index.
    top_level: Option<(usize, u32)>,
    blocks: usize,
    /// How many names of the file are evaluated by a declaration written before their class.
    names: usize,
    /// The member name and key span each computed member writes, by the member's start.
    members: HashMap<u32, (String, Span)>,
    /// The generated members of each static block, by its start.
    blocks_plan: HashMap<u32, BlockPlan>,
    /// The declarations hoisted before each top-level statement, by its index.
    hoisted: HashMap<usize, Vec<Hoisted<'a>>>,
    failure: Option<(Span, String)>,
}

impl<'p, 'a> Planner<'p, 'a> {
    /// Records the first refusal with the source it is about.
    fn fail(&mut self, at: Span, failure: impl Into<String>) {
        if self.failure.is_none() {
            self.failure = Some((at, failure.into()));
        }
    }

    fn plan_program(&mut self) {
        let program = self.program;
        for (index, statement) in program.body.iter().enumerate() {
            self.top_level = Some((index, statement.span().start));
            self.visit_statement(statement);
        }
    }

    fn synthetic(&mut self) -> u32 {
        let id = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 1;
        id
    }

    /// Where the `[` of the computed key around `expression_start` starts, skipping space, comments
    /// and white space.
    fn bracket_start(&self, member: Span, expression: Span) -> Option<u32> {
        let written_member = self.copy_origins.authored_span(self.source, member)?;
        let written_key = self.copy_origins.authored_span(self.source, expression)?;
        // These two AST spans must belong to the same authored range and virtual instance.
        let shift = member.start.checked_sub(written_member.start)?;
        if shift != expression.start.checked_sub(written_key.start)?
            || written_key.start < written_member.start
            || written_key.end > written_member.end
        {
            return None;
        }
        let member_start = written_member.start as usize;
        let expression_start = written_key.start as usize;
        let in_comment = |at: usize| {
            self.program
                .comments
                .iter()
                .any(|comment| comment.span.start as usize <= at && at < comment.span.end as usize)
        };
        self.source
            .get(member_start..expression_start)?
            .char_indices()
            .rev()
            .find(|(at, character)| *character == '[' && !in_comment(member_start + *at))
            .and_then(|(at, _)| ((member_start + at) as u32).checked_add(shift))
    }

    fn folded(&self, expression: &Expression<'a>, class_start: u32, depth: u8) -> Option<String> {
        if depth > 16 {
            return None;
        }
        match expression.get_inner_expression() {
            Expression::StringLiteral(text) => text.value.as_str().map(str::to_owned),
            Expression::TemplateLiteral(template) => {
                let mut text = String::new();
                for (at, quasi) in template.quasis.iter().enumerate() {
                    text.push_str(quasi.value.cooked.as_ref()?.as_str()?);
                    if let Some(part) = template.expressions.get(at) {
                        text.push_str(&self.folded(part, class_start, depth + 1)?);
                    }
                }
                Some(text)
            }
            Expression::BinaryExpression(sum) if sum.operator == BinaryOperator::Addition => {
                let mut text = self.folded(&sum.left, class_start, depth + 1)?;
                text.push_str(&self.folded(&sum.right, class_start, depth + 1)?);
                Some(text)
            }
            Expression::Identifier(name) => {
                let symbol = self
                    .scoping
                    .get_reference(name.reference_id.get()?)
                    .symbol_id()?;
                let top_level = if let Some((index, _)) = self.top_level {
                    let statement = self.program.body.get(index)?;
                    self.copy_origins
                        .authored_span(self.source, statement.span())?
                        .start
                } else {
                    class_start
                };
                let program = self.program;
                program.body.iter().find_map(|statement| {
                    let variables = match statement {
                        Statement::VariableDeclaration(variables) => variables,
                        Statement::ExportDeclaration(export) => match &export.declaration {
                            Declaration::VariableDeclaration(variables) => variables,
                            _ => return None,
                        },
                        _ => return None,
                    };
                    if variables.kind != VariableDeclarationKind::Const
                        || variables.span.end > top_level
                    {
                        return None;
                    }
                    variables.declarations.iter().find_map(|one| {
                        let BindingPattern::BindingIdentifier(id) = &one.id else {
                            return None;
                        };
                        if id.symbol_id.get() != Some(symbol) {
                            return None;
                        }
                        self.folded(one.init.as_ref()?, class_start, depth + 1)
                    })
                })
            }
            _ => None,
        }
    }

    /// The string a call of a top-level function of the file returns on every path, when that
    /// is one string literal and evaluating the call before the class declaration is the same
    /// as evaluating it there.
    fn returned(&self, key: &Expression<'a>, class: &Class<'a>) -> Option<String> {
        // Why not hoisted: the call is copied out of the class, where its type arguments and the
        // types of its arguments may name a type parameter of the class.
        // Instantiation erases the type parameters, not this restriction: executing a
        // declaration-time call in every specialized copy would duplicate its effects.
        if class.type_parameters.is_some()
            || self
                .copy_origins
                .original(typeudon_hir::Origin {
                    start: class.span.start,
                    end: class.span.end,
                })
                .is_some()
        {
            return None;
        }
        match class
            .heritage
            .as_ref()
            .map(|heritage| heritage.expression.get_inner_expression())
        {
            None => {}
            Some(Expression::Identifier(base)) => {
                let symbol = self
                    .scoping
                    .get_reference(base.reference_id.get()?)
                    .symbol_id()?;
                let program = self.program;
                let initialized = program.body.iter().any(|statement| {
                    let Some(class_declaration) = top_level::declared_class(statement) else {
                        return false;
                    };
                    class_declaration.span.end <= class.span.start
                        && class_declaration
                            .id
                            .as_ref()
                            .is_some_and(|id| id.symbol_id.get() == Some(symbol))
                });
                if !initialized || self.scoping.symbol_is_mutated(symbol) {
                    return None;
                }
            }
            Some(_) => return None,
        }
        let mut reads = ClassBinding {
            scoping: self.scoping,
            class: class.id.as_ref().and_then(|id| id.symbol_id.get()),
            found: false,
        };
        reads.visit_expression(key);
        if reads.found {
            return None;
        }
        let Expression::CallExpression(call) = key.get_inner_expression() else {
            return None;
        };
        let Expression::Identifier(callee) = call.callee.get_inner_expression() else {
            return None;
        };
        let symbol = self
            .scoping
            .get_reference(callee.reference_id.get()?)
            .symbol_id()?;
        if self.scoping.symbol_is_mutated(symbol) {
            return None;
        }
        let program = self.program;
        let function = program.body.iter().find_map(|statement| {
            let function = top_level::declared_function(statement)?;
            let id = function.id.as_ref()?;
            (id.symbol_id.get() == Some(symbol) && function.body.is_some()).then_some(function)
        });
        let body = function?.body.as_ref()?;
        if function?.generator || function?.r#async {
            return None;
        }
        if !matches!(body.statements.last(), Some(Statement::ReturnStatement(_))) {
            return None;
        }
        let mut returns = Returns {
            planner: self,
            class_start: class.span.start,
            values: Vec::new(),
            other: false,
        };
        returns.visit_function_body(body);
        let first = returns.values.first()?;
        (!returns.other && returns.values.iter().all(|value| value == first)).then(|| first.clone())
    }

    fn next_name(&mut self) -> String {
        loop {
            let suffix = self.names.to_string();
            let taken = self
                .scoping
                .symbol_names()
                .chain(
                    self.scoping
                        .root_unresolved_references()
                        .keys()
                        .map(|name| name.as_str()),
                )
                .any(|name| name.strip_prefix(NAME) == Some(&suffix));
            if !taken {
                break;
            }
            self.names += 1;
        }
        let name = format!("{NAME}{}", self.names);
        self.names += 1;
        name
    }
}

impl<'a> Visit<'a> for Planner<'_, 'a> {
    fn visit_class(&mut self, class: &Class<'a>) {
        // The members a block is written as take private names with this prefix.
        if class.body.body.iter().any(|element| {
            matches!(
                element.property_key(),
                Some(PropertyKey::PrivateIdentifier(name)) if name.name.starts_with(BLOCK)
            )
        }) {
            self.fail(
                class.span,
                "the private name prefix #__tu_static_block_ is reserved",
            );
        }
        // Why a decorated class is left as written: a decorator declares a behaviour, whose
        // members the later stages hold to rules of their own.
        if !class.decorators.is_empty() {
            walk::walk_class(self, class);
            return;
        }
        let outermost = self.top_level.is_some_and(|(index, start)| {
            self.program.body.get(index).is_some_and(|statement| {
                statement.span().start == start
                    && top_level::declared_class(statement)
                        .is_some_and(|declared| declared.span == class.span)
            })
        });
        for element in &class.body.body {
            match element {
                ClassElement::StaticBlock(block) => {
                    let index = self.blocks;
                    self.blocks += 1;
                    let mut inner = Nested {
                        blocks: false,
                        computed: false,
                        failure: None,
                    };
                    inner.visit_static_block(block);
                    if inner.blocks || inner.computed {
                        self.fail(
                            block.span,
                            "a static block holds no class with a static block or a computed name",
                        );
                    }
                    if let Some(failure) = inner.failure {
                        self.fail(block.span, failure);
                    }
                    let field_id = self.synthetic();
                    let method_id = self.synthetic();
                    let call_id = self.synthetic();
                    let shape = class
                        .id
                        .as_ref()
                        .map_or(class.span.start, |id| id.span.start);
                    self.blocks_plan.insert(
                        block.span.start,
                        BlockPlan {
                            field_id,
                            method_id,
                            call_id,
                            field_name: format!("{BLOCK}{index}"),
                            method_name: format!("{BLOCK}run_{index}"),
                            shape: ShapeId(shape),
                        },
                    );
                    continue;
                }
                _ => {
                    if let Some(key) = element.property_key()
                        && element.computed()
                        && let Some(expression) = key.as_expression()
                    {
                        let spelled = if outermost {
                            self.folded(expression, class.span.start, 0)
                        } else {
                            None
                        };
                        let erased =
                            class.declare
                                || match element {
                                    ClassElement::PropertyDefinition(field) => field.declare
                                        || field.r#type
                                            == PropertyDefinitionType::TSAbstractPropertyDefinition,
                                    ClassElement::MethodDefinition(method) => {
                                        method.value.body.is_none()
                                            || method.r#type
                                                == MethodDefinitionType::TSAbstractMethodDefinition
                                    }
                                    ClassElement::AccessorProperty(accessor) => {
                                        accessor.r#type
                                            == AccessorPropertyType::TSAbstractAccessorProperty
                                    }
                                    _ => false,
                                };
                        let typed = match (&spelled, expression) {
                            (None, expression) if outermost && !erased => {
                                match self.returned(expression, class) {
                                    Some(text) => {
                                        let name = self.next_name();
                                        let binding_id = self.synthetic();
                                        let hoisted = Hoisted {
                                            binding_id,
                                            name: name.clone(),
                                            expr: expression.clone_in(self.allocator),
                                        };
                                        if let Some((index, _)) = self.top_level {
                                            self.hoisted.entry(index).or_default().push(hoisted);
                                        }
                                        Some(text)
                                    }
                                    None => None,
                                }
                            }
                            _ => None,
                        };
                        let Some(name) = spelled.or(typed) else {
                            self.fail(expression.span(), COMPUTED_REFUSAL);
                            return;
                        };
                        if name == "constructor"
                            || (element.r#static() && name == "prototype")
                            || !is_identifier_name(&name)
                        {
                            self.fail(
                                expression.span(),
                                "a computed name of a class member spells an identifier other than `constructor`, or than `prototype` on a static member",
                            );
                            return;
                        }
                        let Some(start) = self.bracket_start(element.span(), expression.span())
                        else {
                            self.fail(
                                expression.span(),
                                "a computed name of a class member is written in brackets",
                            );
                            return;
                        };
                        let span = Span::new(start, expression.span().end);
                        self.members.insert(element.span().start, (name, span));
                    }
                }
            }
            walk::walk_class_element(self, element);
        }
        if let Some(id) = &class.id {
            self.visit_binding_identifier(id);
        }
        if let Some(heritage) = &class.heritage {
            self.visit_expression(&heritage.expression);
        }
    }
}

const COMPUTED_REFUSAL: &str = "a computed name of a class member is a string, or a constant declared at the top level before the class that holds one, or a call of a function of the file that returns one string known before the class, in a class that extends no more than a top-level class declared before it and whose name does not read the class";

/// What a nested class inside a static block contains, which cannot be evaluated in a method.
struct Nested {
    blocks: bool,
    computed: bool,
    failure: Option<&'static str>,
}

impl<'a> Visit<'a> for Nested {
    fn visit_class(&mut self, class: &Class<'a>) {
        if class.body.body.iter().any(|element| {
            matches!(
                element.property_key(),
                Some(PropertyKey::PrivateIdentifier(name)) if name.name.starts_with(BLOCK)
            )
        }) {
            self.failure
                .get_or_insert("the private name prefix #__tu_static_block_ is reserved");
            return;
        }
        if !class.decorators.is_empty() {
            walk::walk_class(self, class);
            return;
        }
        for element in &class.body.body {
            match element {
                ClassElement::StaticBlock(_) => {
                    self.blocks = true;
                }
                _ => {
                    if element.property_key().is_some()
                        && element.computed()
                        && element
                            .property_key()
                            .and_then(PropertyKey::as_expression)
                            .is_some()
                    {
                        self.computed = true;
                    }
                    walk::walk_class_element(self, element);
                }
            }
        }
        if let Some(id) = &class.id {
            self.visit_binding_identifier(id);
        }
        if let Some(heritage) = &class.heritage {
            self.visit_expression(&heritage.expression);
        }
    }
}

/// Whether an expression reads what only the class's own scope has: the binding the class
/// declares for itself, and its private names (a statement before the class has neither).
struct ClassBinding<'n> {
    scoping: &'n Scoping,
    class: Option<oxc_syntax::symbol::SymbolId>,
    found: bool,
}

impl<'a> Visit<'a> for ClassBinding<'_> {
    fn visit_identifier_reference(&mut self, name: &IdentifierReference<'a>) {
        let symbol = name
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id());
        self.found |= self.class.is_some() && symbol == self.class;
    }
    fn visit_private_identifier(&mut self, _: &PrivateIdentifier<'a>) {
        self.found = true;
    }
}

/// What the `return` statements of a function body, not those of the functions inside it, return.
struct Returns<'p, 'a, 'b> {
    planner: &'p Planner<'b, 'a>,
    class_start: u32,
    values: Vec<String>,
    /// A `return` of anything but a string that is known before the class is declared.
    other: bool,
}

impl<'a> Visit<'a> for Returns<'_, '_, 'a> {
    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        match statement
            .argument
            .as_ref()
            .and_then(|value| self.planner.folded(value, self.class_start, 0))
        {
            Some(text) => self.values.push(text),
            None => self.other = true,
        }
    }
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_syntax::scope::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    fn visit_class(&mut self, _: &Class<'a>) {}
}

struct Applier<'p, 'a> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    checked: &'p mut CheckedSource,
    members: HashMap<u32, (String, Span)>,
    blocks_plan: HashMap<u32, BlockPlan>,
    hoisted: Option<HashMap<usize, Vec<Hoisted<'a>>>>,
}

impl<'a> Applier<'_, 'a> {
    fn run(&mut self, program: &mut Program<'a>) {
        for statement in &mut program.body {
            self.visit_statement(statement);
        }
        let Some(hoisted) = self.hoisted.take() else {
            return;
        };
        let mut hoisted = hoisted;
        let old = std::mem::replace(
            &mut program.body,
            oxc_allocator::Vec::new_in(&self.allocator),
        );
        for (index, statement) in old.into_iter().enumerate() {
            if let Some(entries) = hoisted.remove(&index) {
                for entry in entries {
                    program.body.push(self.hoisted_declaration(entry));
                }
            }
            program.body.push(statement);
        }
    }

    fn hoisted_declaration(&mut self, entry: Hoisted<'a>) -> Statement<'a> {
        let span = Span::new(entry.binding_id, entry.binding_id);
        let pattern = BindingPattern::new_binding_identifier(
            span,
            self.allocator.alloc_str(&entry.name) as &str,
            &self.builder,
        );
        if let BindingPattern::BindingIdentifier(id) = &pattern {
            self.checked.locals.local_types.insert(
                Site::of_oxc_binding(id),
                ValueType::plain(ScalarKind::String),
            );
        }
        let declarator = VariableDeclarator::new(
            span,
            pattern,
            None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
            Some(entry.expr),
            false,
            &self.builder,
        );
        Statement::new_variable_declaration(
            span,
            VariableDeclarationKind::Const,
            oxc_allocator::Vec::from_array_in([declarator], &self.builder),
            false,
            &self.builder,
        )
    }
}

impl<'a> VisitMut<'a> for Applier<'_, 'a> {
    fn visit_class(&mut self, class: &mut Class<'a>) {
        if !class.decorators.is_empty() {
            walk_mut::walk_class(self, class);
            return;
        }
        let old = std::mem::replace(
            &mut class.body.body,
            oxc_allocator::Vec::new_in(&self.allocator),
        );
        for mut element in old {
            if let ClassElement::StaticBlock(block) = element {
                let block = block.unbox();
                if let Some(plan) = self.blocks_plan.get(&block.span.start).cloned() {
                    let (field, method) = self.static_block_members(block, &plan);
                    class.body.body.push(field);
                    class.body.body.push(method);
                    continue;
                }
                element =
                    ClassElement::StaticBlock(oxc_allocator::Box::new_in(block, &self.allocator));
            }
            if let Some((name, span)) = self.members.get(&element.span().start).cloned() {
                set_member_key(&mut element, name, span, self.allocator, &self.builder);
            }
            self.visit_class_element(&mut element);
            class.body.body.push(element);
        }
    }
}

fn set_member_key<'a>(
    element: &mut ClassElement<'a>,
    name: String,
    span: Span,
    allocator: &'a Allocator,
    builder: &AstBuilder<'a>,
) {
    let key = PropertyKey::new_static_identifier(span, allocator.alloc_str(&name) as &str, builder);
    match element {
        ClassElement::MethodDefinition(method) => {
            method.key = key;
            method.computed = false;
        }
        ClassElement::PropertyDefinition(field) => {
            field.key = key;
            field.computed = false;
        }
        ClassElement::AccessorProperty(accessor) => {
            accessor.key = key;
            accessor.computed = false;
        }
        ClassElement::StaticBlock(_) | ClassElement::TSIndexSignature(_) => {}
    }
}

impl<'a> Applier<'_, 'a> {
    fn static_block_members(
        &mut self,
        block: StaticBlock<'a>,
        plan: &BlockPlan,
    ) -> (ClassElement<'a>, ClassElement<'a>) {
        let builder = &self.builder;
        let field_name = self.allocator.alloc_str(&plan.field_name) as &str;
        let method_name = self.allocator.alloc_str(&plan.method_name) as &str;
        let block_span = block.span;
        let field_span = Span::new(plan.field_id, plan.field_id);
        let method_span = Span::new(plan.method_id, plan.method_id);
        let call_span = Span::new(plan.call_id, plan.call_id);

        let this = Expression::new_this_expression(call_span, builder);
        let callee = Expression::new_private_field_expression(
            call_span,
            this,
            PrivateIdentifier::new(method_span, method_name, builder),
            false,
            builder,
        );
        let call = Expression::new_call_expression(
            call_span,
            callee,
            None,
            oxc_allocator::Vec::new_in(builder),
            false,
            builder,
        );
        let field_key = PropertyKey::new_private_identifier(field_span, field_name, builder);
        let field = ClassElement::new_property_definition(
            field_span,
            PropertyDefinitionType::PropertyDefinition,
            oxc_allocator::Vec::new_in(builder),
            field_key,
            None,
            Some(call),
            false,
            true,
            false,
            false,
            false,
            false,
            false,
            None,
            builder,
        );

        let params = FormalParameters::boxed(
            method_span,
            FormalParameterKind::FormalParameter,
            oxc_allocator::Vec::new_in(builder),
            None,
            builder,
        );
        let mut statements = block.body;
        statements.push(Statement::new_return_statement(
            method_span,
            Some(Expression::new_numeric_literal(
                method_span,
                0.0,
                None,
                NumberBase::Decimal,
                builder,
            )),
            builder,
        ));
        let body = FunctionBody::boxed(
            block_span,
            oxc_allocator::Vec::new_in(builder),
            statements,
            builder,
        );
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
        let method_key = PropertyKey::new_private_identifier(method_span, method_name, builder);
        let method = ClassElement::new_method_definition(
            method_span,
            MethodDefinitionType::MethodDefinition,
            oxc_allocator::Vec::new_in(builder),
            method_key,
            function,
            MethodDefinitionKind::Method,
            false,
            true,
            false,
            false,
            None,
            builder,
        );

        let number = ValueType::plain(ScalarKind::Number);
        self.checked
            .object_facts
            .field_types
            .insert(SourceOffset(plan.field_id), number);
        self.checked.project_calls.method_signatures.insert(
            SourceOffset(plan.method_id),
            MethodSignature {
                parameters: Vec::new(),
                return_kind: ReturnKind::Value(number),
                never: false,
            },
        );
        let call_site = Site::of_oxc_call_span(call_span);
        self.checked.project_calls.static_calls.insert(
            call_site,
            crate::check::ProjectFunctionCall::Other(FunctionId(plan.method_id)),
        );
        self.checked
            .project_calls
            .static_call_receivers
            .insert(call_site, plan.shape);
        self.checked
            .references
            .static_this_receivers
            .insert(SourceOffset(plan.call_id), plan.shape);
        (field, method)
    }
}
