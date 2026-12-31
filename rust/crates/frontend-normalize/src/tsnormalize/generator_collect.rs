//! `[...g(a)]`, `Array.from(g(a))` and `...g(a)` among the elements or arguments of an array or a
//! call, where `g` is a non-generic generator function of the module, after the type check.
//!
//! Why a function that collects: a collection is an expression, and the generator has to run
//! where the source evaluates it, whatever surrounds it. A module function beside the generator
//! takes the generator's parameters, runs a copy of its body with each `yield e;` written as
//! `push(e)` onto an array, and returns the array, so the collection becomes a call of it with the
//! same arguments. One function is written for all the collections of a generator.
//!
//! Why the copy keeps the spans of the source: every fact the checker gave the body and the
//! parameters is keyed by them, and the copy has the types the original has. The array the copy
//! pushes onto, its type and the signature of the function are the checker's own facts about the
//! generator (`ProjectCalls::generator_collectors`), because no node of the source has the array
//! type of a collection.
//!
//! The helper takes the generator's parameter list (defaulted, optional and rest parameters
//! included), and reads `arguments` through a hidden leading argument-count parameter and
//! constants that keep what the parameters hold where the function starts (`EntryRead`). A module
//! generator's `this` is `undefined`; a nested function keeps its own identity when a loop also
//! copies the generator; a class declaration in the copied body is moved to the module with the
//! copy's span identity and lowered with its copy's layout (an anonymous `const X = class { ... }`
//! in the copied body is written as a class declaration before the check); any `yield e` expression
//! pushes and evaluates to `undefined`, a bare `yield` pushes `undefined`, and a used `yield*` is
//! expanded by the loop expansion before the forwarded yields become pushes. What is left as
//! written: a generator with a type parameter, a generic call with written type arguments,
//! `arguments` read other than through `.length` or an index, a `yield*` whose operand or result
//! the loop expansion does not support, and a local class that no copy expands.
use super::generator_loops::{
    Key, PREFIX, class_generators, class_symbol, extract_classes, has_functions, instance_receiver,
    module_generators, next_number, per_evaluation_classes, prune, rebuilt,
};
use super::local_functions::Calls;
use super::*;
use crate::check::{
    ArrayCallbackMethod, MethodSignature, ObjectMethodTarget, ParameterSignature, ReturnKind,
    shape_member,
};
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_span::{GetSpan, GetSpanMut};
use std::collections::BTreeSet;
use typeudon_frontend_registration::top_level;
use typeudon_hir::{ArrayElementKind, NativeKind, PayloadKind, ScalarKind, ValueType};

/// The most rounds of rewriting: a collection inside the body of a generator is copied into the
/// function of that generator, and is found in the next round.
const MAX_ROUNDS: usize = 8;

/// The function written for a generator.
struct Helper {
    name: String,
    /// Where the name starts, which identifies the function.
    start: u32,
    /// Whether the helper takes the hidden leading argument count parameter.
    argc: bool,
}

/// The helper copies whose remaining delegated yields the loop expansion may write out.
pub(super) struct HelperCopy {
    start: u32,
    accumulator: String,
    push_at: u32,
}

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    bindings: &mut Bindings,
    helper_copies: &mut std::vec::Vec<HelperCopy>,
    collected_generators: &mut HashSet<u32>,
) -> (Scoping, Calls) {
    let mut scoping = scoping;
    let mut calls = Calls::new();
    if checked.project_calls.generator_collectors.is_empty() {
        return (scoping, calls);
    }
    // By where the generator starts: a rebuilt scoping numbers its symbols again.
    let mut helpers: HashMap<u32, Helper> = HashMap::default();
    let mut refused: HashSet<u32> = HashSet::default();
    let mut rewrote = false;
    let kept = per_evaluation_classes(program, &scoping);
    // The calls the collections became, over all rounds.
    let mut collected: HashSet<u32> = HashSet::default();
    for _ in 0..MAX_ROUNDS {
        let Some(mut number) = next_number(program) else {
            break;
        };
        let generators = generators(allocator, program, &scoping, checked);
        if generators.is_empty() {
            break;
        }
        let mut sites = Sites {
            allocator,
            builder: AstBuilder::new(allocator),
            helper_copies,
            collected_generators,
            scoping: &scoping,
            checked,
            bindings,
            generators: &generators,
            helpers: &mut helpers,
            refused: &mut refused,
            calls: &mut calls,
            written: std::vec::Vec::new(),
            members: std::vec::Vec::new(),
            hoisted: std::vec::Vec::new(),
            kept: &kept,
            collected: &mut collected,
            class: None,
            number: &mut number,
            found: 0,
        };
        sites.visit_program(program);
        let Sites {
            written,
            members,
            hoisted,
            found,
            ..
        } = sites;
        if found == 0 {
            break;
        }
        rewrote = true;
        program.body.extend(written);
        program.body.extend(hoisted);
        add_members(program, members);
        scoping = rebuilt(program);
    }
    // A generator that only collections named is unnamed now.
    while rewrote && prune(program, &scoping, checked, true) {
        scoping = rebuilt(program);
    }
    (scoping, calls)
}

/// A generator of the module that a collection may name.
struct Generator<'a> {
    function: Function<'a>,
    signature: MethodSignature,
    array: ArrayElementKind,
    /// The method and the class it is in, for a generator method.
    method: Option<(MethodDefinition<'a>, u32)>,
    /// Where the generator's name starts.
    start: u32,
}

fn generators<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> HashMap<Key, Generator<'a>> {
    let mut found = HashMap::default();
    let functions = module_generators(program)
        .into_iter()
        .filter_map(|(symbol, function)| {
            Some((
                Key::Function(symbol),
                function,
                None,
                function.id.as_ref()?.span.start,
            ))
        });
    let methods =
        class_generators(program, scoping)
            .into_iter()
            .map(|((class, name, is_static), method)| {
                (
                    Key::Method(class, name, is_static),
                    method.value.as_ref(),
                    Some((method, scoping.symbol_span(class).start)),
                    method.key.span().start,
                )
            });
    for (key, function, method, start) in functions.chain(methods) {
        let Some(signature) = checked
            .project_calls
            .generator_collectors
            .get(&typeudon_frontend_registration::site::InstancePosition::from_oxc(start))
        else {
            continue;
        };
        let ReturnKind::Value(value) = signature.return_kind else {
            continue;
        };
        let Some(PayloadKind::Array(array)) = value.payload else {
            continue;
        };
        if function.type_parameters.is_some() || function.body.is_none() {
            continue;
        }
        found.insert(
            key,
            Generator {
                function: function.clone_in_with_semantic_ids(allocator),
                signature: signature.clone(),
                array,
                method: method
                    .map(|(method, class)| (method.clone_in_with_semantic_ids(allocator), class)),
                start,
            },
        );
    }
    found
}

/// Writes the methods that collect into the classes they were written for, by where the name of
/// the class starts.
fn add_members<'a>(program: &mut Program<'a>, members: std::vec::Vec<(u32, ClassElement<'a>)>) {
    let mut members = members;
    for statement in program.body.iter_mut() {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let Some(start) = class.id.as_ref().map(|id| id.span.start) else {
            continue;
        };
        let mut index = 0;
        while index < members.len() {
            if members[index].0 == start {
                class.body.body.push(members.remove(index).1);
            } else {
                index += 1;
            }
        }
    }
}

/// The call expression inside wrappers and an optional-call chain.
fn call_expression_of<'e, 'a>(expression: &'e Expression<'a>) -> Option<&'e CallExpression<'a>> {
    match expression.without_parentheses() {
        Expression::CallExpression(call) => Some(call),
        Expression::ChainExpression(chain) => match &chain.expression {
            ChainElement::CallExpression(call) => Some(call.as_ref()),
            _ => None,
        },
        _ => None,
    }
}

struct Sites<'s, 'a, 'c> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    helper_copies: &'c mut std::vec::Vec<HelperCopy>,
    collected_generators: &'c mut HashSet<u32>,
    scoping: &'s Scoping,
    checked: &'c mut CheckedSource,
    bindings: &'c mut Bindings,
    generators: &'s HashMap<Key, Generator<'a>>,
    helpers: &'c mut HashMap<u32, Helper>,
    refused: &'c mut HashSet<u32>,
    calls: &'c mut Calls,
    /// The functions written in this round.
    written: std::vec::Vec<Statement<'a>>,
    /// The methods written in this round, with the start of the name of their class.
    members: std::vec::Vec<(u32, ClassElement<'a>)>,
    /// Class declarations moved out of copied generator bodies to the module.
    hoisted: std::vec::Vec<Statement<'a>>,
    /// The classes that stay where they are declared.
    kept: &'c HashSet<u32>,
    /// The starts of the calls the collections became.
    collected: &'c mut HashSet<u32>,
    /// The class the visit is directly inside of, when it has a name.
    class: Option<SymbolId>,
    number: &'c mut usize,
    found: usize,
}

impl<'a> VisitMut<'a> for Sites<'_, 'a, '_> {
    fn visit_class(&mut self, class: &mut Class<'a>) {
        let outer = std::mem::replace(&mut self.class, class_symbol(class));
        walk_mut::walk_class(self, class);
        self.class = outer;
    }

    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Some(call) = self.collection(expression) {
            *expression = call;
            self.found += 1;
            return;
        }
        walk_mut::walk_expression(self, expression);
    }

    fn visit_spread_element(&mut self, spread: &mut SpreadElement<'a>) {
        // A cast to an iterator type names the generator's iterator, which the array replaces.
        let mut operand = &spread.argument;
        loop {
            match operand {
                Expression::ParenthesizedExpression(inner) => operand = &inner.expression,
                Expression::TSAsExpression(cast) => operand = &cast.expression,
                Expression::TSSatisfiesExpression(cast) => operand = &cast.expression,
                Expression::TSTypeAssertion(cast) => operand = &cast.expression,
                Expression::TSNonNullExpression(cast) => operand = &cast.expression,
                _ => break,
            }
        }
        if let Some(call) = call_expression_of(operand)
            && let Some(replacement) = self.helper_call(call)
        {
            spread.argument = replacement;
            self.found += 1;
            return;
        }
        walk_mut::walk_spread_element(self, spread);
    }
}

impl<'a> Sites<'_, 'a, '_> {
    fn atom(&self, name: &str) -> &'a str {
        self.allocator.alloc_str(name)
    }

    /// The call a whole collection becomes: `[...g(a)]` or `Array.from(g(a))`.
    fn collection(&mut self, expression: &Expression<'a>) -> Option<Expression<'a>> {
        let whole = expression.without_parentheses();
        let operand = match whole {
            Expression::ArrayExpression(array) => match array.elements.as_slice() {
                [ArrayExpressionElement::SpreadElement(spread)] => &spread.argument,
                _ => return None,
            },
            Expression::CallExpression(from) => {
                if from.optional
                    || from.type_arguments.is_some()
                    || !self.checked.host_calls.array_from_calls.contains(
                        &typeudon_frontend_registration::site::Site::of_oxc_call(from),
                    )
                {
                    return None;
                }
                match from.arguments.as_slice() {
                    [argument] if !argument.is_spread() => argument.as_expression()?,
                    _ => return None,
                }
            }
            Expression::ChainExpression(chain) => match &chain.expression {
                ChainElement::CallExpression(from) if !from.optional => {
                    if from.type_arguments.is_some()
                        || !self.checked.host_calls.array_from_calls.contains(
                            &typeudon_frontend_registration::site::Site::of_oxc_call(from),
                        )
                    {
                        return None;
                    }
                    match from.arguments.as_slice() {
                        [argument] if !argument.is_spread() => argument.as_expression()?,
                        _ => return None,
                    }
                }
                _ => return None,
            },
            _ => return None,
        };
        let call = call_expression_of(operand)?;
        self.helper_call(call)
    }

    /// The key of the generator a call names: a module function by its name, `this.name(...)`
    /// where `this` is an instance of the class, or `Class.name(...)` of a static method.
    fn key_of(&self, call: &CallExpression<'a>) -> Option<Key> {
        let symbol_of = |id: &IdentifierReference<'_>| {
            self.scoping
                .get_reference(id.reference_id.get()?)
                .symbol_id()
        };
        match &call.callee {
            Expression::Identifier(callee) => Some(Key::Function(symbol_of(callee)?)),
            Expression::StaticMemberExpression(member) => {
                let name = member.property.name.to_string();
                match &member.object {
                    Expression::ThisExpression(_) => {
                        let at = typeudon_frontend_registration::site::InstancePosition::from_oxc(
                            member.property.span.start,
                        );
                        let class = instance_receiver(self.checked, self.scoping, at, self.class)?;
                        Some(Key::Method(class, name, false))
                    }
                    Expression::Identifier(class) => {
                        Some(Key::Method(symbol_of(class)?, name, true))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The key of the instance method that `call` runs on a receiver other than `this`, which the
    /// checker resolved.
    fn key_of_method(&self, call: &CallExpression<'a>) -> Option<Key> {
        let span = typeudon_frontend_registration::site::InstanceSpan::from_oxc(call.span)?;
        let name = self.checked.held_iterators.method_calls.get(&span)?;
        let (key, _) = self.generators.iter().find(|(key, generator)| {
            matches!(key, Key::Method(_, _, false))
                && typeudon_frontend_registration::site::InstancePosition::from_oxc(generator.start)
                    == *name
        })?;
        Some(key.clone())
    }

    /// The call of the function that collects the generator `call` names.
    fn helper_call(&mut self, call: &CallExpression<'a>) -> Option<Expression<'a>> {
        let key = self
            .key_of(call)
            .filter(|key| self.generators.contains_key(key))
            .or_else(|| self.key_of_method(call))?;
        let generator = self.generators.get(&key)?;
        let function = &generator.function;
        if call.type_arguments.is_some()
            || call.arguments.iter().any(Argument::is_spread)
            || function
                .params
                .items
                .iter()
                .any(|parameter| !matches!(parameter.pattern, BindingPattern::BindingIdentifier(_)))
        {
            return None;
        }
        let start = generator.start;
        let object = match (&key, &call.callee) {
            (Key::Method(_, _, false), Expression::StaticMemberExpression(member))
                if !matches!(member.object, Expression::ThisExpression(_)) =>
            {
                let site = typeudon_frontend_registration::site::Site::of_oxc(member.as_ref());
                Some(*self.checked.project_calls.object_method_calls.get(&site)?)
            }
            _ => None,
        };
        if !self.helpers.contains_key(&start) {
            if self.refused.contains(&start) {
                return None;
            }
            let Some(helper) = self.write(generator) else {
                self.refused.insert(start);
                return None;
            };
            self.helpers.insert(start, helper);
        }
        let helper = &self.helpers[&start];
        let helper_name = helper.name.clone();
        let helper_start = helper.start;
        let helper_argc = helper.argc;
        let at = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 2;
        let name = self.atom(&helper_name);
        let mut arguments = call.arguments.clone_in(self.allocator);
        if helper_argc {
            let count = Expression::new_numeric_literal(
                SPAN,
                arguments.len() as f64,
                None,
                NumberBase::Decimal,
                &self.builder,
            );
            arguments.insert(0, Argument::from(count));
        }
        // Why a span of its own and not the replaced expression's: the facts of `Array.from(...)`
        // and of the spread are keyed by it, and the call that stands there is neither.
        let span = Span::new(at, at + 1);
        self.collected.insert(at);
        let callee = match &call.callee {
            Expression::StaticMemberExpression(member) => {
                let function = crate::hir::FunctionId(helper_start);
                let site =
                    typeudon_frontend_registration::site::Site::synthetic(span.start, span.end);
                if matches!(member.object, Expression::ThisExpression(_)) {
                    self.checked
                        .project_calls
                        .method_calls
                        .insert(site, function);
                } else if let Some(target) = object {
                    // The helper is a method of the class of the one called, on its receiver.
                    let method = shape_member(target.shape, helper_start);
                    let site =
                        typeudon_frontend_registration::site::Site::synthetic(at + 1, at + 2);
                    self.checked
                        .project_calls
                        .object_method_calls
                        .insert(site, ObjectMethodTarget { method, ..target });
                } else {
                    self.checked
                        .project_calls
                        .static_calls
                        .insert(site, crate::check::ProjectFunctionCall::Other(function));
                }
                Expression::new_static_member_expression(
                    SPAN,
                    member.object.clone_in(self.allocator),
                    IdentifierName::new(Span::new(at + 1, at + 2), name, &self.builder),
                    false,
                    &self.builder,
                )
            }
            _ => {
                self.calls.push((at, helper_start));
                Expression::new_identifier(span, name, &self.builder)
            }
        };
        Some(Expression::new_call_expression(
            span,
            callee,
            None::<oxc_allocator::Box<'a, TSTypeParameterInstantiation<'a>>>,
            arguments,
            false,
            &self.builder,
        ))
    }

    /// The function or method that collects `generator`: written at the end of the module, or in
    /// the class of the method.
    fn write(&mut self, generator: &Generator<'a>) -> Option<Helper> {
        let function = &generator.function;
        let source_body = function.body.as_ref()?;
        if has_functions(|visit| visit.visit_function_body(source_body)) {
            self.collected_generators.insert(function.span.start);
        }
        let mut body: FunctionBody<'a> = (**source_body).clone_in(self.allocator);
        let number = *self.number;
        *self.number = number.checked_add(1)?;
        let name = format!("{PREFIX}{number}_c");
        let accumulator = format!("{PREFIX}{number}_a");
        let accumulator_atom = self.atom(&accumulator);
        let has_arguments = uses_arguments(&body);
        let argc_name = has_arguments.then(|| self.atom(&format!("{PREFIX}{number}_g")));
        let fresh = |checked: &mut CheckedSource| {
            let at = checked.view_facts.next_synthetic;
            checked.view_facts.next_synthetic += 2;
            at
        };
        let push_at = fresh(self.checked);
        let binding_at = fresh(self.checked);
        let literal_at = fresh(self.checked);
        let start = fresh(self.checked);
        let argc_at = fresh(self.checked);
        let raw_args_at = fresh(self.checked);
        let mut parameter_names = std::vec::Vec::new();
        let mut parameter_defaults = std::vec::Vec::new();
        for parameter in &function.params.items {
            let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
                return None;
            };
            parameter_names.push(self.atom(id.name.as_str()));
            parameter_defaults.push(parameter.initializer.is_some());
        }
        let rest_name = function.params.rest.as_ref().and_then(|rest| {
            let BindingPattern::BindingIdentifier(id) = &rest.rest.argument else {
                return None;
            };
            Some(self.atom(id.name.as_str()))
        });
        let raw_args_kind =
            if has_arguments && rest_name.is_none() && !parameter_defaults.iter().any(|d| *d) {
                joined_parameter_kind(generator, function.params.items.len()).inspect(|kind| {
                    self.checked.arrays.array_types.insert(
                        typeudon_frontend_registration::site::Site::synthetic(
                            raw_args_at,
                            raw_args_at + 1,
                        ),
                        *kind,
                    );
                })
            } else {
                None
            };
        let mut push = ToPush {
            builder: &self.builder,
            accumulator: accumulator_atom,
            push_at,
            allow_this: generator.method.is_some(),
            argc: argc_name,
            parameter_names: &parameter_names,
            parameter_defaults: &parameter_defaults,
            has_rest: rest_name.is_some(),
            raw_args_at,
            raw_args_kind,
            number,
            entry: BTreeSet::new(),
            arrows: 0,
            refused: false,
        };
        push.visit_function_body(&mut body);
        if push.refused {
            return None;
        }
        let entry = std::mem::take(&mut push.entry);
        let mut at_entry = std::vec::Vec::new();
        for read in entry {
            let (ty, value) = self.entry_value(read, generator, &parameter_names, rest_name)?;
            let at = fresh(self.checked);
            let name = self.atom(&read.name(number));
            at_entry.push(self.constant(at, name, ty, value));
        }
        let mut signature = generator.signature.clone();
        let argc_parameter = ParameterSignature {
            ty: ValueType::plain(ScalarKind::Number),
            stable_reference: false,
            never: false,
        };
        if has_arguments {
            signature.parameters.insert(0, argc_parameter);
        }
        let ReturnKind::Value(array) = generator.signature.return_kind else {
            return None;
        };
        let empty = super::neutral_literal::checked_empty_array(
            &self.builder,
            self.checked,
            literal_at,
            generator.array,
        );
        let declaration = self.constant(binding_at, accumulator_atom, array, empty);
        let b = &self.builder;
        let hidden_argc = |name: &'a str| {
            let annotation = super::synthesized_functions::annotation(&argc_parameter, b, None)?;
            Some(FormalParameter::new(
                SPAN,
                oxc_allocator::Vec::new_in(b),
                BindingPattern::new_binding_identifier(Span::new(argc_at, argc_at + 1), name, b),
                Some(annotation),
                None::<oxc_allocator::Box<'a, Expression<'a>>>,
                false,
                None,
                false,
                false,
                b,
            ))
        };
        body.statements.splice(0..0, at_entry);
        body.statements.insert(0, declaration);
        body.statements.push(Statement::new_return_statement(
            SPAN,
            Some(Expression::new_identifier(SPAN, accumulator_atom, b)),
            b,
        ));
        self.checked.host_calls.array_push_calls.insert(
            typeudon_frontend_registration::site::Site::synthetic(push_at, push_at + 1),
        );
        extract_classes(
            self.allocator,
            &mut body.statements,
            &mut self.hoisted,
            self.kept,
        );
        let name_atom = self.atom(&name);
        if let Some((method, class)) = &generator.method {
            let mut member: MethodDefinition<'a> = method.clone_in(self.allocator);
            if let Some(name) = argc_name {
                member.value.params.items.insert(0, hidden_argc(name)?);
            }
            member.key = PropertyKey::StaticIdentifier(oxc_allocator::Box::new_in(
                IdentifierName::new(Span::new(start, start + 1), name_atom, b),
                b,
            ));
            member.span = Span::new(start, start + 1);
            member.value.span = Span::new(start, start + 1);
            member.value.generator = false;
            member.value.return_type = None;
            member.value.body = Some(oxc_allocator::Box::new_in(body, b));
            self.checked
                .project_calls
                .method_signatures
                .insert(SourceOffset(start), signature.clone());
            self.members.push((
                *class,
                ClassElement::MethodDefinition(oxc_allocator::Box::new_in(member, b)),
            ));
        } else {
            let id = BindingIdentifier::new(Span::new(start, start), name_atom, b);
            let mut params = function.params.clone_in(self.allocator);
            if let Some(name) = argc_name {
                params.items.insert(0, hidden_argc(name)?);
            }
            let statement = Statement::new_function_declaration(
                SPAN,
                FunctionType::FunctionDeclaration,
                Some(id),
                false,
                false,
                false,
                None::<oxc_allocator::Box<'a, TSTypeParameterDeclaration<'a>>>,
                None::<oxc_allocator::Box<'a, TSThisParameter<'a>>>,
                params,
                None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
                Some(oxc_allocator::Box::new_in(body, b)),
                b,
            );
            self.bindings
                .synthesized_functions
                .insert(SourceOffset(start), signature.clone());
            self.written.push(statement);
        }
        self.helper_copies.push(HelperCopy {
            start,
            accumulator: accumulator.clone(),
            push_at,
        });
        Some(Helper {
            name,
            start,
            argc: has_arguments,
        })
    }

    /// What a constant of the entry holds, with its type.
    fn entry_value(
        &mut self,
        read: EntryRead,
        generator: &Generator<'a>,
        parameters: &[&'a str],
        rest: Option<&'a str>,
    ) -> Option<(ValueType, Expression<'a>)> {
        let typed = |at: usize| generator.signature.parameters.get(at).map(|one| one.ty);
        let named = |name: &'a str| Expression::new_identifier(SPAN, name, &self.builder);
        match read {
            EntryRead::Parameter(at) => Some((typed(at)?, named(parameters.get(at)?))),
            EntryRead::Rest => {
                let ty = typed(parameters.len())?;
                // Why not always a copy: it would lose what the analyses know of the elements.
                let body = generator.function.body.as_ref()?;
                let rest_binding = generator.function.params.rest.as_ref().and_then(|rest| {
                    let BindingPattern::BindingIdentifier(id) = &rest.rest.argument else {
                        return None;
                    };
                    id.symbol_id.get()
                });
                if rest_binding
                    .is_some_and(|symbol| !may_write(body, symbol, self.scoping, self.checked))
                {
                    return Some((ty, named(rest?)));
                }
                // Why `slice` and not a spread: a spread is refused for elements that may be
                // `undefined`, which the array cannot tell from holes. A rest array has none.
                let array = named(rest?);
                Some((ty, self.slice_call(array)))
            }
        }
    }

    /// `array.slice()`.
    fn slice_call(&mut self, array: Expression<'a>) -> Expression<'a> {
        let at = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 2;
        let callee = Expression::new_static_member_expression(
            Span::new(at, at + 1),
            array,
            IdentifierName::new(Span::new(at + 1, at + 2), "slice", &self.builder),
            false,
            &self.builder,
        );
        if let Expression::StaticMemberExpression(member) = &callee {
            self.checked.host_calls.array_slice_calls.insert(
                typeudon_frontend_registration::site::Site::of_oxc(member.as_ref()),
            );
        }
        Expression::new_call_expression(
            Span::new(at, at + 2),
            callee,
            None::<oxc_allocator::Box<'a, TSTypeParameterInstantiation<'a>>>,
            oxc_allocator::Vec::new_in(&self.builder),
            false,
            &self.builder,
        )
    }

    /// `const name = value;` of a name that no node of the source has.
    fn constant(
        &mut self,
        at: u32,
        name: &'a str,
        ty: ValueType,
        value: Expression<'a>,
    ) -> Statement<'a> {
        self.checked.locals.local_types.insert(
            typeudon_frontend_registration::site::Site::synthetic(at, at + 1),
            ty,
        );
        let b = &self.builder;
        Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            oxc_allocator::Vec::from_array_in(
                [VariableDeclarator::new(
                    SPAN,
                    BindingPattern::new_binding_identifier(Span::new(at, at + 1), name, b),
                    None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
                    Some(value),
                    false,
                    b,
                )],
                b,
            ),
            false,
            b,
        )
    }
}

/// What the body reads of `arguments`, kept in a constant where the function starts.
///
/// Why not the parameter itself at the read: the body may assign it or an element of the rest
/// array, which `arguments` does not see in strict code, and another variable may have its name
/// there.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum EntryRead {
    Parameter(usize),
    /// The rest array, or a copy of it where the body may write its elements.
    Rest,
}

impl EntryRead {
    /// The name of the constant in the function with `number`.
    fn name(self, number: usize) -> String {
        match self {
            Self::Parameter(at) => format!("{PREFIX}{number}_p{at}"),
            Self::Rest => format!("{PREFIX}{number}_r"),
        }
    }
}

/// The body of a generator written as that of a function that pushes what it yields.
struct ToPush<'x, 'a> {
    builder: &'x AstBuilder<'a>,
    accumulator: &'a str,
    /// Where the name of the `push` starts: no node of the source has it.
    push_at: u32,
    allow_this: bool,
    /// The hidden leading parameter that holds the number of arguments of the call.
    argc: Option<&'a str>,
    parameter_names: &'x [&'a str],
    parameter_defaults: &'x [bool],
    has_rest: bool,
    /// The synthetic span and element kind of the array `arguments[i]` reads for a dynamic index.
    raw_args_at: u32,
    raw_args_kind: Option<ArrayElementKind>,
    /// The number in the names of the function.
    number: usize,
    /// The constants that the reads of `arguments` need.
    entry: BTreeSet<EntryRead>,
    /// How many arrows the visit is inside of: a `return` there is not the generator's.
    arrows: usize,
    refused: bool,
}

/// Whether the body reads `arguments` of the generator (an arrow keeps it, a nested function has
/// its own).
fn uses_arguments(body: &FunctionBody<'_>) -> bool {
    struct Uses(bool);
    impl<'a> Visit<'a> for Uses {
        fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
            if identifier.name == Ident::from("arguments") {
                self.0 = true;
            }
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_class(&mut self, _: &Class<'a>) {}
    }
    let mut uses = Uses(false);
    uses.visit_function_body(body);
    uses.0
}

impl<'a> ToPush<'_, 'a> {
    fn read(&self) -> Expression<'a> {
        Expression::new_identifier(SPAN, self.accumulator, self.builder)
    }
}

impl<'a> ToPush<'_, 'a> {
    fn undefined(&self, span: Span) -> Expression<'a> {
        // Why `void 0`: a local or parameter could be named `undefined`.
        Expression::new_unary_expression(
            span,
            UnaryOperator::Void,
            Expression::new_numeric_literal(span, 0.0, None, NumberBase::Decimal, self.builder),
            self.builder,
        )
    }

    fn push_call(&self, span: Span, argument: Expression<'a>) -> Expression<'a> {
        let callee = Expression::new_static_member_expression(
            span,
            self.read(),
            IdentifierName::new(
                Span::new(self.push_at, self.push_at + 1),
                "push",
                self.builder,
            ),
            false,
            self.builder,
        );
        Expression::new_call_expression(
            span,
            callee,
            None::<oxc_allocator::Box<'a, TSTypeParameterInstantiation<'a>>>,
            oxc_allocator::Vec::from_array_in([Argument::from(argument)], self.builder),
            false,
            self.builder,
        )
    }

    fn plain(&self, name: &'a str) -> Expression<'a> {
        Expression::new_identifier(SPAN, name, self.builder)
    }

    /// The value of `arguments[expression]` for a generator whose parameters have no default
    /// initializers: the parameter for a fixed position, the rest array's element beyond them.
    fn arguments_index(&mut self, index: &Expression<'a>) -> Option<Expression<'a>> {
        let index = match index.without_parentheses() {
            Expression::NumericLiteral(literal)
                if literal.value >= 0.0 && literal.value.fract() == 0.0 =>
            {
                literal.value as usize
            }
            Expression::Identifier(identifier) => {
                return self.arguments_dynamic_index(identifier.name.as_str());
            }
            _ => return None,
        };
        self.arguments_constant_index(index)
    }

    fn at_entry(&mut self, read: EntryRead) -> Expression<'a> {
        self.entry.insert(read);
        self.plain(self.atom(&read.name(self.number)))
    }

    fn arguments_constant_index(&mut self, index: usize) -> Option<Expression<'a>> {
        if index < self.parameter_names.len() {
            if self.parameter_defaults.get(index).copied().unwrap_or(false) {
                return None;
            }
            return Some(self.at_entry(EntryRead::Parameter(index)));
        }
        if !self.has_rest {
            return None;
        }
        let offset = index.checked_sub(self.parameter_names.len())?;
        let object = self.at_entry(EntryRead::Rest);
        let key = Expression::new_numeric_literal(
            SPAN,
            offset as f64,
            None,
            NumberBase::Decimal,
            self.builder,
        );
        Some(Expression::new_computed_member_expression(
            SPAN,
            object,
            key,
            false,
            self.builder,
        ))
    }

    /// `arguments[i]` for a local variable `i`: compare it against each fixed position. The read
    /// of the local has no effect, so reading it in each comparison is the same value; a call or
    /// other expression that could have an effect is refused.
    fn arguments_dynamic_index(&mut self, index_name: &str) -> Option<Expression<'a>> {
        if self.parameter_defaults.iter().any(|default| *default) {
            return None;
        }
        if !self.has_rest {
            self.raw_args_kind?;
            let count = self.parameter_names.len();
            let mut elements = oxc_allocator::Vec::with_capacity_in(count, self.builder);
            for at in 0..count {
                elements.push(self.at_entry(EntryRead::Parameter(at)).into());
            }
            let literal = Expression::new_array_expression(
                Span::new(self.raw_args_at, self.raw_args_at + 1),
                elements,
                self.builder,
            );
            let key = self.plain(self.atom(index_name));
            return Some(Expression::new_computed_member_expression(
                SPAN,
                literal,
                key,
                false,
                self.builder,
            ));
        }
        let mut fallback = {
            let count = self.parameter_names.len() as f64;
            let object = self.at_entry(EntryRead::Rest);
            let key = Expression::new_binary_expression(
                SPAN,
                self.plain(self.atom(index_name)),
                BinaryOperator::Subtraction,
                Expression::new_numeric_literal(
                    SPAN,
                    count,
                    None,
                    NumberBase::Decimal,
                    self.builder,
                ),
                self.builder,
            );
            Expression::new_computed_member_expression(SPAN, object, key, false, self.builder)
        };
        for position in (0..self.parameter_names.len()).rev() {
            let test = Expression::new_binary_expression(
                SPAN,
                self.plain(self.atom(index_name)),
                BinaryOperator::StrictEquality,
                Expression::new_numeric_literal(
                    SPAN,
                    position as f64,
                    None,
                    NumberBase::Decimal,
                    self.builder,
                ),
                self.builder,
            );
            let value = self.at_entry(EntryRead::Parameter(position));
            fallback =
                Expression::new_conditional_expression(SPAN, test, value, fallback, self.builder);
        }
        Some(fallback)
    }

    fn atom(&self, name: &str) -> &'a str {
        self.builder.allocator().alloc_str(name)
    }

    /// The expression a `yield` evaluates to in a collection: its value is pushed, and the
    /// resume value is `undefined`, as a collection never passes a value to `next`.
    fn yield_value(&mut self, span: Span, argument: Option<Expression<'a>>) -> Expression<'a> {
        let value = match argument {
            Some(mut value) => {
                self.visit_expression(&mut value);
                value
            }
            None => self.undefined(span),
        };
        let call = self.push_call(span, value);
        Expression::new_unary_expression(span, UnaryOperator::Void, call, self.builder)
    }
}

impl<'a> ToPush<'_, 'a> {
    fn arguments_read(&mut self, expression: &Expression<'a>) -> Option<Expression<'a>> {
        let (length, index) = match expression {
            Expression::StaticMemberExpression(member)
                if !member.optional
                    && member.property.name == Ident::from("length")
                    && matches!(&member.object, Expression::Identifier(id) if id.name == Ident::from("arguments")) =>
            {
                (true, None)
            }
            Expression::ComputedMemberExpression(member)
                if !member.optional
                    && matches!(&member.object, Expression::Identifier(id) if id.name == Ident::from("arguments")) =>
            {
                (
                    false,
                    Some(member.expression.clone_in(self.builder.allocator())),
                )
            }
            _ => return None,
        };
        if length {
            return self.argc.map(|name| self.plain(name)).or_else(|| {
                self.refused = true;
                Some(self.undefined(SPAN))
            });
        }
        let index = index?;
        match self.arguments_index(&index) {
            Some(value) => Some(value),
            None => {
                self.refused = true;
                Some(self.undefined(SPAN))
            }
        }
    }
}

impl<'a> VisitMut<'a> for ToPush<'_, 'a> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        match statement {
            Statement::ExpressionStatement(each)
                if matches!(each.expression, Expression::YieldExpression(_)) =>
            {
                let placeholder = Expression::new_null_literal(SPAN, self.builder);
                let Expression::YieldExpression(yielded) =
                    std::mem::replace(&mut each.expression, placeholder)
                else {
                    unreachable!()
                };
                let mut yielded = yielded.unbox();
                if yielded.delegate {
                    walk_mut::walk_yield_expression(self, &mut yielded);
                    each.expression = Expression::YieldExpression(oxc_allocator::Box::new_in(
                        yielded,
                        self.builder,
                    ));
                    return;
                }
                let value = match yielded.argument {
                    Some(mut value) => {
                        self.visit_expression(&mut value);
                        value
                    }
                    None => self.undefined(each.span),
                };
                each.expression = self.push_call(each.span, value);
            }
            Statement::ReturnStatement(each) if self.arrows == 0 => {
                let mut statements = oxc_allocator::Vec::new_in(self.builder);
                if let Some(mut value) = each.argument.take() {
                    // The returned completion value is not part of the array. The delegation pass
                    // writes a `yield*` here as a forwarding loop.
                    self.visit_expression(&mut value);
                    statements.push(Statement::new_expression_statement(
                        value.span(),
                        value,
                        self.builder,
                    ));
                }
                statements.push(Statement::new_return_statement(
                    each.span,
                    Some(self.read()),
                    self.builder,
                ));
                *statement = Statement::new_block_statement(SPAN, statements, self.builder);
            }
            _ => walk_mut::walk_statement(self, statement),
        }
    }

    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Some(mut replacement) = self.arguments_read(expression) {
            // Why the span of the read: what the checker says of its value is keyed by it.
            *replacement.span_mut() = expression.span();
            *expression = replacement;
            return;
        }
        match expression {
            Expression::YieldExpression(_) => {
                let placeholder = Expression::new_null_literal(SPAN, self.builder);
                let Expression::YieldExpression(yielded) =
                    std::mem::replace(expression, placeholder)
                else {
                    unreachable!()
                };
                let mut yielded = yielded.unbox();
                if yielded.delegate {
                    walk_mut::walk_yield_expression(self, &mut yielded);
                    *expression = Expression::YieldExpression(oxc_allocator::Box::new_in(
                        yielded,
                        self.builder,
                    ));
                    return;
                }
                let span = yielded.span;
                *expression = self.yield_value(span, yielded.argument);
            }
            Expression::AwaitExpression(_) => self.refused = true,
            Expression::ThisExpression(_) if !self.allow_this => {
                let span = expression.span();
                *expression = self.undefined(span);
            }
            Expression::Identifier(name) if name.name == Ident::from("arguments") => {
                self.refused = true
            }
            _ => walk_mut::walk_expression(self, expression),
        }
    }

    fn visit_function(&mut self, _: &mut Function<'a>, _: oxc_semantic::ScopeFlags) {
        // A nested function has its own `this`, `arguments` and `yield`s; it is copied with the
        // helper body, and the loop copy gives it a fresh identity when the generator is looped.
    }

    fn visit_arrow_function_expression(&mut self, arrow: &mut ArrowFunctionExpression<'a>) {
        // An arrow captures the generator's `this` and `arguments`, so its body is rewritten.
        self.arrows += 1;
        walk_mut::walk_arrow_function_expression(self, arrow);
        self.arrows -= 1;
    }

    fn visit_class(&mut self, _: &mut Class<'a>) {
        // A class body has its own methods and bindings; the general local-class refusal reports
        // the class itself in the lowering.
    }
}

/// The element kind of the array `[p0, p1, ...]` that holds the fixed arguments of a call, when
/// their types join to an element kind the array representation has.
fn joined_parameter_kind(generator: &Generator<'_>, count: usize) -> Option<ArrayElementKind> {
    let mut joined: Option<ValueType> = None;
    for parameter in generator.signature.parameters.iter().take(count) {
        joined = Some(match joined {
            Some(previous) => previous.join(parameter.ty).ok()?,
            None => parameter.ty,
        });
    }
    let joined = joined?;
    match joined.payload? {
        PayloadKind::Scalar(kind) => Some(if joined.null || joined.undefined {
            ArrayElementKind::NullableScalar(kind)
        } else {
            ArrayElementKind::Scalar(kind)
        }),
        PayloadKind::Mixed(kinds) => Some(if joined.null || joined.undefined {
            ArrayElementKind::NullableMixed(kinds)
        } else {
            ArrayElementKind::Mixed(kinds)
        }),
        PayloadKind::Object(shape) => Some(ArrayElementKind::record_value_kind(
            shape,
            joined.null,
            joined.undefined,
        )),
        PayloadKind::View(view) => Some(if joined.null {
            ArrayElementKind::NullableView(view)
        } else {
            ArrayElementKind::View(view)
        }),
        PayloadKind::Native(NativeKind::External(class)) => Some(if joined.null {
            ArrayElementKind::NullableExternal(class)
        } else {
            ArrayElementKind::External(class)
        }),
        PayloadKind::Native(kind @ (NativeKind::Vector3 | NativeKind::Vector2)) => {
            Some(ArrayElementKind::Vector(kind))
        }
        PayloadKind::TypedArray(kind) => Some(ArrayElementKind::TypedArray(kind)),
        PayloadKind::List(kind) => Some(ArrayElementKind::list_value_kind(
            kind,
            joined.null,
            joined.undefined,
        )),
        PayloadKind::Array(inner) => {
            let array = inner.nested(1)?;
            Some(if joined.null {
                array.with_nullable_outer()?
            } else {
                array
            })
        }
        _ => None,
    }
}

/// Whether a callback method leaves its array as it is: it is no sort, and its callback, an arrow
/// written in place, takes too few parameters to receive the array.
fn keeps_array(method: ArrayCallbackMethod, call: &CallExpression<'_>) -> bool {
    let before_array = match method {
        ArrayCallbackMethod::Join => return true,
        ArrayCallbackMethod::Sort => return false,
        ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight => 3,
        ArrayCallbackMethod::ForEach
        | ArrayCallbackMethod::Some
        | ArrayCallbackMethod::Every
        | ArrayCallbackMethod::Filter
        | ArrayCallbackMethod::FindIndex
        | ArrayCallbackMethod::Find
        | ArrayCallbackMethod::Map
        | ArrayCallbackMethod::FlatMap => 2,
    };
    // Why the body need not be asked: a write in it names the array, and counts like any other.
    matches!(call.arguments.first(), Some(Argument::ArrowFunctionExpression(arrow))
        if arrow.params.rest.is_none() && arrow.params.items.len() <= before_array)
}

/// Whether the body may write an element of the array bound by `symbol`, or hand the array to
/// something that may. Every use of this binding counts, and only the ones that
/// read an element or the length, iterate or destructure the array, or call a method that only
/// reads it are told apart.
fn may_write(
    body: &FunctionBody<'_>,
    symbol: SymbolId,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> bool {
    struct Uses<'n> {
        symbol: SymbolId,
        scoping: &'n Scoping,
        checked: &'n CheckedSource,
        all: usize,
        reads: usize,
        unknown: bool,
    }
    impl Uses<'_> {
        fn is_binding(&self, id: &IdentifierReference<'_>) -> bool {
            id.reference_id.get().is_some_and(|reference| {
                self.scoping.get_reference(reference).symbol_id() == Some(self.symbol)
            })
        }
        fn is_array(&self, expression: &Expression<'_>) -> bool {
            matches!(expression, Expression::Identifier(id) if self.is_binding(id))
        }
        fn is_member(&self, expression: &Expression<'_>) -> bool {
            expression
                .as_member_expression()
                .is_some_and(|member| self.is_array(member.object()))
        }
        /// Whether the call of a method of the array neither writes it nor gives it to a callback.
        fn only_reads(&self, call: &CallExpression<'_>) -> bool {
            let Expression::StaticMemberExpression(member) = call.callee.without_parentheses()
            else {
                return false;
            };
            let site = typeudon_frontend_registration::site::Site::of_oxc(member);
            let calls = &self.checked.host_calls;
            calls.array_join_calls.contains(&site)
                || calls.array_slice_calls.contains(&site)
                || calls.array_includes_calls.contains(&site)
                || calls.array_index_of_calls.contains(&site)
                || calls.array_last_index_of_calls.contains(&site)
                || calls.array_at_calls.contains_key(&site)
                || calls
                    .array_callback_calls
                    .get(&site)
                    .is_some_and(|callback| keeps_array(callback.method, call))
        }
    }
    impl<'a> Visit<'a> for Uses<'_> {
        fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
            // The original generator clone retains the IDs of this semantic generation.
            // A missing reference cannot establish that the array was left alone.
            self.unknown |= id.reference_id.get().is_none();
            self.all += usize::from(self.is_binding(id));
        }
        fn visit_expression(&mut self, expression: &Expression<'a>) {
            self.reads += usize::from(self.is_member(expression));
            walk::walk_expression(self, expression);
        }
        fn visit_unary_expression(&mut self, unary: &UnaryExpression<'a>) {
            let deletes = unary.operator == UnaryOperator::Delete;
            self.all += usize::from(deletes && self.is_member(&unary.argument));
            walk::walk_unary_expression(self, unary);
        }
        fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
            let unknown =
                self.is_member(call.callee.without_parentheses()) && !self.only_reads(call);
            self.all += usize::from(unknown);
            walk::walk_call_expression(self, call);
        }
        fn visit_for_of_statement(&mut self, each: &ForOfStatement<'a>) {
            self.reads += usize::from(self.is_array(&each.right));
            walk::walk_for_of_statement(self, each);
        }
        fn visit_variable_declarator(&mut self, declarator: &VariableDeclarator<'a>) {
            let elements = matches!(&declarator.id, BindingPattern::ArrayPattern(_))
                && declarator
                    .init
                    .as_ref()
                    .is_some_and(|init| self.is_array(init));
            self.reads += usize::from(elements);
            walk::walk_variable_declarator(self, declarator);
        }
        fn visit_spread_element(&mut self, spread: &SpreadElement<'a>) {
            self.reads += usize::from(self.is_array(&spread.argument));
            walk::walk_spread_element(self, spread);
        }
    }
    let mut uses = Uses {
        symbol,
        scoping,
        checked,
        all: 0,
        reads: 0,
        unknown: false,
    };
    uses.visit_function_body(body);
    uses.unknown || uses.all != uses.reads
}

/// Whether a body still holds a delegated `yield*` that the result expansion left as written.
fn has_delegated_yield(body: &FunctionBody<'_>) -> bool {
    struct Yields(bool);
    impl<'a> Visit<'a> for Yields {
        fn visit_yield_expression(&mut self, yielded: &YieldExpression<'a>) {
            if yielded.delegate {
                self.0 = true;
            }
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_class(&mut self, _: &Class<'a>) {}
    }
    let mut yields = Yields(false);
    yields.visit_function_body(body);
    yields.0
}

/// Turns the yields that the loop expansion forwarded into a collecting helper (from a used
/// `yield*` whose result it wrote out) into pushes onto the helper's array.
pub(super) fn expand_copied_delegations<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    copies: &[HelperCopy],
) -> bool {
    if copies.is_empty() {
        return false;
    }
    struct Rewrite<'x, 'a> {
        builder: &'x AstBuilder<'a>,
        accumulator: &'a str,
        push_at: u32,
        rewritten: bool,
    }
    impl<'a> Rewrite<'_, 'a> {
        fn push_call(&self, span: Span, argument: Expression<'a>) -> Expression<'a> {
            let callee = Expression::new_static_member_expression(
                span,
                Expression::new_identifier(SPAN, self.accumulator, self.builder),
                IdentifierName::new(
                    Span::new(self.push_at, self.push_at + 1),
                    "push",
                    self.builder,
                ),
                false,
                self.builder,
            );
            Expression::new_call_expression(
                span,
                callee,
                None::<oxc_allocator::Box<'a, TSTypeParameterInstantiation<'a>>>,
                oxc_allocator::Vec::from_array_in([Argument::from(argument)], self.builder),
                false,
                self.builder,
            )
        }

        fn undefined(&self, span: Span) -> Expression<'a> {
            Expression::new_unary_expression(
                span,
                UnaryOperator::Void,
                Expression::new_numeric_literal(span, 0.0, None, NumberBase::Decimal, self.builder),
                self.builder,
            )
        }

        fn body(&mut self, body: &mut FunctionBody<'a>) {
            if has_delegated_yield(body) {
                return;
            }
            self.visit_function_body(body);
        }
    }
    impl<'a> VisitMut<'a> for Rewrite<'_, 'a> {
        fn visit_statement(&mut self, statement: &mut Statement<'a>) {
            let Statement::ExpressionStatement(each) = statement else {
                walk_mut::walk_statement(self, statement);
                return;
            };
            let span = each.span;
            let Expression::YieldExpression(yielded) = &mut each.expression else {
                walk_mut::walk_statement(self, statement);
                return;
            };
            if yielded.delegate {
                return;
            }
            let argument = match yielded.argument.take() {
                Some(mut value) => {
                    self.visit_expression(&mut value);
                    value
                }
                None => self.undefined(span),
            };
            each.expression = self.push_call(span, argument);
            self.rewritten = true;
        }

        fn visit_expression(&mut self, expression: &mut Expression<'a>) {
            let Expression::YieldExpression(_) = expression else {
                walk_mut::walk_expression(self, expression);
                return;
            };
            let placeholder = Expression::new_null_literal(SPAN, self.builder);
            let Expression::YieldExpression(yielded) = std::mem::replace(expression, placeholder)
            else {
                unreachable!()
            };
            let yielded = yielded.unbox();
            if yielded.delegate {
                *expression =
                    Expression::YieldExpression(oxc_allocator::Box::new_in(yielded, self.builder));
                return;
            }
            let span = yielded.span;
            let argument = match yielded.argument {
                Some(mut value) => {
                    self.visit_expression(&mut value);
                    value
                }
                None => self.undefined(span),
            };
            let call = self.push_call(span, argument);
            *expression =
                Expression::new_unary_expression(span, UnaryOperator::Void, call, self.builder);
            self.rewritten = true;
        }

        fn visit_function(&mut self, _: &mut Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_class(&mut self, _: &mut Class<'a>) {}
    }
    let mut rewritten = false;
    let mut rewrite = |statement: &mut Statement<'a>, copy: &HelperCopy| {
        let body = if let Some(class) = top_level::declared_class_mut(statement) {
            class.body.body.iter_mut().find_map(|element| {
                let ClassElement::MethodDefinition(method) = element else {
                    return None;
                };
                (method.key.span().start == copy.start)
                    .then_some(&mut method.value)
                    .and_then(|value| value.body.as_mut())
            })
        } else {
            top_level::declared_function_mut(statement)
                .filter(|function| {
                    function
                        .id
                        .as_ref()
                        .is_some_and(|id| id.span.start == copy.start)
                })
                .and_then(|function| function.body.as_mut())
        };
        let Some(body) = body else {
            return;
        };
        let accumulator = allocator.alloc_str(&copy.accumulator);
        let mut pass = Rewrite {
            builder: &AstBuilder::new(allocator),
            accumulator,
            push_at: copy.push_at,
            rewritten: false,
        };
        pass.body(body);
        rewritten |= pass.rewritten;
    };
    for statement in &mut program.body {
        for copy in copies {
            rewrite(statement, copy);
        }
    }
    rewritten
}
