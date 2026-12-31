//! The generators whose iterator is resumed outside a loop over its call, and so has to be held as
//! an object: `const it = g(); it.next(); it.next();` resumes the body from places that are not one
//! loop, so the body cannot be written out in the consumer.
//!
//! An iterator is held when a `const` or `let` of one function is initialized by the call, or by a
//! `?:` between such calls, and every reference to it resumes it there or gives it another call: `next`, `return` or `throw` of the default library's iterator
//! interfaces, a `for...of` over it, or a `const` alias used in the same ways. A `const` that only the
//! loop right after it reads holds nothing: the pair is the loop over the call (`Pair`), which the
//! body can be written out in.
//! A closed module function parameter can also hold fresh allocations from one generator.
//! Its activation owns every resumption just as a local holder does.
//! A generator whose body reaches a loop over its own call, or a `yield*` of one, in itself or in a
//! generator it consumes, is held by every such statement, inside it and outside, because writing its
//! body out there would not end.
//!
//! What a class can express (a loop that leaves early, an override of the method, a rebound
//! function) is not decided here: that belongs to the pass that writes the class. The one exception is
//! a method call that may run an override, which is refused before any pass takes a method for it.
use super::called_body::CalledBodies;
use super::library_identity::only_default_library_declarations;
use super::registration::SymbolAt as _;
use super::shared_writes::flow::whole;
use super::this_binding::{self, This};
use super::value_flow::{Sink, sink, write_of};
use super::*;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// The interfaces of the default library whose `next`, `return` and `throw` resume an iterator.
pub(super) const ITERATORS: [&str; 5] = [
    "Generator",
    "Iterator",
    "IterableIterator",
    "IteratorObject",
    "BuiltinIterator",
];

/// The type arguments of `ty`, where it is `Iterable` or one of `ITERATORS` of the default
/// library: what it hands out, then what it returns and what `next` is given, as far as it names
/// them. None for any other type, whose members can name what it hands out in other ways.
pub(super) fn handed_out(checker: &mut Checker, ty: P<Type>) -> Option<Vec<P<Type>>> {
    let symbol = ty.symbol()?;
    let library = std::iter::once("Iterable").chain(ITERATORS).any(|name| {
        checker.get_global_symbol_exported(name, SymbolFlags::Type, None) == Some(symbol)
    });
    (library && ty.object_flags().contains(ObjectFlags::Reference))
        .then(|| crate::type_arguments(checker, ty).to_vec())
}

/// How the held iterators of one generator are used.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Held {
    /// `next(value)`.
    pub sends: bool,
    /// The values that `next(value)` gives, by their end.
    pub given: Vec<u32>,
    /// `return()` or `return(undefined)`.
    pub empty_return: bool,
    /// `return(value)`.
    pub valued_return: bool,
    /// `throw(error)`.
    pub throws: bool,
    /// The `for...of` loops over the iterator, by the end of what they iterate.
    pub loops: Vec<u32>,
}

impl Held {
    /// Whether `return` is called, with a value or without one.
    pub(super) fn closes(&self) -> bool {
        self.empty_return || self.valued_return
    }

    pub(super) fn add(&mut self, other: &Self) {
        self.sends |= other.sends;
        self.given.extend(&other.given);
        self.empty_return |= other.empty_return;
        self.valued_return |= other.valued_return;
        self.throws |= other.throws;
        self.loops.extend(&other.loops);
    }
}

fn shared(statement: P<Node>) -> bool {
    statement
        .modifier_flags()
        .intersects(ModifierFlags::Export | ModifierFlags::Ambient)
}

pub(super) struct Inputs<'a> {
    pub source: &'a str,
    pub bodies: &'a std::collections::HashSet<u32>,
    pub loops: &'a std::collections::HashMap<u32, bool>,
    pub unwinds: &'a HashMap<P<Node>, held_iterators::Unwind>,
}

struct Scan<'a> {
    checker: &'a mut Checker,
    program: &'a tsrs_compiler::Program,
    nodes: &'a [P<Node>],
    held_bodies: Option<Inputs<'a>>,
    calls: CalledBodies,
    entry_names: whole::Names,
    /// The references of each symbol, its declaration name among them.
    references: HashMap<P<tsrs_ast::Symbol>, Vec<P<Node>>>,
    /// What the variable being looked at is assigned.
    assigned: Vec<P<Node>>,
}

/// A generator and a call of it.
pub(super) type Call = (P<Node>, P<Node>);

/// What holds the iterators of a program.
#[derive(Default)]
pub(super) struct Holders {
    /// Each variable that holds an iterator, once for each call that gives it one: the generator,
    /// the declaration, the call and how the program resumes the variable.
    pub variables: Vec<(Call, P<Node>, Held)>,
    /// The generators that each generator consumes in a loop or a `yield*`, directly.
    pub consumed: HashMap<P<Node>, HashSet<P<Node>>>,
    /// Each loop over a call of a generator that reaches itself, or `yield*` of one, with the
    /// generator and the call.
    pub consumers: Vec<Consumer>,
    /// The variables that stand for the loop over their call.
    pub pairs: Vec<Pair>,
    /// Each call of a generator method, with the method.
    pub method_calls: Vec<(P<Node>, P<Node>)>,
    /// The name of a generator method that a call may run an override of.
    pub overridden: Option<String>,
}

#[derive(Clone, Copy)]
pub(super) struct Consumer {
    pub generator: P<Node>,
    pub statement: P<Node>,
    pub call: P<Node>,
}

/// `const it = g(); for (const x of it) body`, where nothing else names `it`.
pub(super) struct Pair {
    /// The name of the variable where it is declared and where the loop reads it.
    pub name: P<Node>,
    pub read: P<Node>,
    /// Whether the loop can have the body of the generator written out in it.
    written_out: bool,
    consumer: Consumer,
    declaration: P<Node>,
}

impl Holders {
    /// `generator` and every generator that it consumes, itself or through another.
    pub fn reached(&self, generator: P<Node>) -> HashSet<P<Node>> {
        let mut reached: HashSet<P<Node>> = HashSet::default();
        let mut pending = vec![generator];
        while let Some(one) = pending.pop() {
            if reached.insert(one) {
                pending.extend(self.consumed.get(&one).into_iter().flatten());
            }
        }
        reached
    }

    fn reaches_itself(&self, generator: P<Node>) -> bool {
        let mut consumed = self.consumed.get(&generator).into_iter().flatten();
        consumed.any(|one| self.reached(*one).contains(&generator))
    }
}

pub(super) fn holders(
    checker: &mut Checker,
    program: &tsrs_compiler::Program,
    nodes: &[P<Node>],
    held_bodies: Option<Inputs<'_>>,
) -> Holders {
    let mut found = Holders::default();
    // Why first: resolving every identifier of a program costs more than a program without a
    // generator should pay.
    if !nodes.iter().any(|node| is_generator(*node)) {
        return found;
    }
    let mut declarations = Vec::new();
    let mut parameters = Vec::new();
    let mut loops = Vec::new();
    let mut calls = Vec::new();
    let has_methods = nodes
        .iter()
        .any(|node| is_generator(*node) && node.kind() == Kind::MethodDeclaration);
    let references = super::source::reference_inventory(checker, nodes, |node| match node.kind() {
        Kind::VariableDeclaration => declarations.push(node),
        Kind::Parameter => parameters.push(node),
        Kind::ForOfStatement | Kind::YieldExpression => loops.push(node),
        Kind::CallExpression if has_methods => calls.push(node),
        _ => {}
    });
    let mut scan = Scan {
        checker,
        program,
        nodes,
        held_bodies,
        calls: CalledBodies::default(),
        entry_names: whole::Names::default(),
        references,
        assigned: Vec::new(),
    };
    let pairs = declarations.iter();
    let mut pairs: Vec<_> = pairs.filter_map(|one| scan.pair(*one)).collect();
    let mut consumers = Vec::new();
    for statement in loops {
        if let Some(call) = delegated(statement)
            && let Some(generator) = scan.called(call)
        {
            consumers.push(Consumer {
                generator,
                statement,
                call,
            });
        }
    }
    for consumer in consumers
        .iter()
        .chain(pairs.iter().map(|pair| &pair.consumer))
    {
        if let Some(home) =
            value_flow::running_code(consumer.statement).filter(|home| is_generator(*home))
        {
            let consumed = found.consumed.entry(home).or_default();
            consumed.insert(consumer.generator);
        }
    }
    let mut recursive: HashMap<P<Node>, bool> = HashMap::default();
    for consumer in consumers
        .iter()
        .chain(pairs.iter().map(|pair| &pair.consumer))
    {
        let generator = consumer.generator;
        recursive
            .entry(generator)
            .or_insert_with(|| found.reaches_itself(generator));
    }
    consumers.retain(|consumer| {
        recursive[&consumer.generator]
            || !scan.is_written_out(consumer.generator, consumer.call, consumer.call)
    });
    pairs.retain(|pair| pair.written_out || recursive[&pair.consumer.generator]);
    for pair in &pairs {
        if recursive[&pair.consumer.generator] {
            consumers.push(pair.consumer);
        }
    }
    for declaration in declarations {
        if pairs.iter().all(|pair| pair.declaration != declaration)
            && let Some((calls, held)) = scan.holder(declaration)
        {
            found.variables.extend(
                calls
                    .into_iter()
                    .map(|call| (call, declaration, held.clone())),
            );
        }
    }
    let mut names = whole::Names::default();
    for parameter in parameters {
        if let Some((calls, held)) = scan.parameter(parameter, &mut names) {
            found.variables.extend(
                calls
                    .into_iter()
                    .map(|call| (call, parameter, held.clone())),
            );
        }
    }
    for &call in &calls {
        if call.as_call_expression().expression().kind() == Kind::PropertyAccessExpression
            && let Some(generator) = scan.called(call)
        {
            found.method_calls.push((call, generator));
        }
    }
    found.overridden = scan.overridden(&calls);
    found.consumers = consumers;
    found.pairs = pairs;
    found
}

/// The name of a method that writes it out: a computed name has none.
pub(super) fn method_name(method: P<Node>) -> Option<&'static str> {
    method
        .name()
        .filter(|name| name.kind() != Kind::ComputedPropertyName)
        .map(|name| name.text())
}

pub fn is_generator(node: P<Node>) -> bool {
    match node.kind() {
        Kind::FunctionDeclaration => node.as_function_declaration().asterisk_token().is_some(),
        Kind::MethodDeclaration => node.as_method_declaration().asterisk_token().is_some(),
        _ => false,
    }
}

/// The name of the generator each call of the program runs, and the class whose instance a `this`
/// it is called on is, by the start of the name its callee ends in. Why not the start of the call: `a().b()` and `a()` start together.
pub fn targets(
    checker: &mut Checker,
    nodes: &[P<Node>],
    calls: &mut CalledBodies,
    source: &str,
) -> (
    HashMap<InstancePosition, InstancePosition>,
    HashMap<InstancePosition, SourceOffset>,
    HashMap<InstancePosition, CopiedGeneratorEntries>,
) {
    let at =
        |position: u32| InstancePosition::authored(tsrs_scanner::skip_trivia(source, position));
    let mut targets = HashMap::default();
    let mut receivers = HashMap::default();
    let mut entries = HashMap::default();
    let mut entry_names = whole::Names::default();
    if !nodes.iter().any(|&node| is_generator(node)) {
        return (targets, receivers, entries);
    }
    for &call in nodes {
        if call.kind() != Kind::CallExpression {
            continue;
        }
        // Why the signature first: most calls run no generator, and the owner reads the program.
        // An overload signature names no body, and its implementation may be a generator.
        let signature = checker.get_resolved_signature_exported(call);
        if !signature
            .declaration()
            .and_then(implementation)
            .is_some_and(is_generator)
        {
            continue;
        }
        let body = calls
            .of(checker, nodes, call)
            .filter(|&body| is_generator(body));
        let Some(callee) = call.expression() else {
            continue;
        };
        let callee = if callee.kind() == Kind::PropertyAccessExpression {
            let access = callee.as_property_access_expression();
            if let This::Instance { class, .. } = this_binding::this_at(access.expression())
                && access.expression().kind() == Kind::ThisKeyword
                && let Some(class) = class.name().and_then(|name| offset_of(name, source))
                && let Some(start) = access.name().global_pos()
            {
                receivers.insert(at(start), SourceOffset(class));
            }
            access.name()
        } else {
            callee
        };
        if let (Some(start), Some(name)) = (callee.global_pos(), body.and_then(|body| body.name()))
            && let Some(name) = name.global_pos()
        {
            targets.insert(at(start), at(name));
            if let Some(body) = body
                && let Some(defaults) = copied_default_entries(
                    checker,
                    body,
                    call,
                    EntryEvidence::Ordinary {
                        nodes,
                        names: &mut entry_names,
                    },
                )
            {
                entries.insert(at(start), defaults);
            }
        }
    }
    (targets, receivers, entries)
}

/// The generator declaration with an actual body that a checked call runs.
fn called_generator(
    checker: &mut Checker,
    nodes: &[P<Node>],
    calls: &mut CalledBodies,
    call: P<Node>,
) -> Option<P<Node>> {
    if call.kind() != Kind::CallExpression
        || call.as_call_expression().question_dot_token().is_some()
    {
        return None;
    }
    let signature = checker.get_resolved_signature_exported(call);
    if !signature
        .declaration()
        .and_then(implementation)
        .is_some_and(is_generator)
    {
        return None;
    }
    calls.of(checker, nodes, call)
}

/// The exact authored non-generic direct generator call used by the inline completed-value
/// expansion. A selected body alone is not evidence that an alias, generic invocation or
/// otherwise held iterator has the same expansion boundary.
pub(super) fn ordinary_direct_generator(
    checker: &mut Checker,
    nodes: &[P<Node>],
    calls: &mut CalledBodies,
    call: P<Node>,
) -> Option<P<Node>> {
    let body = called_generator(checker, nodes, calls, call)?;
    ordinary_generator_identity(checker, call, body).then_some(body)
}

/// The same authored declaration/name identity is required when issuing a
/// printable direct completion receipt. This alone does not prove which body
/// executes; the wider-value walk also selects the actual invocation above.
pub fn ordinary_generator_identity(checker: &mut Checker, call: P<Node>, body: P<Node>) -> bool {
    let (Some(callee), Some(name)) = (call.expression(), body.name()) else {
        return false;
    };
    if call.kind() != Kind::CallExpression
        || call.as_call_expression().question_dot_token().is_some()
        || !body.type_parameters().is_empty()
        || call.as_call_expression().type_arguments().is_some()
    {
        return false;
    }
    let target = if body.kind() == Kind::FunctionDeclaration && callee.kind() == Kind::Identifier {
        callee
    } else if body.kind() == Kind::MethodDeclaration
        && !tsrs_ast::is_static(body)
        && callee.kind() == Kind::PropertyAccessExpression
        && callee
            .as_property_access_expression()
            .question_dot_token()
            .is_none()
        && callee.as_property_access_expression().expression().kind() == Kind::ThisKeyword
        && bound_instance(callee.as_property_access_expression().expression(), body)
    {
        callee.as_property_access_expression().name()
    } else {
        return false;
    };
    checker
        .get_symbol_at_location_exported(target)
        .is_some_and(|symbol| Some(symbol) == checker.get_symbol_at_location_exported(name))
}

/// Whether `this`, the receiver of a call, is an instance of the class that declares `generator`.
fn bound_instance(this: P<Node>, generator: P<Node>) -> bool {
    matches!(
        this_binding::this_at(this),
        This::Instance { class, .. } if generator.parent() == Some(class)
    )
}

/// The formals that can be copied into a direct invocation, without a
/// pattern, rest or optional binding, and its plain actual arguments.
fn copied_parameters(generator: P<Node>, call: P<Node>) -> Option<Vec<P<Node>>> {
    let parameters: Vec<_> = generator
        .parameters()
        .iter()
        .copied()
        .filter(|parameter| !tsrs_ast::is_this_parameter(*parameter))
        .collect();
    if call
        .arguments()
        .iter()
        .any(|argument| argument.kind() == Kind::SpreadElement)
        || parameters.iter().any(|parameter| {
            let declared = parameter.as_parameter_declaration();
            declared.question_token().is_some()
                || declared.dot_dot_dot_token().is_some()
                || parameter
                    .name()
                    .is_none_or(|name| name.kind() != Kind::Identifier)
        })
    {
        return None;
    }
    Some(parameters)
}

/// A written-out plain invocation supplies each formal exactly once.
fn written_out_parameters(generator: P<Node>, call: P<Node>) -> bool {
    copied_parameters(generator, call).is_some_and(|parameters| {
        parameters.len() == call.arguments().len()
            && parameters
                .iter()
                .all(|parameter| parameter.initializer().is_none())
    })
}

/// Ordinary arguments may use an evaluated guard. A class cell moved
/// across activations still needs the independent stable value receipt.
enum EntryEvidence<'a> {
    Ordinary {
        nodes: &'a [P<Node>],
        names: &'a mut whole::Names,
    },
    Captured {
        nodes: &'a [P<Node>],
        names: &'a mut whole::Names,
    },
}

/// An actual selected call has one receipt per formal. Intrinsic undefined
/// has no effect; another definitely-undefined expression still must run.
/// Unknown absence (including a void-returning callable) cannot select a default.
fn copied_default_entries(
    checker: &mut Checker,
    generator: P<Node>,
    call: P<Node>,
    mut evidence: EntryEvidence<'_>,
) -> Option<CopiedGeneratorEntries> {
    let parameters = copied_parameters(generator, call)?;
    let arguments = call.arguments();
    if arguments.len() > parameters.len()
        || !parameters
            .iter()
            .any(|parameter| parameter.initializer().is_some())
    {
        return None;
    }
    let entries = parameters
        .iter()
        .enumerate()
        .map(|(index, parameter)| {
            let default = parameter.initializer().is_some();
            if let Some(initializer) = parameter.initializer() {
                let mut nodes = Vec::new();
                collect_nodes(initializer, &mut nodes);
                // A copied parameter initialization must not observe a later
                // formal before its initialization (or retain that environment).
                for node in nodes {
                    if tsrs_ast::is_function_like(Some(node)) || tsrs_ast::is_class_like(node) {
                        return None;
                    }
                    if node.kind() == Kind::Identifier
                        && checker.symbol_at(node).is_some_and(|symbol| {
                            symbol
                                .declarations()
                                .iter()
                                .any(|declaration| parameters[index..].contains(declaration))
                        })
                    {
                        return None;
                    }
                }
            }
            match arguments.get(index) {
                None => default.then_some(CopiedGeneratorEntry::Default),
                Some(_) if !default => Some(CopiedGeneratorEntry::Supplied),
                Some(argument) => {
                    let argument = tsrs_ast::skip_parentheses(*argument);
                    if argument.kind() == Kind::Identifier
                        && checker
                            .symbol_at(argument)
                            .is_some_and(|symbol| checker.is_undefined_symbol(symbol))
                    {
                        Some(CopiedGeneratorEntry::Default)
                    } else {
                        match &mut evidence {
                            EntryEvidence::Ordinary { nodes, names } => evaluated_default_entry(
                                checker, nodes, names, argument,
                            )
                            .or_else(|| {
                                use super::evaluation::{Presence, presence_at};
                                Some(match presence_at(checker, argument)? {
                                    Presence::Undefined => {
                                        CopiedGeneratorEntry::EvaluateThenDefault
                                    }
                                    Presence::Defined => CopiedGeneratorEntry::Supplied,
                                })
                            }),
                            EntryEvidence::Captured { nodes, names } => {
                                let entry =
                                    default_entry_type(checker.get_type_at_location(argument))?;
                                (evaluated_default_entry(checker, nodes, names, argument)
                                    == Some(entry))
                                .then_some(entry)
                            }
                        }
                    }
                }
            }
        })
        .collect::<Option<Vec<_>>>()?;
    Some(CopiedGeneratorEntries {
        supplied: arguments.len(),
        entries,
    })
}

fn default_entry_type(ty: P<super::Type>) -> Option<CopiedGeneratorEntry> {
    if nullability::is_undefined(ty) {
        Some(CopiedGeneratorEntry::EvaluateThenDefault)
    } else if !nullability::may_be_undefined(ty) {
        Some(CopiedGeneratorEntry::Supplied)
    } else {
        None
    }
}

/// The actual argument value, not the checker's transient narrowing. A
/// private unassigned initialized local may retain a more exact value than its
/// declared union. The same indexed lexical census that proves stable receiver
/// identity authenticates each such read; parameters cannot use a default as
/// their actual initializer. Evaluation of the original argument is retained.
fn evaluated_default_entry(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut whole::Names,
    mut value: P<Node>,
) -> Option<CopiedGeneratorEntry> {
    let mut seen = HashSet::default();
    loop {
        value = tsrs_ast::skip_parentheses(value);
        let declared = super::declared_types::declared_value(checker, value);
        let written = super::held_literal::written_nullish_value(checker, value);
        if written == Some(super::held_literal::Nullish::Undefined) {
            return Some(CopiedGeneratorEntry::EvaluateThenDefault);
        }
        if let Some(entry) = declared.and_then(default_entry_type) {
            return Some(entry);
        }
        if written == Some(super::held_literal::Nullish::Null)
            || super::held_literal::held_choices(checker, value)
                .is_some_and(|values| !values.is_empty())
        {
            return Some(CopiedGeneratorEntry::Supplied);
        }
        let symbol = whole::stable_read_binding(checker, nodes, names, value)?;
        let declaration = symbol.value_declaration()?;
        if declaration.kind() != Kind::VariableDeclaration || !seen.insert(declaration) {
            return None;
        }
        value = declaration.initializer()?;
    }
}

/// The generator owning the cell may also have independently proved held
/// entrances. Each generator enclosing a copied loop must itself be copied
/// on every path, all the way out to an ordinary caller.
pub fn closed_capture_activation(
    checker: &mut Checker,
    program: &tsrs_compiler::Program,
    nodes: &[P<Node>],
    generator: P<Node>,
    references: &source::SymbolReferences,
) -> bool {
    let held = holders(checker, program, nodes, None);
    let mut calls = CalledBodies::default();
    let mut entry_names = whole::Names::default();
    let mut required = HashSet::default();
    let mut checked = HashSet::default();
    let mut pending = vec![generator];
    while let Some(current) = pending.pop() {
        // Shared callers can occur on several paths. The holder census
        // distinguishes those joins from cycles that cannot be written out.
        if !checked.insert(current) {
            continue;
        }
        if held.reaches_itself(current)
            || !capture_callers(
                checker,
                nodes,
                current,
                references,
                &mut calls,
                |checker, call, home| {
                    // Every authenticated direct loop needs the same checked
                    // per-formal entry receipt. A nested generator home must
                    // in turn prove every enclosing activation below; a held
                    // or unresolved source entrance cannot assume that proof.
                    // The existing generator planner may retain steps after
                    // class relocation, but defaults still precede the fresh cell.
                    if !written_out_parameters(current, call)
                        && !(home.is_some()
                            && copied_default_entries(
                                checker,
                                current,
                                call,
                                EntryEvidence::Captured {
                                    nodes,
                                    names: &mut entry_names,
                                },
                            )
                            .is_some())
                    {
                        return false;
                    }
                    if let Some(home) = home {
                        if value_flow::is_generator(home) {
                            pending.push(home);
                        }
                    } else {
                        required.insert(call);
                    }
                    true
                },
            )
        {
            return false;
        }
    }
    // Only an entrance of the original owner can discharge a held use.
    for ((body, entrance), declaration, _) in held.variables {
        if body == generator
            && declaration.kind() == Kind::VariableDeclaration
            && !value_flow::running_code(declaration).is_some_and(|home| {
                is_generator(home) || home.modifier_flags().contains(ModifierFlags::Async)
            })
        {
            required.remove(&entrance);
        }
    }
    required.is_empty()
}

pub fn capture_callers(
    checker: &mut Checker,
    nodes: &[P<Node>],
    generator: P<Node>,
    references: &source::SymbolReferences,
    calls: &mut CalledBodies,
    mut accepts: impl FnMut(&mut Checker, P<Node>, Option<P<Node>>) -> bool,
) -> bool {
    let Some(name) = generator.name() else {
        return false;
    };
    let Some(symbol) = checker.symbol_at(name) else {
        return false;
    };
    if generator.kind() != Kind::FunctionDeclaration
        || !generator
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::SourceFile)
        || shared(generator)
        || symbol.declarations() != [generator]
    {
        return false;
    }
    let Some(uses) = references.get(&symbol) else {
        return false;
    };
    let mut seen = false;
    for &reference in uses {
        if reference == name {
            continue;
        }
        let Sink::Callee(call) = sink(reference) else {
            return false;
        };
        if call.kind() != Kind::CallExpression
            || ordinary_direct_generator(checker, nodes, calls, call) != Some(generator)
        {
            return false;
        }
        let home = if let Sink::Iterated(loop_) = sink(call)
            && loop_.kind() == Kind::ForOfStatement
            && loop_.as_for_in_or_of_statement().await_modifier().is_none()
            && delegated(loop_) == Some(call)
            && let Some(home) = value_flow::running_code(loop_)
            && !home.modifier_flags().contains(ModifierFlags::Async)
        {
            Some(home)
        } else {
            None
        };
        if !accepts(checker, call, home) {
            return false;
        }
        seen = true;
    }
    seen
}

impl Scan<'_> {
    fn called(&mut self, call: P<Node>) -> Option<P<Node>> {
        called_generator(self.checker, self.nodes, &mut self.calls, call)
    }

    /// The name of a generator method that one of `calls` may run an override of. Why of every
    /// member call, held or not and however the callee is wrapped: which method runs is known only
    /// at run time, and every later stage takes the one the checker resolves.
    fn overridden(&mut self, calls: &[P<Node>]) -> Option<String> {
        calls.iter().find_map(|&call| {
            let callee = tsrs_ast::skip_outer_expressions(
                call.as_call_expression().expression(),
                tsrs_ast::OuterExpressionKinds::All,
            );
            if !matches!(
                callee.kind(),
                Kind::PropertyAccessExpression | Kind::ElementAccessExpression
            ) {
                return None;
            }
            let method = self
                .checker
                .get_resolved_signature_exported(call)
                .declaration()
                .and_then(implementation)?;
            if method.kind() != Kind::MethodDeclaration || !is_generator(method) {
                return None;
            }
            let name = method_name(method)?;
            self.calls
                .of(self.checker, self.nodes, call)
                .is_none()
                .then(|| name.to_owned())
        })
    }

    /// The pair that `declaration` starts. Why right after it: nothing runs between the call and the
    /// loop then, so the arguments are evaluated at the same point.
    fn pair(&mut self, declaration: P<Node>) -> Option<Pair> {
        let name = declaration
            .name()
            .filter(|name| name.kind() == Kind::Identifier)?;
        let call = declaration.initializer()?;
        let list = declaration.parent()?;
        let statement = list.parent()?;
        if !tsrs_ast::is_var_const(declaration)
            || statement.kind() != Kind::VariableStatement
            || shared(statement)
            || list
                .as_variable_declaration_list()
                .declarations()
                .nodes()
                .len()
                != 1
        {
            return None;
        }
        let around = statement.parent()?;
        if !matches!(
            around.kind(),
            Kind::Block | Kind::SourceFile | Kind::CaseClause | Kind::DefaultClause
        ) {
            return None;
        }
        let statements = around.statements();
        let at = statements.iter().position(|one| *one == statement)?;
        let looped = *statements.get(at + 1)?;
        if looped.kind() != Kind::ForOfStatement {
            return None;
        }
        let head = looped.as_for_in_or_of_statement();
        let read = tsrs_ast::skip_parentheses(head.expression());
        let generator = self.called(call)?;
        let symbol = self.checker.get_symbol_at_location_exported(name)?;
        let written_out = self.is_written_out(generator, call, read);
        let references = self.references.get(&symbol)?;
        // Why only written out under `for await`: the lowering has no waits for a loop over the
        // class of a held iterator.
        if head.await_modifier().is_some() && !written_out
            || !references.contains(&read)
            || references.iter().any(|one| *one != name && *one != read)
            || self.shadows(head.initializer(), call)
        {
            return None;
        }
        Some(Pair {
            name,
            read,
            written_out,
            consumer: Consumer {
                generator,
                statement: looped,
                call,
            },
            declaration,
        })
    }

    /// Whether the head of a loop is no declaration, or declares a name that `call` reads: the call
    /// would name the variable of the loop there.
    fn shadows(&mut self, head: P<Node>, call: P<Node>) -> bool {
        if head.kind() != Kind::VariableDeclarationList {
            return true;
        }
        let mut declared = Vec::new();
        collect_nodes(head, &mut declared);
        let mut read = Vec::new();
        collect_nodes(call, &mut read);
        declared
            .into_iter()
            .filter(|node| {
                matches!(
                    node.kind(),
                    Kind::VariableDeclaration | Kind::BindingElement
                )
            })
            .filter_map(|node| node.name().filter(|name| name.kind() == Kind::Identifier))
            .any(|name| {
                let outer = self.checker.resolve_name_exported(
                    name.text(),
                    call,
                    SymbolFlags::Value,
                    false,
                );
                outer
                    .and_then(|outer| self.references.get(&outer))
                    .is_some_and(|references| references.iter().any(|one| read.contains(one)))
            })
    }

    /// Whether a loop over `call` may be written out where it stands (`tsnormalize/generator_loops`):
    /// a call that gives each parameter, all plain names, one argument, of a function, of a method
    /// through a `this` that is an instance of its class, or of a static one by the name of the
    /// class inside it.
    fn is_written_out(&mut self, generator: P<Node>, call: P<Node>, operand: P<Node>) -> bool {
        let retains_held = self.held_bodies.as_ref().is_none_or(|inputs| {
            generator
                .name()
                .and_then(|name| offset_of(name, inputs.source))
                .is_some_and(|start| inputs.bodies.contains(&start))
        });
        // The consumer must stay outside any activation that can resume
        // while closing. Only a checked synchronous iterator loop can take
        // the held route. Other consumers keep the expansion's proofs.
        if retains_held
            && self.held_bodies.as_ref().is_some_and(|inputs| {
                inputs.unwinds.get(&generator) == Some(&held_iterators::Unwind::Resumable)
                    && operand
                        .global_end()
                        .is_some_and(|end| inputs.loops.contains_key(&end))
            })
        {
            return false;
        }
        if !written_out_parameters(generator, call)
            && (retains_held
                || copied_default_entries(
                    self.checker,
                    generator,
                    call,
                    EntryEvidence::Ordinary {
                        nodes: self.nodes,
                        names: &mut self.entry_names,
                    },
                )
                .is_none())
        {
            return false;
        }
        let callee = call.as_call_expression().expression();
        if callee.kind() != Kind::PropertyAccessExpression {
            return true;
        }
        let receiver = callee.as_property_access_expression().expression();
        let class = generator.parent();
        if receiver.kind() == Kind::ThisKeyword {
            return bound_instance(receiver, generator);
        }
        let named = self.checker.get_symbol_at_location_exported(receiver);
        let mut around = call.parent();
        while let Some(node) = around
            && !tsrs_ast::is_class_like(node)
        {
            around = node.parent();
        }
        around.is_some()
            && around == class
            && named.is_some_and(|named| around.is_some_and(|c| named.declarations().contains(&c)))
    }

    /// The calls of generators that give `value`, each with its generator, or `None` where it may
    /// be anything else.
    fn made(&mut self, value: P<Node>, calls: &mut Vec<Call>) -> Option<()> {
        let value = tsrs_ast::skip_parentheses(value);
        if value.kind() == Kind::ConditionalExpression {
            let choice = value.as_conditional_expression();
            self.made(choice.when_true(), calls)?;
            return self.made(choice.when_false(), calls);
        }
        calls.push((self.called(value)?, value));
        Some(())
    }

    /// An ordinary parameter has a concrete iterator only when every entrance
    /// supplies one generator's allocations and the activation retains none.
    fn parameter(
        &mut self,
        parameter: P<Node>,
        names: &mut whole::Names,
    ) -> Option<(Vec<Call>, Held)> {
        let owner = parameter.parent()?;
        if owner.kind() != Kind::FunctionDeclaration
            || !owner.type_parameters().is_empty()
            || parameter.initializer().is_some()
        {
            return None;
        }
        let name = parameter
            .name()
            .filter(|node| node.kind() == Kind::Identifier)?;
        let symbol = self.checker.symbol_at(name)?;
        let ty = self.checker.get_type_of_symbol_exported(symbol);
        handed_out(self.checker, ty)?;
        if !only_default_library_declarations(self.program, ty.symbol()?.declarations()) {
            return None;
        }
        let (_, arguments) =
            whole::tag_parameter_arguments_direct(self.checker, self.nodes, names, parameter)?;
        let mut calls = Vec::new();
        for argument in arguments {
            let call = tsrs_ast::skip_parentheses(argument);
            let generator =
                ordinary_direct_generator(self.checker, self.nodes, &mut self.calls, call)?;
            if calls.first().is_some_and(|&(other, _)| generator != other) {
                return None;
            }
            calls.push((generator, call));
        }
        self.assigned.clear();
        let mut held = Held::default();
        (self.resumed(symbol, name, Some(owner), &mut held) && self.assigned.is_empty())
            .then_some((calls, held))
    }

    /// The calls that give the variable of `declaration` an iterator, and how it is resumed.
    fn holder(&mut self, declaration: P<Node>) -> Option<(Vec<Call>, Held)> {
        let name = declaration
            .name()
            .filter(|name| name.kind() == Kind::Identifier)?;
        let list = declaration.parent()?;
        if !tsrs_ast::is_var_const(declaration)
            && !list.flags().intersects(tsrs_ast::NodeFlags::Let)
        {
            return None;
        }
        let statement = list.parent()?;
        if shared(statement) {
            return None;
        }
        let mut calls = Vec::new();
        self.made(declaration.initializer()?, &mut calls)?;
        let symbol = self.checker.get_symbol_at_location_exported(name)?;
        if !matches!(symbol.declarations(), [only] if *only == declaration) {
            return None;
        }
        let mut held = Held::default();
        self.assigned.clear();
        if !self.resumed(
            symbol,
            name,
            value_flow::running_code(declaration),
            &mut held,
        ) {
            return None;
        }
        for value in std::mem::take(&mut self.assigned) {
            self.made(value, &mut calls)?;
        }
        // Why one interface type and no value sent: the variable is read through one view.
        let one = self.checker.get_type_of_symbol_exported(symbol);
        if calls.len() > 1 && (held.sends || !one.object_flags().contains(ObjectFlags::Reference)) {
            return None;
        }
        Some((calls, held))
    }

    /// Whether every reference of `symbol`, declared by `name` in `home`, resumes the iterator,
    /// adding to `held` how.
    fn resumed(
        &mut self,
        symbol: P<tsrs_ast::Symbol>,
        name: P<Node>,
        runs: Option<P<Node>>,
        held: &mut Held,
    ) -> bool {
        let references = self.references.get(&symbol).cloned().unwrap_or_default();
        references.into_iter().all(|reference| {
            if reference == name {
                return true;
            }
            // Why the same function: a `next()` in a closure runs whenever that is called, which
            // may be from the body of the generator, and a running generator throws.
            if value_flow::running_code(reference) != runs {
                return false;
            }
            match sink(reference) {
                Sink::Iterated(_) => {
                    held.loops.extend(reference.global_end());
                    true
                }
                Sink::Member(access) => self.resumption(access, held),
                Sink::Initializes(declaration) => self.alias(reference, declaration, runs, held),
                Sink::Unused => self.assignment(symbol, reference),
                _ => false,
            }
        })
    }

    /// Whether `declaration` is `const alias = reference;` and the alias only resumes.
    fn alias(
        &mut self,
        reference: P<Node>,
        declaration: P<Node>,
        runs: Option<P<Node>>,
        held: &mut Held,
    ) -> bool {
        if !tsrs_ast::is_var_const(declaration)
            || declaration
                .parent()
                .and_then(|list| list.parent())
                .is_none_or(shared)
            || declaration.initializer() != Some(reference)
            || declaration.type_node().is_some()
        {
            return false;
        }
        let Some(name) = declaration
            .name()
            .filter(|name| name.kind() == Kind::Identifier)
        else {
            return false;
        };
        self.checker
            .get_symbol_at_location_exported(name)
            .is_some_and(|alias| self.resumed(alias, name, runs, held))
    }

    /// Whether `reference`, which names `symbol`, is what a statement gives another value. Why not in a loop over the variable: what closes the iterator of such a loop reads
    /// the variable.
    fn assignment(&mut self, symbol: P<tsrs_ast::Symbol>, reference: P<Node>) -> bool {
        let Some(write) = write_of(reference) else {
            return false;
        };
        let assignment = write.node;
        let Some(value) = write.value.filter(|_| {
            !write.reads
                && write.is_direct()
                && assignment
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::ExpressionStatement)
        }) else {
            return false;
        };
        let mut around = assignment.parent();
        while let Some(node) = around {
            if node.kind() == Kind::ForOfStatement {
                let iterated =
                    tsrs_ast::skip_parentheses(node.as_for_in_or_of_statement().expression());
                if iterated.kind() == Kind::Identifier
                    && self.checker.get_symbol_at_location_exported(iterated) == Some(symbol)
                {
                    return false;
                }
            }
            around = node.parent();
        }
        self.assigned.push(value);
        true
    }

    /// Whether `access` on the iterator `receiver` is a call that resumes it.
    fn resumption(&mut self, access: P<Node>, held: &mut Held) -> bool {
        let member = access.as_property_access_expression();
        let Sink::Callee(call) = sink(access) else {
            return false;
        };
        if member.question_dot_token().is_some()
            || call.kind() != Kind::CallExpression
            || call.as_call_expression().question_dot_token().is_some()
        {
            return false;
        }
        let Some(symbol) = self.checker.get_symbol_at_location_exported(member.name()) else {
            return false;
        };
        if !only_default_library_declarations(self.program, symbol.declarations())
            || !symbol.declarations().iter().all(|declaration| {
                declaration.parent().is_some_and(|interface| {
                    interface.kind() == Kind::InterfaceDeclaration
                        && interface
                            .name()
                            .is_some_and(|name| ITERATORS.contains(&name.text()))
                })
            })
        {
            return false;
        }
        let arguments = call.arguments().to_vec();
        if arguments
            .iter()
            .any(|argument| argument.kind() == Kind::SpreadElement)
        {
            return false;
        }
        match (member.name().text(), arguments.as_slice()) {
            ("next", []) => {}
            ("next", [value]) => {
                held.sends = true;
                held.given.extend(value.global_end());
            }
            ("return", []) => held.empty_return = true,
            ("return", [value]) => {
                if nullability::is_undefined(self.checker.get_type_at_location(*value)) {
                    held.empty_return = true;
                } else {
                    held.valued_return = true;
                }
            }
            ("throw", [_]) => held.throws = true,
            _ => return false,
        }
        true
    }
}

/// What a `for...of` iterates or a `yield*` delegates to, without parentheses.
fn delegated(node: P<Node>) -> Option<P<Node>> {
    let mut operand = match node.kind() {
        Kind::ForOfStatement => node.as_for_in_or_of_statement().expression(),
        Kind::YieldExpression => {
            let yielded = node.as_yield_expression();
            yielded.asterisk_token()?;
            yielded.expression()?
        }
        _ => return None,
    };
    operand = wrappers::skip_outer_expressions(operand, wrappers::TYPED);
    Some(operand)
}

/// Whether the static type of `value` is one of `ITERATORS`.
pub(super) fn is_iterator(checker: &mut Checker, value: P<Node>) -> bool {
    let Some(symbol) = checker.type_at(value).symbol() else {
        return false;
    };
    ITERATORS.iter().any(|name| {
        checker.resolve_name_exported(name, None, SymbolFlags::Interface, false) == Some(symbol)
    })
}
