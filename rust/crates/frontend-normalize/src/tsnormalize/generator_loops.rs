//! A `for...of` over the call of a non-generic generator, written as the body of the generator with
//! the loop body in place of each `yield`, after the type check.
//!
//! Why the body is expanded in place: the target has no suspended activation to resume, and a
//! generator that only a `for...of` consumes runs its steps in order with the loop body between
//! them. `yield e;` becomes `{ const x = e; BODY }`, a `continue` of the loop body leaves that
//! block (the generator goes on after the `yield`), a `break` leaves the whole expansion, and a
//! `return` of the generator leaves the expansion as well. The arguments are evaluated once into
//! constants named like the parameters.
//!
//! Why the copies keep the spans of the source: every fact the checker gave the generator's body,
//! the loop body and the loop variable is keyed by them, and a copy whose types are the original's
//! keeps them. A copy whose types differ is registered under a fresh checker instance and its spans
//! moved there: a loop variable whose declared element type has no representation takes each
//! yield's type in its copy, and a function or class in a copied body gets its own span identity.
//! A generic generator is instantiated per call by the generics stage before this pass.
//!
//! Why the generator's own names are renamed: the loop body is copied into the generator's scope,
//! where a local of the generator would hide a name the loop body reads from outside. The
//! renaming is decided on the symbols of the checked scoping, so a name the generator reads from
//! outside has to mean the same where the loop is.
//!
//! A class declaration in a copied loop or generator body is moved to the module body with the
//! copy's span identity, so the passes after this one lower it with its copy's layout; an anonymous
//! `const X = class { ... }` in a copied body is written as a class declaration before the check.
//!
//! What is left as written: a generator that uses `this` outside a method of the class the loop is
//! in, `arguments`, `await`, a `yield` whose value is used, a generator that consumes itself, a
//! `var` a `let` would not stand for, a local class that no copy expands, and a `finally` around
//! a `yield` that leaves by `return` or a jump, or that may throw inside a `try` with a `catch`.
use super::*;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_semantic::SemanticBuilder;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use typeudon_frontend_registration::check::{
    CopiedGeneratorEntries, CopiedGeneratorEntry, DeclarationTypeOverride, InstanceEnvironment,
    ScopeInstance, SourceSpan, check_instances, check_scope_instances,
};
use typeudon_frontend_registration::completions::{self, ExitKind};
use typeudon_frontend_registration::lexical_identity::outside_local;
use typeudon_frontend_registration::site::{
    INSTANCE_SHIFT, InstancePosition, InstanceSpan, MAX_INSTANCES, shift_offset, text_offset,
};
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::generics::ProgramCopies;
use typeudon_frontend_support::syntax_effects::reads_only;
use typeudon_hir::SuspensionMark;

mod for_await;
mod result;

/// The names the expansion writes begin with this, followed by the number of the expansion.
pub(super) const PREFIX: &str = "__tu_gen_";
/// The most rounds of expansion. A round writes out the loops the program has and leaves the ones
/// it copied for the next, so rounds grow only with loops nested in loops, never with loops beside
/// each other.
const MAX_DEPTH: usize = 64;
/// The most nodes the program may have after the expansions.
const MAX_NODES: usize = 400_000;

/// Which generator a loop calls.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Key {
    Function(SymbolId),
    /// A method by its class, name and whether it is static.
    Method(SymbolId, String, bool),
}

/// A generator, as the checked program has it at the start of a round.
struct Generator<'a> {
    /// Where the generator's name starts, which the checker knows it by.
    name: InstancePosition,
    function: Function<'a>,
    facts: Facts,
}

/// What a generator's body says about its names and its exits.
struct Facts {
    rejected: bool,
    yields: usize,
    /// The symbols the generator declares, to be renamed.
    owned: HashSet<SymbolId>,
    /// The names it takes from outside, with the symbol each is.
    outside: std::vec::Vec<(String, SymbolId)>,
    /// The names it reads that nothing declares: globals.
    globals: std::vec::Vec<String>,
    /// Whether the `var` declarations of the body may be written as `let`.
    vars_as_let: bool,
    /// Whether the body holds a function or a class.
    has_functions: bool,
    /// Whether a `try` that holds a `yield` has a `catch`: an exception of the consumer's body
    /// must pass it.
    guarded: bool,
    /// Whether a `yield` is in a `finally`: it is delivered unless the iterator is closing.
    tracked: bool,
    /// The `finally` blocks that may throw on the way out of a `yield`, by where each starts.
    fallible: HashSet<u32>,
    /// The `finally` blocks that the expansion is right for only if they cannot raise, by where
    /// each starts.
    quiet: HashSet<u32>,
    /// Whether closing this generator runs a `finally` that may throw of a generator it loops over.
    nests: bool,
    /// The generator loops whose body holds a `yield`: closing this generator closes theirs.
    loops: std::vec::Vec<YieldingLoop>,
    /// Whether closing this generator runs a `finally` of a held iterator that a loop with a
    /// `yield` closes, and whether a `catch` or a `yield` of a `finally` of this generator would
    /// see what that `finally` throws.
    unwinds: bool,
    unwinds_seen: bool,
}

struct YieldingLoop {
    /// The call it iterates, where it is one.
    callee: Option<Call>,
    /// The generator that call runs, where that is proved.
    key: Option<Key>,
    /// Whether a `try` with a `catch` of this generator holds the loop.
    caught: bool,
    /// Whether it is a `yield*`, whose operand is written into this generator before anything
    /// expands this one: its cleanups are then this generator's own.
    delegated: bool,
}

/// Declares the boolean flags of the expansions in `flags`. The scoping is rebuilt when anything
/// was expanded, and the one returned describes the program.
#[allow(clippy::too_many_arguments)]
pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    bindings: &Bindings,
    flags: &mut std::vec::Vec<String>,
    copies: Option<&ProgramCopies>,
    collected_generators: &HashSet<u32>,
) -> anyhow::Result<(Scoping, bool)> {
    let mut scoping = scoping;
    let Some(mut number) = next_number(program) else {
        return Ok((scoping, false));
    };
    if module_generators(program).is_empty() && class_generators(program, &scoping).is_empty() {
        return Ok((scoping, false));
    }
    let first = number;
    let kept = per_evaluation_classes(program, &scoping);
    let source = program.source_text;
    let mut next_instance = copies
        .map(|copies| {
            copies
                .numbers
                .iter()
                .copied()
                .max()
                .unwrap_or(0)
                .saturating_add(1)
        })
        .unwrap_or(1);
    let mut rounds = 0;
    // The generators, by where each starts, of the loops left because they did not fit.
    let mut oversized: HashSet<u32> = HashSet::default();
    // The generators whose body has been copied, by where each starts.
    // Why not by `Key`: its symbols are renumbered when a round rebuilds the scoping.
    let mut cloned: HashSet<u32> = HashSet::default();
    let mut scopes = Registered::default();
    let mut fallible_close = false;
    // The generators, by where each starts, whose closing runs a `finally` that may throw of one
    // they loop over. Why kept from the first round: a later one has the loop written out, and the
    // `finally` no longer shows whose it was.
    let mut nested_cleanups: HashSet<u32> = HashSet::default();
    // Why of the whole program: a held iterator does not say which generator it is of.
    let cleanups_may_throw = !checked.host_calls.throwing_cleanups.is_empty();
    loop {
        let generators = generators(allocator, program, &scoping, checked);
        if generators.is_empty() {
            break;
        }
        nested_cleanups.extend(
            generators
                .values()
                .filter(|generator| cleanups_may_throw && generator.facts.nests)
                .map(|generator| generator.function.span.start),
        );
        let before = number;
        let mut expand = Expand {
            room: MAX_NODES.saturating_sub(node_count(|count| count.visit_program(program))),
            allocator,
            builder: AstBuilder::new(allocator),
            scoping: &scoping,
            bindings,
            generators: &generators,
            named: by_name(&generators),
            source,
            copies,
            next_instance: &mut next_instance,
            collected_generators,
            hoisted: std::vec::Vec::new(),
            kept: &kept,
            class: None,
            number: &mut number,
            oversized: &mut oversized,
            cloned: &mut cloned,
            registered: &mut scopes,
            fallible_close: &mut fallible_close,
            nested_cleanups: &nested_cleanups,
            checked,
            flags,
            asynchronous: false,
            in_generator: false,
            scopes: std::vec::Vec::new(),
            primitives: result::primitive_constants(program),
            result: None,
        };
        expand.visit_program(program);
        let hoisted = std::mem::take(&mut expand.hoisted);
        drop(expand);
        typeudon_hir::ensure_supported!(
            !fallible_close,
            "for await over a generator whose `finally` can throw is unsupported where that `finally` is of a generator it loops over: closing it would take a different number of reaction jobs"
        );
        if number == before {
            break;
        }
        rounds += 1;
        program.body.extend(hoisted);
        scoping = rebuilt(program);
        if rounds == MAX_DEPTH {
            break;
        }
    }
    // A generator that only a pruned one consumed is unnamed in turn.
    // Ordinary unexpanded generators remain unless the checked private member census
    // proves the declaration is unreferenced. Expansion retains the existing pruning rules.
    let expanded = number != first;
    while prune(program, &scoping, checked, expanded) {
        scoping = rebuilt(program);
    }
    // Why judged only now: a loop left in a declaration that was then pruned is no part of the
    // program, so a bound it ran into refuses nothing.
    let left: HashSet<u32> = module_generators(program)
        .values()
        .map(|function| function.span.start)
        .chain(
            class_generators(program, &scoping)
                .values()
                .map(|method| method.value.span.start),
        )
        .collect();
    typeudon_hir::ensure_supported!(
        oversized.is_disjoint(&left),
        "writing out the loops over generators would give the program more than {MAX_NODES} syntax nodes"
    );
    typeudon_hir::ensure_supported!(
        left.is_empty() || rounds < MAX_DEPTH,
        "loops over generators are nested more than {MAX_DEPTH} deep"
    );
    typeudon_hir::ensure_supported!(
        left.is_empty() || next_instance <= MAX_INSTANCES,
        "writing out the loops over generators would need more than {MAX_INSTANCES} copies of bodies that hold a function or a class"
    );
    if expanded {
        adopt_captures(program, &scoping, checked);
    }
    Ok((scoping, expanded))
}

/// Makes each capture of a copied function name the declaration its reads resolve to in the
/// expanded program. A copy of an inner loop body is registered on its own, so a capture of a
/// variable declared outside it keeps the offset in the source, where the program has the
/// declaration of an outer copy.
fn adopt_captures(program: &Program<'_>, scoping: &Scoping, checked: &mut CheckedSource) {
    struct Declarations<'s> {
        scoping: &'s Scoping,
        of_read: HashMap<InstancePosition, InstancePosition>,
    }
    impl<'a> Visit<'a> for Declarations<'_> {
        fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
            if let Some(symbol) = identifier
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            {
                self.of_read.insert(
                    InstancePosition::from_oxc(identifier.span.start),
                    InstancePosition::from_oxc(self.scoping.symbol_span(symbol).start),
                );
            }
        }
    }
    let mut declarations = Declarations {
        scoping,
        of_read: HashMap::default(),
    };
    declarations.visit_program(program);
    let tags = &mut checked.function_tags;
    let captures = tags
        .local_functions
        .values_mut()
        .flat_map(|function| function.captures.iter_mut())
        .chain(
            tags.closure_functions
                .values_mut()
                .flat_map(|function| function.captures.iter_mut()),
        );
    for capture in captures {
        // Why the same text offset: only another copy of the same declaration stands for it.
        if let Some(&declaration) = capture
            .reads
            .iter()
            .find_map(|read| declarations.of_read.get(&read.start))
            && declaration.offset == capture.declaration.offset
        {
            capture.declaration = declaration;
        }
    }
}

fn atom<'a>(allocator: &'a Allocator, name: &str) -> &'a str {
    allocator.alloc_str(name)
}

/// How many nodes a syntax tree has.
fn node_count(visit: impl FnOnce(&mut Counter)) -> usize {
    let mut counter = Counter(0);
    visit(&mut counter);
    counter.0
}

struct Counter(usize);

impl<'a> Visit<'a> for Counter {
    fn enter_node(&mut self, _: oxc_ast::AstKind<'a>) {
        self.0 += 1;
    }
}

/// Whether a syntax tree holds a function or a class. Why it matters: the copies of a body keep
/// the spans of the source, and the passes after this one key what they make of a function or a
/// class by its span, so two copies of one would be one function to them.
pub(super) fn has_functions(visit: impl FnOnce(&mut Functions)) -> bool {
    let mut found = Functions(false);
    visit(&mut found);
    found.0
}

pub(super) struct Functions(bool);

impl<'a> Visit<'a> for Functions {
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {
        self.0 = true;
    }
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {
        self.0 = true;
    }
    fn visit_class(&mut self, _: &Class<'a>) {
        self.0 = true;
    }
}

/// The classes, by where their name starts in the text, whichever copy they are in, that each evaluation of the declaration has to make
/// anew: one with static state, one that `instanceof` tells apart from another evaluation,
/// or one that reads or writes an enclosing local without an environment transport.
pub(super) fn per_evaluation_classes(program: &Program<'_>, scoping: &Scoping) -> HashSet<u32> {
    let mut found = PerEvaluation {
        scoping,
        classes: HashSet::default(),
        homes: std::vec::Vec::new(),
    };
    found.visit_program(program);
    found.classes
}

struct PerEvaluation<'s> {
    scoping: &'s Scoping,
    classes: HashSet<u32>,
    homes: std::vec::Vec<(u32, oxc_span::Span)>,
}

impl<'a> Visit<'a> for PerEvaluation<'_> {
    fn visit_class(&mut self, class: &Class<'a>) {
        let stateful = class.body.body.iter().any(|element| match element {
            ClassElement::StaticBlock(_) => true,
            ClassElement::PropertyDefinition(property) => property.r#static,
            ClassElement::AccessorProperty(property) => property.r#static,
            _ => false,
        });
        // Traverse each class body only once. Only a local declaration that
        // has not already required an evaluation can lose a lexical home.
        let home = class.id.as_ref().and_then(|id| {
            let at = text_offset(id.span.start);
            if stateful {
                self.classes.insert(at);
                return None;
            }
            let symbol = id.symbol_id.get()?;
            (self.scoping.symbol_scope_id(symbol) != self.scoping.root_scope_id())
                .then_some((at, class.span))
        });
        if let Some(home) = home {
            self.homes.push(home);
        }
        walk::walk_class(self, class);
        if home.is_some() {
            self.homes.pop();
        }
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if self.homes.is_empty() {
            return;
        }
        let Some(symbol) = id
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
        else {
            return;
        };
        // A declaration inside an enclosing class also moves with it.
        // Retain only the nested homes crossed by this actual local use.
        for &(at, region) in self.homes.iter().rev() {
            if !outside_local(self.scoping, symbol, region) {
                break;
            }
            self.classes.insert(at);
        }
    }

    fn visit_binary_expression(&mut self, binary: &BinaryExpression<'a>) {
        if binary.operator == BinaryOperator::Instanceof
            && let Expression::Identifier(class) = binary.right.without_parentheses()
            && let Some(symbol) = class
                .reference_id
                .get()
                .and_then(|id| self.scoping.get_reference(id).symbol_id())
        {
            let declared = self.scoping.symbol_span(symbol).start;
            self.classes.insert(text_offset(declared));
        }
        walk::walk_binary_expression(self, binary);
    }
}

/// Moves each class declaration in `statements` that is not in `kept` to the module body and
/// leaves an empty statement where it stood. Why: the lowering lowers a helper class from a
/// top-level declaration keyed by the same spans, while a class statement inside a function has no
/// lowering. A class in `kept` stays for the lowering to refuse.
pub(super) fn extract_classes<'a>(
    allocator: &'a Allocator,
    statements: &mut oxc_allocator::Vec<'a, Statement<'a>>,
    hoisted: &mut std::vec::Vec<Statement<'a>>,
    kept: &HashSet<u32>,
) {
    let builder = AstBuilder::new(allocator);
    let old = std::mem::replace(statements, oxc_allocator::Vec::new_in(&allocator));
    for mut statement in old {
        extract_from_statement(allocator, &builder, &mut statement, hoisted, kept);
        statements.push(statement);
    }
}

fn extract_from_statement<'a>(
    allocator: &'a Allocator,
    builder: &AstBuilder<'a>,
    statement: &mut Statement<'a>,
    hoisted: &mut std::vec::Vec<Statement<'a>>,
    kept: &HashSet<u32>,
) {
    match statement {
        Statement::ClassDeclaration(class)
            if !class
                .id
                .as_ref()
                .is_some_and(|id| kept.contains(&text_offset(id.span.start))) =>
        {
            let span = statement.span();
            hoisted.push(std::mem::replace(
                statement,
                Statement::new_empty_statement(span, builder),
            ));
        }
        Statement::BlockStatement(block) => {
            let old = std::mem::replace(&mut block.body, oxc_allocator::Vec::new_in(&allocator));
            for mut inner in old {
                extract_from_statement(allocator, builder, &mut inner, hoisted, kept);
                block.body.push(inner);
            }
        }
        Statement::IfStatement(if_statement) => {
            extract_from_statement(
                allocator,
                builder,
                &mut if_statement.consequent,
                hoisted,
                kept,
            );
            if let Some(alternate) = &mut if_statement.alternate {
                extract_from_statement(allocator, builder, alternate, hoisted, kept);
            }
        }
        Statement::ForStatement(loop_) => {
            extract_from_statement(allocator, builder, &mut loop_.body, hoisted, kept);
        }
        Statement::ForInStatement(loop_) => {
            extract_from_statement(allocator, builder, &mut loop_.body, hoisted, kept);
        }
        Statement::ForOfStatement(loop_) => {
            extract_from_statement(allocator, builder, &mut loop_.body, hoisted, kept);
        }
        Statement::WhileStatement(loop_) => {
            extract_from_statement(allocator, builder, &mut loop_.body, hoisted, kept);
        }
        Statement::DoWhileStatement(loop_) => {
            extract_from_statement(allocator, builder, &mut loop_.body, hoisted, kept);
        }
        Statement::LabeledStatement(labeled) => {
            extract_from_statement(allocator, builder, &mut labeled.body, hoisted, kept);
        }
        Statement::TryStatement(try_) => {
            extract_classes(allocator, &mut try_.block.body, hoisted, kept);
            if let Some(handler) = &mut try_.handler {
                extract_classes(allocator, &mut handler.body.body, hoisted, kept);
            }
            if let Some(finalizer) = &mut try_.finalizer {
                extract_classes(allocator, &mut finalizer.body, hoisted, kept);
            }
        }
        Statement::SwitchStatement(switch) => {
            for case in &mut switch.cases {
                extract_classes(allocator, &mut case.consequent, hoisted, kept);
            }
        }
        _ => {}
    }
}

pub(super) fn rebuilt(program: &Program<'_>) -> Scoping {
    SemanticBuilder::new()
        .build(program)
        .semantic
        .into_scoping()
}

/// The generator functions declared at the top level of the module and the generator methods of
/// its classes, with what each says about its names.
fn generators<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> HashMap<Key, Generator<'a>> {
    let mut found = HashMap::default();
    for (key, name, function, allow_this) in module_generators(program)
        .into_iter()
        .filter_map(|(symbol, function)| {
            let name = function.id.as_ref()?.span.start;
            Some((Key::Function(symbol), name, function, false))
        })
        .chain(class_generators(program, scoping).into_iter().map(
            |((class, name, is_static), method)| {
                (
                    Key::Method(class, name, is_static),
                    method.key.span().start,
                    method.value.as_ref(),
                    !is_static,
                )
            },
        ))
    {
        // A generic generator is a different function at each call.
        if function.type_parameters.is_some() || function.body.is_none() {
            continue;
        }
        let clone: Function<'a> = function.clone_in_with_semantic_ids(allocator);
        let facts = facts_of(&clone, scoping, checked, allow_this);
        found.insert(
            key,
            Generator {
                name: InstancePosition::from_oxc(name),
                function: clone,
                facts,
            },
        );
    }
    // Why after every generator is known: a call names one by its name.
    let named = by_name(&found);
    for (key, generator) in &mut found {
        for each in &mut generator.facts.loops {
            each.key = each
                .callee
                .as_ref()
                .and_then(|call| called(checked, call, class_of(key), &named));
        }
    }
    reject_caught_cleanups(&mut found);
    found
}

/// The generators by where the name of each starts. The copies of a generic function or class
/// share that place.
type Named = HashMap<u32, std::vec::Vec<Key>>;

fn by_name(generators: &HashMap<Key, Generator<'_>>) -> Named {
    let mut named = Named::default();
    for (key, generator) in generators {
        named
            .entry(generator.name.offset)
            .or_default()
            .push(key.clone());
    }
    named
}

/// What the program says of a call: where the name its callee ends in starts, and what holds that
/// name.
struct Call {
    name: InstancePosition,
    holder: Holder,
}

enum Holder {
    /// The binding the callee names, or the one its object names.
    Binding(SymbolId),
    This,
}

impl Call {
    fn of(call: &CallExpression<'_>, scoping: &Scoping) -> Option<Self> {
        let binding = |name: &IdentifierReference<'_>| {
            let reference = scoping.get_reference(name.reference_id.get()?);
            Some(Holder::Binding(reference.symbol_id()?))
        };
        let (name, holder) = match &call.callee {
            Expression::Identifier(callee) => (callee.span.start, binding(callee)?),
            Expression::StaticMemberExpression(member) => (
                member.property.span.start,
                match &member.object {
                    Expression::ThisExpression(_) => Holder::This,
                    Expression::Identifier(object) => binding(object)?,
                    _ => return None,
                },
            ),
            _ => return None,
        };
        Some(Call {
            name: InstancePosition::from_oxc(name),
            holder,
        })
    }
}

/// The generator that `call`, standing in `class`, runs: the one answer this pass has to which
/// generator a call names. `called_body` proves the declaration; among the copies of a generic
/// one, the call's own binding picks.
fn called(
    checked: &CheckedSource,
    call: &Call,
    class: Option<SymbolId>,
    named: &Named,
) -> Option<Key> {
    let declaration = checked.project_calls.generator_calls.get(&call.name)?;
    let holder = match call.holder {
        Holder::Binding(symbol) => Some(symbol),
        Holder::This => class,
    };
    match named.get(&declaration.offset)?.as_slice() {
        [only] => Some(only.clone()),
        copies => copies
            .iter()
            .find(|key| match key {
                Key::Function(symbol) | Key::Method(symbol, ..) => Some(*symbol) == holder,
            })
            .cloned(),
    }
}

pub(super) fn class_symbol(class: &Class<'_>) -> Option<SymbolId> {
    class.id.as_ref()?.symbol_id.get()
}

/// `class`, which holds the call `this.name(...)` whose `name` starts at `name`, when `this` is an
/// instance of it there. The checker says which declaration `this` is an instance of; the copies
/// of a generic class share that declaration, and the one that holds the call is the one meant.
pub(super) fn instance_receiver(
    checked: &CheckedSource,
    scoping: &Scoping,
    name: InstancePosition,
    class: Option<SymbolId>,
) -> Option<SymbolId> {
    let declared = checked.project_calls.generator_receivers.get(&name)?;
    class.filter(|&class| text_offset(scoping.symbol_span(class).start) == declared.0)
}

fn class_of(key: &Key) -> Option<SymbolId> {
    match key {
        Key::Method(class, ..) => Some(*class),
        Key::Function(_) => None,
    }
}

/// Rejects a generator that would see the exception of a cleanup of a generator it loops over,
/// however many loops down: in a `catch`, or past a `yield` of a `finally`, which ends closing
/// with that exception gone where the expansion would let it go on. Why before any expansion:
/// once the outer generator is written out, the inner one is expanded where nothing tells its
/// frames from the consumer's.
fn reject_caught_cleanups(generators: &mut HashMap<Key, Generator<'_>>) {
    // Why any closing one for a call that names no generator function: which generator it
    // gives is not known.
    let callees =
        |facts: &Facts, closing: &HashSet<Key>, counts: fn(&YieldingLoop, bool) -> bool| {
            facts.loops.iter().any(|each| {
                counts(each, facts.tracked)
                    && match &each.key {
                        Some(key) => closing.contains(key),
                        None => !closing.is_empty(),
                    }
            })
        };
    let mut closing: HashSet<Key> = generators
        .iter()
        .filter(|(_, generator)| {
            let facts = &generator.facts;
            !facts.fallible.is_empty() || !facts.quiet.is_empty() || facts.unwinds
        })
        .map(|(key, _)| key.clone())
        .collect();
    loop {
        let more: std::vec::Vec<Key> = generators
            .iter()
            .filter(|(key, generator)| {
                !closing.contains(*key) && callees(&generator.facts, &closing, |_, _| true)
            })
            .map(|(key, _)| key.clone())
            .collect();
        if more.is_empty() {
            break;
        }
        closing.extend(more);
    }
    for generator in generators.values_mut() {
        generator.facts.nests = generator.facts.unwinds
            || callees(&generator.facts, &closing, |each, _| !each.delegated);
        let facts = &generator.facts;
        generator.facts.rejected |= facts.unwinds_seen
            || facts.tracked && facts.unwinds
            || callees(facts, &closing, |each, tracked| {
                !each.delegated && (each.caught || tracked)
            });
    }
}

pub(super) fn module_generators<'p, 'a>(
    program: &'p Program<'a>,
) -> HashMap<SymbolId, &'p Function<'a>> {
    let mut generators = HashMap::default();
    for statement in &program.body {
        let function = top_level::declared_function(statement);
        if let Some(function) = function
            && function.generator
            && !function.r#async
            && let Some(id) = &function.id
            && let Some(symbol) = id.symbol_id.get()
        {
            generators.insert(symbol, function);
        }
    }
    generators
}

/// The generator methods of the class declarations of the module, by the class and the method
/// name: instance methods with a plain name that no class of the module extends the class of, so
/// that `this.name(...)` runs the method written here. Why not a method of a class that has a
/// subclass: the subclass may override it, and which method runs is known only at run time.
pub(super) fn class_generators<'p, 'a>(
    program: &'p Program<'a>,
    scoping: &Scoping,
) -> HashMap<(SymbolId, String, bool), &'p MethodDefinition<'a>> {
    let extended = typeudon_frontend_registration::held_body::Extended::of(program, scoping);
    let mut generators = HashMap::default();
    for statement in &program.body {
        let Some(class) = top_level::declared_class(statement) else {
            continue;
        };
        let Some(symbol) = class.id.as_ref().and_then(|id| id.symbol_id.get()) else {
            continue;
        };
        // An instance method may be overridden by a subclass; `Class.name` of a static method is
        // the method of that class, whichever classes extend it.
        let overridable = extended.contains(symbol);
        for element in &class.body.body {
            if let ClassElement::MethodDefinition(method) = element
                && method.kind == MethodDefinitionKind::Method
                && (method.r#static || !overridable)
                && !method.computed
                && method.decorators.is_empty()
                && method.value.generator
                && !method.value.r#async
                && let PropertyKey::StaticIdentifier(name) = &method.key
            {
                generators.insert(
                    (symbol, name.name.to_string(), method.r#static),
                    method.as_ref(),
                );
            }
        }
    }
    generators
}

/// The number the next expansion gets: after every number an identifier of the program already
/// carries. A program that carries the largest number has none left.
pub(super) fn next_number(program: &Program<'_>) -> Option<usize> {
    struct Numbers {
        next: usize,
        exhausted: bool,
    }
    impl Numbers {
        fn take(&mut self, name: &str) {
            let Some(rest) = name.strip_prefix(PREFIX) else {
                return;
            };
            let digits: std::string::String =
                rest.chars().take_while(char::is_ascii_digit).collect();
            if let Ok(number) = digits.parse::<usize>() {
                match number.checked_add(1) {
                    Some(after) => self.next = self.next.max(after),
                    None => self.exhausted = true,
                }
            }
        }
    }
    impl<'a> Visit<'a> for Numbers {
        fn visit_binding_identifier(&mut self, it: &BindingIdentifier<'a>) {
            self.take(it.name.as_str());
        }
        fn visit_identifier_reference(&mut self, it: &IdentifierReference<'a>) {
            self.take(it.name.as_str());
        }
        fn visit_label_identifier(&mut self, it: &LabelIdentifier<'a>) {
            self.take(it.name.as_str());
        }
    }
    let mut numbers = Numbers {
        next: 0,
        exhausted: false,
    };
    numbers.visit_program(program);
    (!numbers.exhausted).then_some(numbers.next)
}

/// A `var` declaration of the generator's body.
struct VarDeclaration {
    /// The scope the declaration is in, which is the scope of the `let`.
    scope: ScopeId,
    /// The variables it declares, each with the end of its declarator.
    symbols: std::vec::Vec<(SymbolId, u32)>,
}

struct FactsVisit<'s> {
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    /// Whether the visit is inside a `finally`.
    in_finalizer: bool,
    /// How many `try` blocks with a `catch` the visit is inside of.
    catching: usize,
    scope: ScopeId,
    /// `this` stays as written: the body is a method that is expanded in the class it is of.
    allow_this: bool,
    facts: Facts,
    vars: std::vec::Vec<VarDeclaration>,
    /// The symbols that a nested function reads or writes.
    captured: HashSet<SymbolId>,
    /// How many functions the visit is inside of, inside the generator.
    depth: usize,
    scopes: std::vec::Vec<ScopeId>,
    named_in: std::vec::Vec<(SymbolId, ScopeId)>,
    named_at: std::vec::Vec<(SymbolId, u32)>,
}

fn facts_of(
    function: &Function<'_>,
    scoping: &Scoping,
    checked: &CheckedSource,
    allow_this: bool,
) -> Facts {
    let reject = || Facts {
        rejected: true,
        yields: 0,
        owned: HashSet::default(),
        outside: std::vec::Vec::new(),
        globals: std::vec::Vec::new(),
        vars_as_let: false,
        has_functions: false,
        guarded: false,
        tracked: false,
        fallible: HashSet::default(),
        quiet: HashSet::default(),
        nests: false,
        loops: std::vec::Vec::new(),
        unwinds: false,
        unwinds_seen: false,
    };
    let (Some(scope), Some(body)) = (function.scope_id.get(), &function.body) else {
        return reject();
    };
    let mut visit = FactsVisit {
        scoping,
        checked,
        in_finalizer: false,
        catching: 0,
        scope,
        allow_this,
        facts: Facts {
            rejected: false,
            yields: 0,
            owned: HashSet::default(),
            outside: std::vec::Vec::new(),
            globals: std::vec::Vec::new(),
            vars_as_let: true,
            has_functions: false,
            guarded: false,
            tracked: false,
            fallible: HashSet::default(),
            quiet: HashSet::default(),
            nests: false,
            loops: std::vec::Vec::new(),
            unwinds: false,
            unwinds_seen: false,
        },
        vars: std::vec::Vec::new(),
        captured: HashSet::default(),
        depth: 0,
        scopes: vec![scope],
        named_in: std::vec::Vec::new(),
        named_at: std::vec::Vec::new(),
    };
    visit.visit_function_body(body);
    for parameter in &function.params.items {
        if parameter.optional
            || !parameter.decorators.is_empty()
            || parameter.accessibility.is_some()
            || !matches!(parameter.pattern, BindingPattern::BindingIdentifier(_))
            || parameter.type_annotation.is_none()
        {
            return reject();
        }
        visit.visit_formal_parameter(parameter);
    }
    if function.params.rest.is_some() || visit.facts.rejected || visit.facts.yields == 0 {
        return reject();
    }
    visit.facts.has_functions = has_functions(|visit| visit.visit_function_body(body));
    visit.facts.vars_as_let = visit.var_conversion_is_safe();
    if !visit.facts.vars_as_let && !visit.vars.is_empty() {
        return reject();
    }
    // Why all of them: a generator that stops in a `finally` delivers that `yield` only while
    // no cleanup that runs on the way there raises.
    if visit.facts.tracked {
        let fallible = std::mem::take(&mut visit.facts.fallible);
        visit.facts.quiet.extend(fallible);
    }
    visit.facts
}

impl FactsVisit<'_> {
    /// Whether the `var` keywords can be written as `let` without changing what the body does. A
    /// `let` is the same where the variable is declared once, no function of its own reads it (a
    /// loop would make a binding of every pass of it), and nothing names it before its declarator
    /// has run (a `var` would give `undefined` there and a `let` fails) or outside the scope that
    /// the `let` would end.
    fn var_conversion_is_safe(&self) -> bool {
        for declaration in &self.vars {
            for (symbol, end) in &declaration.symbols {
                if self.named_in.iter().any(|(named, scope)| {
                    named == symbol
                        && !self
                            .scoping
                            .scope_ancestors(*scope)
                            .any(|ancestor| ancestor == declaration.scope)
                }) || self.captured.contains(symbol)
                    || !self.scoping.symbol_redeclarations(*symbol).is_empty()
                    || self
                        .named_at
                        .iter()
                        .any(|(named, start)| named == symbol && *start < *end)
                {
                    return false;
                }
            }
        }
        true
    }

    /// A `var` that is the whole body of an `if`, a loop or a label: a `let` cannot stand there.
    fn reject_unbraced_var(&mut self, body: &Statement<'_>) {
        if let Statement::VariableDeclaration(declaration) = body
            && declaration.kind == VariableDeclarationKind::Var
        {
            self.facts.rejected = true;
        }
    }

    fn note_read(&mut self, symbol: SymbolId, start: u32) {
        if self.depth > 0 {
            self.captured.insert(symbol);
        }
        if let Some(scope) = self.scopes.last() {
            self.named_in.push((symbol, *scope));
        }
        self.named_at.push((symbol, start));
    }

    fn owns(&self, symbol: SymbolId) -> bool {
        self.scoping
            .scope_ancestors(self.scoping.symbol_scope_id(symbol))
            .any(|scope| scope == self.scope)
    }
}

impl<'a> Visit<'a> for FactsVisit<'_> {
    fn visit_yield_expression(&mut self, yielded: &YieldExpression<'a>) {
        // A `yield` that is not a statement of its own: its value, or `yield*`, would be used.
        self.facts.rejected = true;
        // A `yield*` whose value is used is a delegation too, before it is written out.
        if yielded.delegate
            && let Some(Expression::CallExpression(call)) = &yielded.argument
        {
            self.facts.loops.push(YieldingLoop {
                callee: Call::of(call, self.scoping),
                key: None,
                caught: self.catching > 0,
                delegated: true,
            });
        }
    }
    fn visit_expression_statement(&mut self, statement: &ExpressionStatement<'a>) {
        if let Expression::YieldExpression(yielded) = statement.expression.without_parentheses() {
            if yielded.delegate {
                self.facts.rejected = true;
                return;
            }
            self.facts.yields += 1;
            if let Some(argument) = &yielded.argument {
                self.visit_expression(argument);
            }
            return;
        }
        walk::walk_expression_statement(self, statement);
    }
    fn visit_super(&mut self, _: &Super) {
        self.facts.rejected |= !self.allow_this;
    }
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.facts.rejected |= !self.allow_this;
    }
    fn visit_try_statement(&mut self, statement: &TryStatement<'a>) {
        // The consumer's loop body runs inside the generator's `try` where a `yield` is, so an
        // exception of it must not reach a `catch` of the generator, a `yield` of a `finally` must
        // not run while the iterator closes, and a `finally` that leaves by `return` or a jump
        // must not replace what the consumer was doing. An exception of a `finally` is dropped
        // while the consumer's is on its way out, which the expansion writes around the block.
        let before = self.facts.yields;
        let catches = usize::from(statement.handler.is_some());
        self.catching += catches;
        self.visit_block_statement(&statement.block);
        self.catching -= catches;
        let in_block = self.facts.yields - before;
        if in_block > 0
            && let Some(handler) = &statement.handler
        {
            // The consumer's exception is passed over this `catch`; the parameter is a name or none.
            if !matches!(
                handler.param.as_ref().map(|param| &param.pattern),
                None | Some(BindingPattern::BindingIdentifier(_))
            ) {
                self.facts.rejected = true;
            }
            self.facts.guarded = true;
        }
        let before_handler = self.facts.yields;
        if let Some(handler) = &statement.handler {
            self.visit_catch_clause(handler);
        }
        // A `yield` of a `catch` runs outside the `try`, so an exception of the consumer's body
        // leaves as it is, and closing the iterator there runs the `finally` block.
        let in_handler = self.facts.yields - before_handler;
        if let Some(finalizer) = &statement.finalizer {
            let before_finalizer = self.facts.yields;
            let outer = std::mem::replace(&mut self.in_finalizer, true);
            self.visit_block_statement(finalizer);
            let held = self.facts.yields > before_finalizer;
            if held {
                self.facts.tracked = true;
            }
            self.in_finalizer = outer;
            // Why a `try` with a `finally` is refused inside a `finally` that holds its `yield`:
            // closing the iterator there abandons the generator at the `yield`, and the inner
            // `finally` would run on the way out where the generator never resumes.
            let plain = plain_cleanup(finalizer, self.checked);
            let jumps = completions::of_statements(&finalizer.body).jumps_out();
            if held && jumps || outer && self.facts.yields > before {
                self.facts.rejected = true;
            }
            let start = text_offset(finalizer.span.start);
            if held && !plain {
                self.facts.quiet.insert(start);
            }
            if in_block + in_handler > 0 && (jumps || !plain) {
                if jumps {
                    self.facts.rejected = true;
                }
                // Why not under a `catch` of the generator unless it cannot raise: that clause
                // would take the exception of the cleanup and resume the generator, whether or
                // not the iterator closes.
                if self.catching > 0 {
                    self.facts.quiet.insert(start);
                } else {
                    self.facts.fallible.insert(start);
                }
            }
        }
    }
    fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
        // The key is in the copied generator's own lexical frame; a proved
        // ordinary record callable retains its separate dynamic receiver.
        // Use exactly the same home/capture precondition as held steps.
        if let Some(method) = typeudon_frontend_registration::held_body::record_callable_home(
            property,
            self.scoping,
            &std::collections::HashSet::new(),
        ) {
            self.visit_property_key(&property.key);
            let prior = std::mem::replace(&mut self.allow_this, true);
            self.visit_function(method.function, oxc_semantic::ScopeFlags::Function);
            self.allow_this = prior;
        } else {
            walk::walk_object_property(self, property);
        }
    }
    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_semantic::ScopeFlags) {
        if function.generator {
            self.facts.rejected = true;
            return;
        }
        self.depth += 1;
        walk::walk_function(self, function, flags);
        self.depth -= 1;
    }
    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.depth += 1;
        walk::walk_arrow_function_expression(self, arrow);
        self.depth -= 1;
    }
    fn visit_class(&mut self, _: &Class<'a>) {
        // A class in a copied body is moved to the module by `extract_classes`. Walking its
        // members would count their `yield`, `this` and reads as the generator's.
    }
    fn enter_scope(
        &mut self,
        _: oxc_semantic::ScopeFlags,
        scope: &std::cell::Cell<Option<ScopeId>>,
    ) {
        if let Some(scope) = scope.get() {
            self.scopes.push(scope);
        }
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }
    fn visit_if_statement(&mut self, statement: &IfStatement<'a>) {
        self.reject_unbraced_var(&statement.consequent);
        if let Some(alternate) = &statement.alternate {
            self.reject_unbraced_var(alternate);
        }
        walk::walk_if_statement(self, statement);
    }
    fn visit_while_statement(&mut self, statement: &WhileStatement<'a>) {
        self.reject_unbraced_var(&statement.body);
        walk::walk_while_statement(self, statement);
    }
    fn visit_do_while_statement(&mut self, statement: &DoWhileStatement<'a>) {
        self.reject_unbraced_var(&statement.body);
        walk::walk_do_while_statement(self, statement);
    }
    fn visit_for_statement(&mut self, statement: &ForStatement<'a>) {
        self.reject_unbraced_var(&statement.body);
        walk::walk_for_statement(self, statement);
    }
    fn visit_for_in_statement(&mut self, statement: &ForInStatement<'a>) {
        self.reject_unbraced_var(&statement.body);
        walk::walk_for_in_statement(self, statement);
    }
    fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
        self.reject_unbraced_var(&statement.body);
        let iterated = statement.right.without_parentheses().span();
        if InstanceSpan::from_oxc(iterated)
            .is_some_and(|key| self.checked.held_iterators.unwinding.contains(&key))
            && yields_in(|count| count.visit_statement(&statement.body)) > 0
        {
            self.facts.unwinds = true;
            self.facts.unwinds_seen |= self.catching > 0;
        }
        // Why not a name: a held iterator, which `unwinds` above answers for, or an array.
        let iterated = statement.right.without_parentheses();
        if !matches!(
            iterated,
            Expression::Identifier(_) | Expression::ArrayExpression(_)
        ) && yields_in(|count| count.visit_statement(&statement.body)) > 0
        {
            let callee = match iterated {
                Expression::CallExpression(call) => Call::of(call, self.scoping),
                _ => None,
            };
            self.facts.loops.push(YieldingLoop {
                callee,
                key: None,
                caught: self.catching > 0,
                delegated: self
                    .checked
                    .project_calls
                    .delegation_loops
                    .contains(&text_offset(statement.span.start)),
            });
        }
        walk::walk_for_of_statement(self, statement);
    }
    fn visit_labeled_statement(&mut self, statement: &LabeledStatement<'a>) {
        self.reject_unbraced_var(&statement.body);
        walk::walk_labeled_statement(self, statement);
    }
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        if declaration.kind == VariableDeclarationKind::Var && self.depth == 0 {
            // Why only a declarator with an initializer and a plain name: a `var` without one
            // keeps its value from the last pass of a loop, which a `let` would not.
            let mut symbols = std::vec::Vec::new();
            for declarator in &declaration.declarations {
                match (&declarator.id, &declarator.init) {
                    (BindingPattern::BindingIdentifier(id), Some(_)) => match id.symbol_id.get() {
                        Some(symbol) => symbols.push((symbol, declarator.span.end)),
                        None => self.facts.rejected = true,
                    },
                    _ => self.facts.rejected = true,
                }
            }
            match self.scopes.last().copied() {
                Some(scope) => self.vars.push(VarDeclaration { scope, symbols }),
                None => self.facts.rejected = true,
            }
        }
        walk::walk_variable_declaration(self, declaration);
    }
    fn visit_await_expression(&mut self, _: &AwaitExpression<'a>) {
        self.facts.rejected = true;
    }
    fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
        if let Some(symbol) = id.symbol_id.get()
            && self.owns(symbol)
        {
            self.facts.owned.insert(symbol);
        }
    }
    fn visit_assignment_target_property_identifier(
        &mut self,
        target: &AssignmentTargetPropertyIdentifier<'a>,
    ) {
        // `({ a } = o)` reads the property `a`, which a renamed `a` would no longer name.
        self.facts.rejected = true;
        walk::walk_assignment_target_property_identifier(self, target);
    }
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if id.name == "arguments" {
            self.facts.rejected = true;
        }
        let Some(reference) = id.reference_id.get() else {
            return;
        };
        match self.scoping.get_reference(reference).symbol_id() {
            Some(symbol) if self.owns(symbol) => {
                self.note_read(symbol, id.span.start);
                self.facts.owned.insert(symbol);
            }
            Some(symbol) => self.facts.outside.push((id.name.to_string(), symbol)),
            None => self.facts.globals.push(id.name.to_string()),
        }
    }
}

/// Whether `class.name` appears in the body, the class being the binding and not a name that a
/// parameter or a local of the body may reuse.
fn names_class_member(
    body: &FunctionBody<'_>,
    scoping: &Scoping,
    class: SymbolId,
    name: &str,
) -> bool {
    struct Members<'n> {
        scoping: &'n Scoping,
        class: SymbolId,
        name: &'n str,
        found: bool,
    }
    impl<'a> Visit<'a> for Members<'_> {
        fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
            self.found |= member.property.name == self.name
                && matches!(&member.object, Expression::Identifier(object)
                if object.reference_id.get().is_some_and(|reference| {
                    self.scoping.get_reference(reference).symbol_id() == Some(self.class)
                }));
            walk::walk_static_member_expression(self, member);
        }
    }
    let mut members = Members {
        scoping,
        class,
        name,
        found: false,
    };
    members.visit_function_body(body);
    members.found
}

/// Whether `this.name` appears in the body.
fn names_this_member(body: &FunctionBody<'_>, name: &str) -> bool {
    struct Members<'n> {
        name: &'n str,
        found: bool,
    }
    impl<'a> Visit<'a> for Members<'_> {
        fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
            self.found |= matches!(member.object, Expression::ThisExpression(_))
                && member.property.name == self.name;
            walk::walk_static_member_expression(self, member);
        }
    }
    let mut members = Members { name, found: false };
    members.visit_function_body(body);
    members.found
}

/// Whether the checker proved that the `finally` block cannot throw, leave or run code.
fn plain_cleanup(block: &BlockStatement<'_>, checked: &CheckedSource) -> bool {
    !checked
        .host_calls
        .throwing_cleanups
        .contains(&typeudon_frontend_registration::site::Site::of_oxc_finalizer(block))
}

fn collect_bindings(pattern: &BindingPattern<'_>, names: &mut std::vec::Vec<String>) {
    struct Names<'n>(&'n mut std::vec::Vec<String>);
    impl<'a> Visit<'a> for Names<'_> {
        fn visit_binding_identifier(&mut self, it: &BindingIdentifier<'a>) {
            self.0.push(it.name.to_string());
        }
    }
    Names(names).visit_binding_pattern(pattern);
}

/// How an instance was registered, to register another one the same way.
#[derive(Clone)]
enum Registration {
    /// A range of the source, with the types its declarations were given (`register_scope`).
    Scope((u32, u32), std::vec::Vec<DeclarationTypeOverride>),
    /// The copy of a generic function at this index of the generics stage's requests.
    Generic(usize),
}

type Registered = HashMap<u32, Registration>;

impl Registration {
    fn register(
        &self,
        source: &str,
        checked: &mut CheckedSource,
        copies: Option<&ProgramCopies>,
        instance: u32,
    ) -> bool {
        match self {
            Self::Scope(range, overrides) => {
                register_scope(source, checked, copies, *range, instance, overrides.clone())
            }
            Self::Generic(index) => copies.is_some_and(|copies| {
                register_generator_instance(source, checked, copies, *index, instance)
            }),
        }
    }
}

/// How `instance` was registered, when it is a registration at all.
fn registration_of(
    registered: &Registered,
    copies: Option<&ProgramCopies>,
    source_length: usize,
    instance: u32,
) -> Option<Registration> {
    match registered.get(&instance) {
        Some(known) => Some(known.clone()),
        // The plain check registers the whole source, under no number.
        None if instance == 0 => Some(Registration::Scope(
            (0, source_length as u32),
            std::vec::Vec::new(),
        )),
        None => generic_copy(copies, instance).map(Registration::Generic),
    }
}

/// The copy of a generic function that the generics stage registered as `instance`.
fn generic_copy(copies: Option<&ProgramCopies>, instance: u32) -> Option<usize> {
    copies?
        .functions
        .iter()
        .position(|copy| copy.instance == instance)
}

/// Registers a fresh instance for each instance but `own` that the nodes of a tree to be copied
/// are of, as that one was registered, and answers where each moves. `None` refuses the expansion.
///
/// Why they move too: an earlier expansion put them there, the loop body of a consumer or a copy
/// with facts of its own, and kept they would name the same functions as the copy before.
fn nested_moves(
    own: u32,
    visit: impl FnOnce(&mut Instances),
    source: &str,
    checked: &mut CheckedSource,
    copies: Option<&ProgramCopies>,
    next: &mut u32,
    registered: &mut Registered,
) -> Option<std::vec::Vec<(u32, u32)>> {
    let mut held = Instances(std::vec::Vec::new(), source.len());
    visit(&mut held);
    let mut moves = std::vec::Vec::new();
    for nested in held.0.into_iter().filter(|nested| *nested != own) {
        let Some(how) = registration_of(registered, copies, source.len(), nested) else {
            continue;
        };
        let fresh = next_instance(next)?;
        if !how.register(source, checked, copies, fresh) {
            return None;
        }
        registered.insert(fresh, how);
        moves.push((nested, fresh));
    }
    Some(moves)
}

/// Moves a copy of a generator body from `from` to `to`, with what an earlier expansion put into
/// it. `None` refuses the expansion.
fn reinstance_body<'a>(
    body: &mut FunctionBody<'a>,
    (from, to): (u32, u32),
    source: &str,
    checked: &mut CheckedSource,
    copies: Option<&ProgramCopies>,
    next: &mut u32,
    registered: &mut Registered,
) -> Option<()> {
    let mut moves = nested_moves(
        from,
        |visit| visit.visit_function_body(body),
        source,
        checked,
        copies,
        next,
        registered,
    )?;
    moves.push((from, to));
    move_marks(checked, &moves, source.len());
    for (from, to) in moves {
        Reinstance {
            from,
            to,
            source_length: source.len(),
        }
        .visit_function_body(body);
    }
    Some(())
}

/// Records the points where a generator stops again at the spans that `moves` takes their marks
/// to, which the analyses read them by.
fn move_marks(checked: &mut CheckedSource, moves: &[(u32, u32)], source_length: usize) {
    let moved: std::vec::Vec<_> = checked
        .suspension_points
        .iter()
        .filter(|mark| (text_offset(mark.start) as usize) < source_length)
        .flat_map(|mark| {
            let of = moves
                .iter()
                .filter(|(from, _)| mark.start >> INSTANCE_SHIFT == *from);
            of.map(|&(_, to)| SourceSpan {
                start: shift_offset(text_offset(mark.start), to),
                end: shift_offset(text_offset(mark.end), to),
            })
        })
        .collect();
    checked.suspension_points.extend(moved);
}

/// The instances of the authored nodes of a tree, in the order met.
struct Instances(std::vec::Vec<u32>, usize);

impl<'a> Visit<'a> for Instances {
    fn enter_node(&mut self, kind: oxc_ast::AstKind<'a>) {
        let span = kind.span();
        let instance = span_instance(span);
        if (span.start != 0 || span.end != 0)
            && (text_offset(span.start) as usize) < self.1
            && !self.0.contains(&instance)
        {
            self.0.push(instance);
        }
    }
}

/// Takes the next free instance number for a copy's facts.
fn next_instance(next: &mut u32) -> Option<u32> {
    if *next > MAX_INSTANCES {
        return None;
    }
    let instance = *next;
    *next += 1;
    Some(instance)
}

fn span_instance(span: Span) -> u32 {
    span.start >> INSTANCE_SHIFT
}

/// Moves the spans of a clone from one instance's range to another's.
///
/// Why not the identities past the end of the source: an earlier pass gave them to nodes it
/// wrote, with facts keyed by them that the check of a new instance never sees. A copy of the
/// same types keeps them.
struct Reinstance {
    from: u32,
    to: u32,
    /// The length of the checked source.
    source_length: usize,
}

impl<'a> VisitMut<'a> for Reinstance {
    fn visit_span(&mut self, span: &mut Span) {
        if span.start == 0 && span.end == 0 {
            return;
        }
        if span_instance(*span) != self.from {
            return;
        }
        let start = text_offset(span.start);
        let end = text_offset(span.end);
        if start > end || start as usize >= self.source_length {
            return;
        }
        span.start = shift_offset(start, self.to);
        span.end = shift_offset(end, self.to);
    }
}

fn mapped_span(span: Span, from: u32, to: u32) -> Span {
    if span.start == 0 && span.end == 0 || span_instance(span) != from {
        return span;
    }
    Span::new(
        shift_offset(text_offset(span.start), to),
        shift_offset(text_offset(span.end), to),
    )
}

/// The smallest range that holds `range` and the source of every node of instance `from` that
/// `visit` reaches.
///
/// Why not `range` alone: an earlier expansion may have put code from elsewhere in the source into
/// the tree that is copied, such as the loop body of its consumer, and `Reinstance` moves that too.
/// The check of the new instance registers facts for its range alone.
fn covering(
    range: (u32, u32),
    from: u32,
    source_length: usize,
    visit: impl FnOnce(&mut Covering),
) -> (u32, u32) {
    let mut covering = Covering {
        range,
        from,
        source_length,
    };
    visit(&mut covering);
    if covering.range == range {
        range
    } else {
        // Why the whole source: a fact is registered only where the declaration it is of lies in
        // the range, which the statements between the two parts may not.
        (0, source_length as u32)
    }
}

struct Covering {
    range: (u32, u32),
    from: u32,
    source_length: usize,
}

impl<'a> Visit<'a> for Covering {
    fn enter_node(&mut self, kind: oxc_ast::AstKind<'a>) {
        let span = kind.span();
        if span.start == 0 && span.end == 0 || span_instance(span) != self.from {
            return;
        }
        let (start, end) = (text_offset(span.start), text_offset(span.end));
        if start <= end && (start as usize) < self.source_length {
            self.range = (self.range.0.min(start), self.range.1.max(end));
        }
    }
}

/// Registers a range of the source under a fresh instance and merges the facts it found.
fn register_scope(
    source: &str,
    checked: &mut CheckedSource,
    copies: Option<&ProgramCopies>,
    range: (u32, u32),
    instance: u32,
    overrides: std::vec::Vec<DeclarationTypeOverride>,
) -> bool {
    let generated = checked.generated.clone();
    let seed = checked.object_facts.record_seed.clone().unwrap_or_default();
    let default_environment = InstanceEnvironment::default();
    let environment = copies
        .map(|copies| &copies.environment)
        .unwrap_or(&default_environment);
    let scopes = [ScopeInstance {
        from: range.0,
        to: range.1,
        instance,
        overrides,
    }];
    let registered =
        match check_scope_instances(source, &[], &generated, &scopes, &seed, environment) {
            Ok(registered) => registered,
            Err(_) => return false,
        };
    let Some(instance) = registered.into_iter().next() else {
        return false;
    };
    if !checked.merge_shapes(&instance) {
        return false;
    }
    checked.merge_instance(&instance);
    checked.merge_arm_layouts(&instance).is_ok()
}

/// Registers a generic function's copy under a fresh instance from its original request.
fn register_generator_instance(
    source: &str,
    checked: &mut CheckedSource,
    copies: &ProgramCopies,
    index: usize,
    instance: u32,
) -> bool {
    let generated = checked.generated.clone();
    let seed = checked.object_facts.record_seed.clone().unwrap_or_default();
    let requests = [copies.requests[index].clone()];
    let registered = match check_instances(
        source,
        &[],
        &generated,
        &requests,
        &seed,
        &copies.source,
        &[instance],
        &copies.environment,
    ) {
        Ok(registered) => registered,
        Err(_) => return false,
    };
    let Some(instance) = registered.into_iter().next() else {
        return false;
    };
    if !checked.merge_shapes(&instance) {
        return false;
    }
    checked.merge_instance(&instance);
    checked.merge_arm_layouts(&instance).is_ok()
}

/// Whether a copy of the loop body needs its own facts, and whether its loop variable takes
/// each yield's type.
fn loop_copy_shape(
    source: &str,
    checked: &CheckedSource,
    declarator: &VariableDeclarator<'_>,
    facts: &Facts,
    body: &Statement<'_>,
) -> (bool, bool) {
    let loop_has_functions = facts.yields > 1 && has_functions(|visit| visit.visit_statement(body));
    let override_loop_variable = match &declarator.id {
        BindingPattern::BindingIdentifier(id) => {
            text_offset(id.span.start) < source.len() as u32
                && text_offset(id.span.end) <= source.len() as u32
                && !checked.locals.local_types.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_binding(id),
                )
        }
        _ => false,
    };
    (
        override_loop_variable,
        override_loop_variable || loop_has_functions,
    )
}

/// The fresh instance a copied generator body needs when the body holds a function or class
/// and may share spans with another copy. `None` refuses the expansion.
/// `Some(None)` keeps the source spans of a first standalone copy.
#[allow(clippy::too_many_arguments)]
fn copy_body_instance(
    source: &str,
    checked: &mut CheckedSource,
    copies: Option<&ProgramCopies>,
    next: &mut u32,
    cloned: &mut HashSet<u32>,
    function: &Function<'_>,
    has_functions: bool,
    gen_instance: u32,
    needs_own_instance: bool,
    registered_as: &mut Registered,
) -> Option<Option<u32>> {
    if !has_functions {
        return Some(None);
    }
    if cloned.insert(function.span.start) && !needs_own_instance {
        return Some(None);
    }
    let instance = next_instance(next)?;
    let how = if gen_instance == 0 {
        let own = (
            text_offset(function.span.start),
            text_offset(function.span.end),
        );
        let range = covering(own, gen_instance, source.len(), |visit| {
            visit.visit_function(function, oxc_semantic::ScopeFlags::Function);
        });
        Registration::Scope(range, std::vec::Vec::new())
    } else {
        // Why by the name: the function's span carries the instance of its copy, and an earlier
        // copy of a generator method is not one the generics stage lists.
        let name = function.id.as_ref().map(|id| text_offset(id.span.start));
        let index = generic_copy(copies, gen_instance)?;
        if Some(copies?.functions[index].declaration.0) != name {
            return None;
        }
        Registration::Generic(index)
    };
    let registered = how.register(source, checked, copies, instance);
    registered_as.insert(instance, how);
    registered.then_some(Some(instance))
}

/// The checked actual call plan must describe the parameter list and the
/// supplied arity of this copy. Plain calls still take the original route.
fn copied_entries(
    checked: &CheckedSource,
    origin: &Call,
    params: &FormalParameters<'_>,
    arguments: &[Argument<'_>],
) -> Option<Option<CopiedGeneratorEntries>> {
    if arguments.iter().any(Argument::is_spread) {
        return None;
    }
    if !params
        .items
        .iter()
        .any(|parameter| parameter.initializer.is_some())
    {
        return (params.items.len() == arguments.len()).then_some(None);
    }
    let plan = checked
        .project_calls
        .generator_default_entries
        .get(&origin.name)?;
    (plan.entries.len() == params.items.len() && plan.supplied == arguments.len())
        .then(|| Some(plan.clone()))
}

/// Writes the declarations that bind the generator's parameters to the call's arguments.
#[allow(clippy::too_many_arguments)]
fn write_parameter_declarations<'a>(
    allocator: &'a Allocator,
    builder: &AstBuilder<'a>,
    scoping: &Scoping,
    params: &FormalParameters<'a>,
    arguments: &[Argument<'a>],
    rename: &impl Fn(&str) -> String,
    defaults: Option<&[CopiedGeneratorEntry]>,
    renamed: &HashMap<SymbolId, &'a str>,
    number: usize,
    body_instance: Option<u32>,
    gen_instance: u32,
    source_length: usize,
    statements: &mut oxc_allocator::Vec<'a, Statement<'a>>,
) -> Option<()> {
    // All actual arguments run in call order before any formal default. An
    // undefined-valued expression may still have effects or complete abruptly.
    let entry = |index| defaults.map_or(CopiedGeneratorEntry::Supplied, |plan| plan[index]);
    let evaluations = (0..params.items.len())
        .filter(|&index| entry(index) != CopiedGeneratorEntry::Default)
        .map(|index| (index, false));
    let initializations = (0..params.items.len())
        .filter(|&index| entry(index) != CopiedGeneratorEntry::Supplied)
        .map(|index| (index, true));
    for (index, initializing) in evaluations.chain(initializations) {
        if !initializing && entry(index) == CopiedGeneratorEntry::EvaluateThenDefault {
            let argument = arguments.get(index)?.to_expression();
            statements.push(Statement::new_expression_statement(
                argument.span(),
                argument.clone_in(allocator),
                builder,
            ));
            continue;
        }
        let parameter = &params.items[index];
        let initializer = if initializing {
            let mut expression = parameter
                .initializer
                .as_deref()?
                .clone_in_with_semantic_ids(allocator);
            if let Some(instance) = body_instance {
                Reinstance {
                    from: gen_instance,
                    to: instance,
                    source_length,
                }
                .visit_expression(&mut expression);
            }
            Rename {
                allocator,
                scoping,
                names: renamed,
                number,
            }
            .visit_expression(&mut expression);
            expression
        } else {
            arguments.get(index)?.to_expression().clone_in(allocator)
        };
        let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
            return None;
        };
        let symbol = id.symbol_id.get()?;
        let kind = if scoping
            .get_resolved_references(symbol)
            .any(|reference| reference.is_write())
        {
            VariableDeclarationKind::Let
        } else {
            VariableDeclarationKind::Const
        };
        let annotation = parameter.type_annotation.as_ref()?;
        // A `typeof` of another parameter would name it by its old spelling.
        if has_type_query(annotation) {
            return None;
        }
        let (declaration_span, binding_span, annotation) = match body_instance {
            Some(instance) => {
                let mut annotation = annotation.clone_in(allocator);
                Reinstance {
                    from: gen_instance,
                    to: instance,
                    source_length,
                }
                .visit_ts_type_annotation(&mut annotation);
                (
                    mapped_span(parameter.span, gen_instance, instance),
                    mapped_span(id.span, gen_instance, instance),
                    annotation,
                )
            }
            None => (parameter.span, id.span, annotation.clone_in(allocator)),
        };
        let declarator = VariableDeclarator::new(
            declaration_span,
            BindingPattern::new_binding_identifier(
                binding_span,
                allocator.alloc_str(&rename(id.name.as_str())),
                builder,
            ),
            Some(annotation),
            Some(initializer),
            false,
            builder,
        );
        statements.push(Statement::new_variable_declaration(
            declaration_span,
            kind,
            oxc_allocator::Vec::from_array_in([declarator], builder),
            false,
            builder,
        ));
    }
    Some(())
}

struct Expand<'s, 'a, 'n> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    scoping: &'s Scoping,
    bindings: &'s Bindings,
    generators: &'s HashMap<Key, Generator<'a>>,
    /// The generators by where the name of each starts.
    named: Named,
    source: &'a str,
    copies: Option<&'n ProgramCopies>,
    next_instance: &'n mut u32,
    collected_generators: &'n HashSet<u32>,
    /// Class declarations moved out of the copied bodies to the module.
    hoisted: std::vec::Vec<Statement<'a>>,
    /// The classes that stay where they are declared.
    kept: &'n HashSet<u32>,
    /// The generators whose body holds a function and has been copied once.
    cloned: &'n mut HashSet<u32>,
    registered: &'n mut Registered,
    /// The class the visit is directly inside of, when it has a name.
    class: Option<SymbolId>,
    number: &'n mut usize,
    /// The generators, by where each starts, of the loops left because they did not fit in `room`.
    oversized: &'n mut HashSet<u32>,
    /// How many more nodes the expansions of this round may write.
    room: usize,
    /// Set when a `for await` is left for a generator that may throw while it is closed.
    fallible_close: &'n mut bool,
    nested_cleanups: &'n HashSet<u32>,
    checked: &'n mut CheckedSource,
    /// The names of the boolean flags the expansions declared.
    flags: &'n mut std::vec::Vec<String>,
    /// Whether the function the visit is in is asynchronous.
    asynchronous: bool,
    in_generator: bool,
    /// The scopes the visit is inside of, innermost last.
    scopes: std::vec::Vec<Option<oxc_semantic::ScopeId>>,
    /// The constants initialized by a literal of a primitive type.
    primitives: HashSet<SymbolId>,
    /// The local the expansion in progress stores the delegate's `return` values in.
    result: Option<&'a str>,
}

impl<'a> VisitMut<'a> for Expand<'_, 'a, '_> {
    fn visit_class(&mut self, class: &mut Class<'a>) {
        let outer = std::mem::replace(&mut self.class, class_symbol(class));
        walk_mut::walk_class(self, class);
        self.class = outer;
    }

    fn visit_function(&mut self, function: &mut Function<'a>, flags: oxc_semantic::ScopeFlags) {
        let asynchronous = std::mem::replace(&mut self.asynchronous, function.r#async);
        let outer_generator = self.in_generator;
        self.in_generator |= function.generator;
        walk_mut::walk_function(self, function, flags);
        self.in_generator = outer_generator;
        self.asynchronous = asynchronous;
    }

    fn visit_arrow_function_expression(&mut self, arrow: &mut ArrowFunctionExpression<'a>) {
        let asynchronous = std::mem::replace(&mut self.asynchronous, arrow.r#async);
        walk_mut::walk_arrow_function_expression(self, arrow);
        self.asynchronous = asynchronous;
    }

    fn enter_scope(
        &mut self,
        _: oxc_semantic::ScopeFlags,
        scope_id: &std::cell::Cell<Option<oxc_semantic::ScopeId>>,
    ) {
        self.scopes.push(scope_id.get());
    }

    fn leave_scope(&mut self) {
        self.scopes.pop();
    }

    fn visit_statements(&mut self, statements: &mut oxc_allocator::Vec<'a, Statement<'a>>) {
        let old = std::mem::replace(statements, oxc_allocator::Vec::new_in(&self.builder));
        for mut statement in old {
            // The statements that read a delegate's value stand in the list, where a declaration
            // stays visible to what follows it.
            if let Some(written) = self.delegation_result(&mut statement) {
                statements.extend(written);
            }
            self.statement(&mut statement);
            statements.push(statement);
        }
    }

    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        // A statement that is not in a list (the body of an `if`) is a block of the same statements.
        if let Some(written) = self.delegation_result(statement) {
            let span = statement.span();
            let mut body = oxc_allocator::Vec::from_iter_in(written, &self.builder);
            let mut last = std::mem::replace(
                statement,
                Statement::new_empty_statement(span, &self.builder),
            );
            self.statement(&mut last);
            body.push(last);
            *statement = Statement::new_block_statement(span, body, &self.builder);
            return;
        }
        self.statement(statement);
    }
}

impl<'a> Expand<'_, 'a, '_> {
    fn statement(&mut self, statement: &mut Statement<'a>) {
        // The labels of a loop are expanded with it: a jump to one is a jump of the loop itself.
        let mut labels = std::vec::Vec::new();
        let mut inner = &mut *statement;
        while matches!(inner, Statement::LabeledStatement(_)) {
            let Statement::LabeledStatement(labeled) = inner else {
                unreachable!("matched above")
            };
            labels.push(labeled.label.name);
            inner = &mut labeled.body;
        }
        if let Statement::ForOfStatement(each) = inner {
            if !self.is_held(each)
                && let Some(block) = self.expand(each, &labels)
            {
                *statement = block;
            } else {
                walk_mut::walk_for_of_statement(self, each);
            }
            return;
        }
        walk_mut::walk_statement(self, statement);
    }

    /// Whether the loop holds its iterator (`held_iterators`), because the generator reaches itself.
    fn is_held(&self, looped: &ForOfStatement<'a>) -> bool {
        let call = looped.right.without_parentheses().span();
        InstanceSpan::from_oxc(call)
            .is_some_and(|key| self.checked.held_iterators.calls.contains_key(&key))
    }

    fn atom(&self, name: &str) -> &'a str {
        atom(self.allocator, name)
    }

    /// Whether `body` still holds a `yield*` of a generator that is written out in place.
    fn waits_for_delegate(&self, key: &Key, body: &FunctionBody<'a>) -> bool {
        struct Delegates<'x, 'e, 'a, 'n> {
            expand: &'x Expand<'e, 'a, 'n>,
            class: Option<SymbolId>,
            found: bool,
        }
        impl<'a> Visit<'a> for Delegates<'_, '_, 'a, '_> {
            fn visit_for_of_statement(&mut self, looped: &ForOfStatement<'a>) {
                let expand = self.expand;
                self.found |= expand
                    .checked
                    .project_calls
                    .delegation_loops
                    .contains(&text_offset(looped.span.start))
                    && !expand.is_held(looped)
                    && matches!(&looped.right, Expression::CallExpression(call)
                    if Call::of(call, expand.scoping).is_some_and(|call| {
                        called(expand.checked, &call, self.class, &expand.named).is_some()
                    }));
                walk::walk_for_of_statement(self, looped);
            }
            fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
            fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
            fn visit_class(&mut self, _: &Class<'a>) {}
        }
        let mut delegates = Delegates {
            expand: self,
            class: class_of(key),
            found: false,
        };
        delegates.visit_function_body(body);
        delegates.found
    }

    /// The copied loop body, with the jumps of the loop itself pointing at the expansion.
    fn loop_body(
        &self,
        statement: &ForOfStatement<'a>,
        labels: &[Ident<'a>],
        out_label: &str,
        next_label: &str,
    ) -> Statement<'a> {
        let mut loop_body: Statement<'a> = statement.body.clone_in(self.allocator);
        // An exit without a label here is a jump of the loop itself.
        let exits = completions::of_statement(&loop_body);
        let jumps = exits
            .exits
            .iter()
            .filter(|exit| {
                exit.label
                    .is_none_or(|label| labels.iter().any(|name| name.as_str() == label))
            })
            .filter_map(|exit| match exit.kind {
                ExitKind::Continue => Some((exit.at, next_label)),
                ExitKind::Break => Some((exit.at, out_label)),
                ExitKind::Return => None,
            })
            .collect();
        Jumps {
            builder: &self.builder,
            allocator: self.allocator,
            jumps,
        }
        .visit_statement(&mut loop_body);
        // Why a block around any other statement: the expansion puts the label of the `continue`
        // before the body, and a label on a statement other than a block or a loop is refused.
        if !matches!(loop_body, Statement::BlockStatement(_)) {
            loop_body = Statement::new_block_statement(
                loop_body.span(),
                oxc_allocator::Vec::from_array_in([loop_body], &self.builder),
                &self.builder,
            );
        }
        loop_body
    }

    /// `Some` when every name the generator takes from outside means in the loop what it means
    /// in the generator.
    fn outside_names_resolve(
        &self,
        statement: &ForOfStatement<'a>,
        declarator: &VariableDeclarator<'a>,
        facts: &Facts,
    ) -> Option<()> {
        // The loop variable is declared where the generator's expression is evaluated, and the
        // names the generator takes from outside must mean there what they mean in the generator.
        let mut declared = std::vec::Vec::new();
        collect_bindings(&declarator.id, &mut declared);
        let scope = statement.scope_id.get()?;
        for (name, outside) in &facts.outside {
            if declared.contains(name) {
                return None;
            }
            if self.scoping.find_binding(scope, name.as_str().into()) != Some(*outside) {
                return None;
            }
        }
        for name in &facts.globals {
            if declared.contains(name)
                || self
                    .scoping
                    .find_binding(scope, name.as_str().into())
                    .is_some()
            {
                return None;
            }
        }
        Some(())
    }

    /// The statement that replaces `for (const x of g(args)) body`, or `None` when it is not that.
    fn expand(
        &mut self,
        statement: &ForOfStatement<'a>,
        labels: &[Ident<'a>],
    ) -> Option<Statement<'a>> {
        let Expression::CallExpression(call) = &statement.right else {
            return None;
        };
        if call.optional {
            return None;
        }
        let origin = Call::of(call, self.scoping)?;
        let key = called(self.checked, &origin, self.class, &self.named)?;
        // Whether the body can be written here: the callee evaluates nothing, and what the body
        // means by `this` and by the private members of its class is the same here.
        let mut static_member = None;
        let (symbol, method) = match (&key, &call.callee) {
            (Key::Function(symbol), Expression::Identifier(_)) => (Some(*symbol), None),
            (Key::Method(class, _, false), Expression::StaticMemberExpression(member))
                if !member.optional
                    && matches!(member.object, Expression::ThisExpression(_))
                    && instance_receiver(self.checked, self.scoping, origin.name, self.class)
                        == Some(*class) =>
            {
                (None, Some(member.property.name.as_str()))
            }
            // `Class.name(...)` of a static generator method: no instance, so no `this`. Why only
            // inside the class: the body may name its private members (`#x`, `private`), which
            // are in scope there and nowhere else.
            (Key::Method(class, _, true), Expression::StaticMemberExpression(member))
                if !member.optional
                    && matches!(member.object, Expression::Identifier(_))
                    && self.class == Some(*class) =>
            {
                static_member = Some((*class, member.property.name.as_str()));
                (None, None)
            }
            _ => return None,
        };
        let generator = self.generators.get(&key)?;
        let facts = &generator.facts;
        if facts.rejected {
            return None;
        }
        // Why wait for its delegates: closing a generator closes what it delegates to, and a
        // `yield` of a `finally` there stops both. Written into this generator first, their
        // blocks are its own, and the expansion of this one treats them as such.
        if self.waits_for_delegate(&key, generator.function.body.as_ref()?) {
            return None;
        }
        let delegation = self
            .checked
            .project_calls
            .delegation_loops
            .contains(&text_offset(statement.span.start));
        // What a delegation writes is part of the delegating generator, whose expansion tells
        // closing apart; its operand gets no flags of its own.
        let empty = HashSet::default();
        let (guarded, tracked, fallible, quiet) = if delegation {
            (false, false, &empty, &empty)
        } else {
            (facts.guarded, facts.tracked, &facts.fallible, &facts.quiet)
        };
        // The loop variable: a `const` or `let` with no initializer.
        let ForStatementLeft::VariableDeclaration(declaration) = &statement.left else {
            return None;
        };
        let [declarator] = declaration.declarations.as_slice() else {
            return None;
        };
        if declaration.kind == VariableDeclarationKind::Var || declarator.init.is_some() {
            return None;
        }
        // The parameters are plain and each is given an argument.
        let params = &generator.function.params;
        let defaults = copied_entries(self.checked, &origin, params, &call.arguments)?;
        let body = generator.function.body.as_ref()?;
        // The generator may not consume itself, which would expand without end.
        if let Some(symbol) = symbol
            && facts.outside.iter().any(|(_, outside)| *outside == symbol)
        {
            return None;
        }
        // A method that names itself through `this` or its class consumes itself as well.
        if let Some(name) = method
            && names_this_member(body, name)
        {
            return None;
        }
        if let Some((class, name)) = static_member
            && names_class_member(body, self.scoping, class, name)
        {
            return None;
        }
        self.outside_names_resolve(statement, declarator, facts)?;
        // The loop body and the loop variable are copied at each `yield`, and a generator that
        // consumes another copies the copy: the size is known before anything is copied.
        let written = node_count(|count| count.visit_function_body(body))
            + facts.yields
                * (node_count(|count| count.visit_statement(&statement.body))
                    + node_count(|count| count.visit_binding_pattern(&declarator.id))
                    + 8);
        let (override_loop_variable, reinstance_loop) = loop_copy_shape(
            self.source,
            self.checked,
            declarator,
            facts,
            &statement.body,
        );
        if written > self.room {
            self.oversized.insert(generator.function.span.start);
            return None;
        }
        self.room -= written;
        let gen_instance = span_instance(generator.function.span);
        let body_instance = copy_body_instance(
            self.source,
            self.checked,
            self.copies,
            self.next_instance,
            self.cloned,
            &generator.function,
            facts.has_functions,
            gen_instance,
            // An enclosing generator may itself be copied later. If its first
            // inner copy shares the enclosing spans, covering both bodies
            // registers the entire module and moves unrelated constructors.
            // A delegate is part of the enclosing generator and its returned
            // methods must retain their checked completion receiver.
            (self.in_generator && !delegation)
                || self
                    .collected_generators
                    .contains(&generator.function.span.start),
            self.registered,
        )?;
        let loop_from_instance = span_instance(statement.span);
        let loop_range = (
            text_offset(statement.span.start),
            text_offset(statement.span.end),
        );
        let number = *self.number;
        let rename = |name: &str| format!("{PREFIX}{number}_l_{name}");
        let out_label = format!("{PREFIX}{number}_w_out");
        let next_label = format!("{PREFIX}{number}_w_next");

        let awaited = self.awaited(statement, facts, number, generator.function.span.start)?;
        let continued = awaited
            .as_ref()
            .map_or(&next_label, |awaited| &awaited.step);
        let mut loop_body = self.loop_body(statement, labels, &out_label, continued);

        let names = Names::new(number);
        let make = Make {
            builder: &self.builder,
            allocator: self.allocator,
        };
        if let Some(awaited) = &awaited {
            loop_body = awaited.step(&make, loop_body);
        }
        // An exception of the consumer's body is told apart from the generator's own.
        let consumer_throws = guarded || !fallible.is_empty();
        if (consumer_throws || tracked)
            && !matches!(declarator.id, BindingPattern::BindingIdentifier(_))
        {
            return None;
        }
        if consumer_throws {
            loop_body = make.told_apart(self.checked, &names, loop_body);
        }

        // The body of the generator, with its names renamed and its exits replaced.
        let mut generated: FunctionBody<'a> = (**body).clone_in_with_semantic_ids(self.allocator);
        if let Some(instance) = body_instance {
            reinstance_body(
                &mut generated,
                (gen_instance, instance),
                self.source,
                self.checked,
                self.copies,
                self.next_instance,
                self.registered,
            )?;
        }
        let renamed = copied_names(self.allocator, self.scoping, &facts.owned, number);
        Rename {
            allocator: self.allocator,
            scoping: self.scoping,
            names: &renamed,
            number,
        }
        .visit_function_body(&mut generated);
        // A flag of a loop already written out in this body is typed by its name, so its new
        // name is a flag too.
        let renamed_flags: std::vec::Vec<_> = facts
            .owned
            .iter()
            .map(|&symbol| self.scoping.symbol_name(symbol))
            .filter(|name| self.flags.iter().any(|flag| flag == name))
            .map(|name| format!("{PREFIX}{number}_l_{name}"))
            .collect();
        self.flags.extend(renamed_flags);
        let mut expanded_classes = std::vec::Vec::new();
        extract_classes(
            self.allocator,
            &mut generated.statements,
            &mut expanded_classes,
            self.kept,
        );
        let failed = {
            let mut replace = Replace {
                make: Make {
                    builder: &self.builder,
                    allocator: self.allocator,
                },
                checked: &mut *self.checked,
                source: self.source,
                copies: self.copies,
                next_instance: &mut *self.next_instance,
                registered: &mut *self.registered,
                kind: declaration.kind,
                declarator,
                loop_body: &loop_body,
                loop_from_instance,
                loop_range,
                reinstance_loop,
                override_loop_variable,
                out_label: &out_label,
                next_label: &next_label,
                names: &names,
                vars_as_let: facts.vars_as_let,
                guarded,
                tracked,
                fallible,
                quiet,
                close_failed: awaited.as_ref().and_then(|awaited| awaited.failed()),
                in_finalizer: None,
                in_quiet: false,
                finalizers: 0,
                result: self.result,
                hoisted: &mut expanded_classes,
                kept: self.kept,
                failed: false,
            };
            replace.visit_function_body(&mut generated);
            replace.failed
        };
        if failed {
            return None;
        }

        let mut statements = oxc_allocator::Vec::new_in(&self.builder);
        if consumer_throws {
            statements.push(make.declare(&names.threw));
            self.flags.push(names.threw.clone());
        }
        if tracked {
            for flag in [&names.closing, &names.dead, &names.finished] {
                statements.push(make.declare(flag));
                self.flags.push(flag.clone());
            }
        }
        write_parameter_declarations(
            self.allocator,
            &self.builder,
            self.scoping,
            params,
            call.arguments.as_slice(),
            &rename,
            defaults.as_ref().map(|plan| plan.entries.as_slice()),
            &renamed,
            number,
            body_instance,
            gen_instance,
            self.source.len(),
            &mut statements,
        )?;
        let mut expansion = std::vec::Vec::new();
        self.close(body.span, statement.span, number, generated, &mut expansion);
        self.finish(awaited.as_ref(), expansion, &mut statements);
        *self.number += 1;
        self.hoisted.extend(expanded_classes);
        Some(Statement::new_block_statement(
            statement.span,
            statements,
            &self.builder,
        ))
    }

    /// The waits of a `for await`, `None` inside for a plain `for...of`.
    fn awaited(
        &mut self,
        statement: &ForOfStatement<'a>,
        facts: &Facts,
        number: usize,
        generator: u32,
    ) -> Option<Option<for_await::ForAwait>> {
        // Closing a generator that throws takes one job less. Its own `finally` blocks say so
        // where they are written out; those of another generator cannot.
        if statement.r#await && self.nested_cleanups.contains(&generator) {
            *self.fallible_close = true;
            return None;
        }
        // Why not a generator that can stop while closing: the jobs closing it takes have not been
        // compared with Node on a VM.
        if statement.r#await && facts.tracked {
            return None;
        }
        let throwing = !facts.fallible.is_empty();
        Some(
            statement
                .r#await
                .then(|| for_await::ForAwait::new(number, throwing)),
        )
    }

    /// Adds the expanded body to `statements`, with the waits of a `for await` around it.
    fn finish(
        &mut self,
        awaited: Option<&for_await::ForAwait>,
        expansion: std::vec::Vec<Statement<'a>>,
        statements: &mut oxc_allocator::Vec<'a, Statement<'a>>,
    ) {
        let Some(awaited) = awaited else {
            statements.extend(expansion);
            return;
        };
        let make = Make {
            builder: &self.builder,
            allocator: self.allocator,
        };
        statements.extend(awaited.wrap(&make, expansion));
        self.flags.extend(awaited.flags());
    }

    /// Writes the generator's body after what the expansion declares, then the mark that the
    /// generator has run to its end.
    fn close(
        &mut self,
        span: Span,
        loop_span: Span,
        number: usize,
        generated: FunctionBody<'a>,
        statements: &mut std::vec::Vec<Statement<'a>>,
    ) {
        let out_label = format!("{PREFIX}{number}_w_out");
        let label = LabelIdentifier::new(span, self.atom(&out_label), &self.builder);
        statements.push(Statement::new_labeled_statement(
            span,
            label,
            Statement::new_block_statement(span, generated.statements, &self.builder),
            &self.builder,
        ));
        let make = Make {
            builder: &self.builder,
            allocator: self.allocator,
        };
        statements.insert(0, make.mark(loop_span, SuspensionMark::Begin));
        statements.push(make.mark(loop_span, SuspensionMark::End));
        self.checked
            .suspension_points
            .insert(typeudon_frontend_registration::check::SourceSpan {
                start: loop_span.start,
                end: loop_span.end,
            });
    }
}

/// The loop body written for the expansion: a `continue` of the loop goes on after the `yield`, a
/// `break` leaves the expansion.
struct Jumps<'x, 'a> {
    builder: &'x AstBuilder<'a>,
    allocator: &'a Allocator,
    /// The label that each jump of the loop goes to, by the address of the jump.
    jumps: HashMap<usize, &'x str>,
}

impl<'a> VisitMut<'a> for Jumps<'_, 'a> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        let jump = match statement {
            Statement::ContinueStatement(it) => Some((std::ptr::from_ref(&**it).addr(), it.span)),
            Statement::BreakStatement(it) => Some((std::ptr::from_ref(&**it).addr(), it.span)),
            _ => None,
        };
        if let Some((at, span)) = jump
            && let Some(label) = self.jumps.get(&at)
        {
            let label = LabelIdentifier::new(span, atom(self.allocator, label), self.builder);
            *statement = Statement::new_break_statement(span, Some(label), self.builder);
            return;
        }
        walk_mut::walk_statement(self, statement);
    }
}

/// The name of each variable of a generator in the `number`th copy of its body.
fn copied_names<'a>(
    allocator: &'a Allocator,
    scoping: &Scoping,
    owned: &HashSet<SymbolId>,
    number: usize,
) -> HashMap<SymbolId, &'a str> {
    owned
        .iter()
        .map(|symbol| {
            let name = scoping.symbol_name(*symbol);
            (
                *symbol,
                atom(allocator, &format!("{PREFIX}{number}_l_{name}")),
            )
        })
        .collect()
}

/// Renames what the generator declares and its labels, so that nothing the loop body reads is
/// hidden by them.
pub(super) struct Rename<'x, 'a> {
    pub(super) allocator: &'a Allocator,
    pub(super) scoping: &'x Scoping,
    pub(super) names: &'x HashMap<SymbolId, &'a str>,
    pub(super) number: usize,
}

impl<'a> Rename<'_, 'a> {
    fn reference(&self, id: &IdentifierReference<'_>) -> Option<&'a str> {
        let symbol = self
            .scoping
            .get_reference(id.reference_id.get()?)
            .symbol_id()?;
        self.names.get(&symbol).copied()
    }

    fn binding(&self, id: &BindingIdentifier<'_>) -> Option<&'a str> {
        self.names.get(&id.symbol_id.get()?).copied()
    }
}

impl<'a> VisitMut<'a> for Rename<'_, 'a> {
    fn visit_binding_identifier(&mut self, id: &mut BindingIdentifier<'a>) {
        if let Some(name) = self.binding(id) {
            id.name = name.into();
        }
    }
    fn visit_identifier_reference(&mut self, id: &mut IdentifierReference<'a>) {
        if let Some(name) = self.reference(id) {
            id.name = name.into();
        }
    }
    fn visit_label_identifier(&mut self, label: &mut LabelIdentifier<'a>) {
        let name = format!("{PREFIX}{}_l_{}", self.number, label.name);
        label.name = atom(self.allocator, &name).into();
    }
    fn visit_object_property(&mut self, property: &mut ObjectProperty<'a>) {
        // `{ a }` keeps the key and gives the renamed value.
        if property.shorthand
            && let Expression::Identifier(id) = &property.value
            && self.reference(id).is_some()
        {
            property.shorthand = false;
        }
        walk_mut::walk_object_property(self, property);
    }
    fn visit_binding_property(&mut self, property: &mut BindingProperty<'a>) {
        if property.shorthand {
            let owned = match &property.value {
                BindingPattern::BindingIdentifier(id) => self.binding(id).is_some(),
                BindingPattern::AssignmentPattern(pattern) => match &pattern.left {
                    BindingPattern::BindingIdentifier(id) => self.binding(id).is_some(),
                    _ => false,
                },
                _ => false,
            };
            if owned {
                property.shorthand = false;
            }
        }
        walk_mut::walk_binding_property(self, property);
    }
}

/// The names of the flags and the catch parameter an expansion declares.
struct Names {
    threw: std::string::String,
    caught: std::string::String,
    cleanup: std::string::String,
    closing: std::string::String,
    dead: std::string::String,
    finished: std::string::String,
    number: usize,
}

impl Names {
    fn new(number: usize) -> Self {
        let name = |stem: &str| format!("{PREFIX}{number}_{stem}");
        Self {
            threw: name("threw"),
            caught: name("c"),
            cleanup: name("cleanup"),
            closing: name("closing"),
            dead: name("dead"),
            finished: name("ok"),
            number,
        }
    }
}

/// What a statement the pass writes needs of the builder.
pub(super) struct Make<'x, 'a> {
    pub(super) builder: &'x AstBuilder<'a>,
    pub(super) allocator: &'a Allocator,
}

impl<'a> Make<'_, 'a> {
    fn name(&self, name: &str) -> &'a str {
        atom(self.allocator, name)
    }

    fn read(&self, name: &str) -> Expression<'a> {
        Expression::new_identifier(SPAN, self.name(name), self.builder)
    }

    fn not(&self, name: &str) -> Expression<'a> {
        self.not_at(name, SPAN)
    }

    fn not_at(&self, name: &str, span: Span) -> Expression<'a> {
        Expression::new_unary_expression(
            SPAN,
            UnaryOperator::LogicalNot,
            Expression::new_identifier(span, self.name(name), self.builder),
            self.builder,
        )
    }

    fn block(&self, statements: impl IntoIterator<Item = Statement<'a>>) -> Statement<'a> {
        Statement::new_block_statement(
            SPAN,
            oxc_allocator::Vec::from_iter_in(statements, self.builder),
            self.builder,
        )
    }

    pub(super) fn block_box(
        &self,
        statements: impl IntoIterator<Item = Statement<'a>>,
    ) -> oxc_allocator::Box<'a, BlockStatement<'a>> {
        let Statement::BlockStatement(block) = self.block(statements) else {
            unreachable!()
        };
        block
    }

    fn assign(&self, name: &str, value: bool) -> Statement<'a> {
        self.assign_at(name, value, SPAN)
    }

    fn assign_at(&self, name: &str, value: bool, span: Span) -> Statement<'a> {
        Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                AssignmentOperator::Assign,
                AssignmentTarget::new_assignment_target_identifier(
                    span,
                    self.name(name),
                    self.builder,
                ),
                Expression::new_boolean_literal(SPAN, value, self.builder),
                self.builder,
            ),
            self.builder,
        )
    }

    /// A statement that does nothing, which lowering records as a point where the generator
    /// stops or goes on.
    pub(super) fn mark(&self, span: Span, mark: SuspensionMark) -> Statement<'a> {
        let nothing = Expression::new_numeric_literal(
            SPAN,
            mark.value(),
            None,
            NumberBase::Decimal,
            self.builder,
        );
        Statement::new_expression_statement(span, nothing, self.builder)
    }

    fn declare(&self, name: &str) -> Statement<'a> {
        self.declare_at(name, SPAN)
    }

    fn declare_at(&self, name: &str, span: Span) -> Statement<'a> {
        let declarator = VariableDeclarator::new(
            SPAN,
            BindingPattern::new_binding_identifier(span, self.name(name), self.builder),
            None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
            Some(Expression::new_boolean_literal(SPAN, false, self.builder)),
            false,
            self.builder,
        );
        Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Let,
            oxc_allocator::Vec::from_array_in([declarator], self.builder),
            false,
            self.builder,
        )
    }

    fn branch(
        &self,
        test: Expression<'a>,
        consequent: Statement<'a>,
        alternate: Option<Statement<'a>>,
    ) -> Statement<'a> {
        Statement::new_if_statement(SPAN, test, consequent, alternate, self.builder)
    }

    /// `try { body } finally { finalizer }`.
    fn guard(
        &self,
        body: impl IntoIterator<Item = Statement<'a>>,
        finalizer: impl IntoIterator<Item = Statement<'a>>,
    ) -> Statement<'a> {
        Statement::new_try_statement(
            SPAN,
            self.block_box(body),
            None::<oxc_allocator::Box<'a, CatchClause<'a>>>,
            Some(self.block_box(finalizer)),
            self.builder,
        )
    }

    fn jump(&self, label: &str) -> Statement<'a> {
        let label = LabelIdentifier::new(SPAN, self.name(label), self.builder);
        Statement::new_break_statement(SPAN, Some(label), self.builder)
    }

    fn labeled(&self, label: &str, body: Statement<'a>) -> Statement<'a> {
        let label = LabelIdentifier::new(SPAN, self.name(label), self.builder);
        Statement::new_labeled_statement(SPAN, label, body, self.builder)
    }

    /// `throw name;` where `name` reads the catch binding that starts at `binding`: the checker
    /// has no fact for a name the pass wrote, so the reference is given a place of its own.
    pub(super) fn rethrow(
        &self,
        checked: &mut CheckedSource,
        name: &str,
        binding: u32,
    ) -> Statement<'a> {
        let at = checked.view_facts.next_synthetic;
        checked.view_facts.next_synthetic += 1;
        checked.locals.catch_references.insert(
            typeudon_frontend_registration::site::Site::synthetic(at, at + 1),
            crate::hir::CatchId(binding),
        );
        Statement::new_throw_statement(
            SPAN,
            Expression::new_identifier(Span::new(at, at + 1), self.name(name), self.builder),
            self.builder,
        )
    }

    /// A nested held loop can itself be cut into steps. Its generated
    /// reads and writes must follow the declaration in source order too.
    fn flag_site(checked: &mut CheckedSource) -> Span {
        let at = checked.view_facts.next_synthetic;
        checked.view_facts.next_synthetic += 1;
        Span::new(at, at + 1)
    }

    /// `body`, with an exception of it flagged as the consumer's on its way out. The generator
    /// would never see it: it passes the `catch` clauses of the generator and runs its `finally`
    /// blocks, as closing does.
    fn told_apart(
        &self,
        checked: &mut CheckedSource,
        names: &Names,
        body: Statement<'a>,
    ) -> Statement<'a> {
        let (parameter, binding) = self.catch_parameter(checked, &names.caught);
        let rethrow = self.rethrow(checked, &names.caught, binding);
        let handler = CatchClause::new(
            SPAN,
            Some(parameter),
            self.block_box([
                self.assign_at(&names.threw, true, Self::flag_site(checked)),
                rethrow,
            ]),
            self.builder,
        );
        self.block([Statement::new_try_statement(
            SPAN,
            self.block_box([body]),
            Some(oxc_allocator::Box::new_in(handler, self.builder)),
            None,
            self.builder,
        )])
    }

    /// A pending consumer throw wins over a cleanup exception. All other
    /// completions are replaced by the cleanup exception.
    fn cleanup(
        &self,
        checked: &mut CheckedSource,
        names: &Names,
        body: Statement<'a>,
        failed: Option<&str>,
    ) -> Statement<'a> {
        let (parameter, binding) = self.catch_parameter(checked, &names.cleanup);
        let rethrow = self.rethrow(checked, &names.cleanup, binding);
        let pass = self.branch(
            self.not_at(&names.threw, Self::flag_site(checked)),
            self.block([rethrow]),
            None,
        );
        let noted = failed.map(|flag| self.assign(flag, true));
        let handler = CatchClause::new(
            SPAN,
            Some(parameter),
            self.block_box(noted.into_iter().chain([pass])),
            self.builder,
        );
        Statement::new_try_statement(
            SPAN,
            self.block_box([body]),
            Some(oxc_allocator::Box::new_in(handler, self.builder)),
            None,
            self.builder,
        )
    }

    /// Close once even when return resumes the generator and yields again.
    pub(super) fn close_held(
        &self,
        checked: &mut CheckedSource,
        number: usize,
        body: Statement<'a>,
        close: Statement<'a>,
    ) -> Statement<'a> {
        let names = Names::new(number);
        let declared = Self::flag_site(checked);
        checked.locals.local_types.insert(
            typeudon_frontend_registration::site::Site::synthetic(declared.start, declared.end),
            crate::hir::ValueType::plain(crate::hir::ScalarKind::Boolean),
        );
        let flag = self.declare_at(&names.threw, declared);
        let body = self.told_apart(checked, &names, body);
        let close = self.cleanup(checked, &names, close, None);
        self.block([flag, self.guard([body], [close])])
    }

    /// A catch parameter the pass writes, with the place the checker would have given it.
    pub(super) fn catch_parameter(
        &self,
        checked: &mut CheckedSource,
        name: &str,
    ) -> (CatchParameter<'a>, u32) {
        let at = checked.view_facts.next_synthetic;
        checked.view_facts.next_synthetic += 1;
        checked.locals.catch_bindings.insert(
            typeudon_frontend_registration::site::Site::synthetic(at, at + 1),
        );
        let parameter = CatchParameter::new(
            SPAN,
            BindingPattern::new_binding_identifier(
                Span::new(at, at + 1),
                self.name(name),
                self.builder,
            ),
            None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
            self.builder,
        );
        (parameter, at)
    }
}

/// How many `yield`s a syntax tree holds that belong to the generator.
fn yields_in(visit: impl FnOnce(&mut Yields)) -> usize {
    let mut found = Yields(0);
    visit(&mut found);
    found.0
}

struct Yields(usize);

impl<'a> Visit<'a> for Yields {
    fn visit_yield_expression(&mut self, _: &YieldExpression<'a>) {
        self.0 += 1;
    }
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    fn visit_class(&mut self, _: &Class<'a>) {}
}

/// Replaces each `yield e;` of the generator by the loop body, and each `return e;` by a jump out
/// of the expansion.
struct Replace<'x, 'a> {
    make: Make<'x, 'a>,
    checked: &'x mut CheckedSource,
    source: &'a str,
    copies: Option<&'x ProgramCopies>,
    next_instance: &'x mut u32,
    registered: &'x mut Registered,
    kind: VariableDeclarationKind,
    declarator: &'x VariableDeclarator<'a>,
    loop_body: &'x Statement<'a>,
    loop_from_instance: u32,
    loop_range: (u32, u32),
    reinstance_loop: bool,
    override_loop_variable: bool,
    out_label: &'x str,
    next_label: &'x str,
    names: &'x Names,
    vars_as_let: bool,
    guarded: bool,
    tracked: bool,
    fallible: &'x HashSet<u32>,
    quiet: &'x HashSet<u32>,
    /// Set by a cleanup that throws, under `for await`.
    close_failed: Option<&'x str>,
    /// The number of the `finally` block the visit is inside of, when a `yield` is in it.
    in_finalizer: Option<usize>,
    /// Whether the visit is inside a `finally` block that must not raise.
    in_quiet: bool,
    finalizers: usize,
    /// The local the `return` values are stored in, for the delegate of a `yield*` that is read.
    result: Option<&'a str>,
    hoisted: &'x mut std::vec::Vec<Statement<'a>>,
    kept: &'x HashSet<u32>,
    failed: bool,
}

impl<'a> Replace<'_, 'a> {
    /// The loop body and the declaration of the loop variable with the value of one `yield`.
    /// A mark at `span`, recorded as one.
    fn marked(&mut self, span: Span, mark: SuspensionMark) -> Statement<'a> {
        self.checked
            .suspension_points
            .insert(typeudon_frontend_registration::check::SourceSpan {
                start: span.start,
                end: span.end,
            });
        self.make.mark(span, mark)
    }

    fn step(
        &mut self,
        span: Span,
        value: Expression<'a>,
        type_source: Option<(u32, u32)>,
    ) -> Statement<'a> {
        let make = &self.make;
        let instance = if self.reinstance_loop {
            let Some(instance) = next_instance(self.next_instance) else {
                self.failed = true;
                return Statement::new_empty_statement(span, make.builder);
            };
            let overrides = if self.override_loop_variable {
                let BindingPattern::BindingIdentifier(id) = &self.declarator.id else {
                    self.failed = true;
                    return Statement::new_empty_statement(span, make.builder);
                };
                std::vec![DeclarationTypeOverride {
                    declaration: text_offset(id.span.start),
                    type_source,
                }]
            } else {
                std::vec::Vec::new()
            };
            // A loop inside a copy of a generic function cannot be copied again: the check of a
            // range leaves generic functions out, and a fresh copy of the whole function would
            // not have its calls redirected to the copies they name.
            let generic = matches!(
                registration_of(
                    self.registered,
                    self.copies,
                    self.source.len(),
                    self.loop_from_instance,
                ),
                Some(Registration::Generic(_))
            );
            if generic {
                self.failed = true;
                return Statement::new_empty_statement(span, make.builder);
            }
            let range = covering(
                self.loop_range,
                self.loop_from_instance,
                self.source.len(),
                |visit| {
                    visit.visit_binding_pattern(&self.declarator.id);
                    visit.visit_statement(self.loop_body);
                },
            );
            if !register_scope(
                self.source,
                self.checked,
                self.copies,
                range,
                instance,
                overrides.clone(),
            ) {
                self.failed = true;
                return Statement::new_empty_statement(span, make.builder);
            }
            self.registered
                .insert(instance, Registration::Scope(range, overrides));
            Some(instance)
        } else {
            None
        };
        let mut moves = std::vec::Vec::new();
        if let Some(instance) = instance {
            let Some(nested) = nested_moves(
                self.loop_from_instance,
                |visit| visit.visit_statement(self.loop_body),
                self.source,
                self.checked,
                self.copies,
                self.next_instance,
                self.registered,
            ) else {
                self.failed = true;
                return Statement::new_empty_statement(span, self.make.builder);
            };
            moves = nested;
            moves.push((self.loop_from_instance, instance));
            move_marks(self.checked, &moves, self.source.len());
        }
        let make = &self.make;
        let (declaration_span, id) = match instance {
            Some(instance) => (
                mapped_span(self.declarator.span, self.loop_from_instance, instance),
                {
                    let mut id = self.declarator.id.clone_in(make.allocator);
                    for &(from, to) in &moves {
                        Reinstance {
                            from,
                            to,
                            source_length: self.source.len(),
                        }
                        .visit_binding_pattern(&mut id);
                    }
                    id
                },
            ),
            None => (
                self.declarator.span,
                self.declarator.id.clone_in(make.allocator),
            ),
        };
        // Keep the checked authored source domain, not a literal initializer's narrow
        // inferred type or a guessed spelling of the runtime carrier.
        let annotation = match &id {
            BindingPattern::BindingIdentifier(binding) => {
                let site = typeudon_frontend_registration::site::Site::of_oxc_binding(binding);
                self.checked
                    .locals
                    .generator_iteration_sources
                    .get(&site)
                    .zip(self.checked.locals.local_types.get(&site))
                    .and_then(|(source, ty)| {
                        crate::tsnormalize::synthesized_functions::exact_annotation(
                            source,
                            *ty,
                            make.builder,
                        )
                    })
            }
            _ => None,
        };
        let declarator = VariableDeclarator::new(
            declaration_span,
            id,
            annotation,
            Some(value),
            false,
            make.builder,
        );
        let declaration = Statement::new_variable_declaration(
            declaration_span,
            self.kind,
            oxc_allocator::Vec::from_array_in([declarator], make.builder),
            false,
            make.builder,
        );
        let mut body = self.loop_body.clone_in(make.allocator);
        for &(from, to) in &moves {
            Reinstance {
                from,
                to,
                source_length: self.source.len(),
            }
            .visit_statement(&mut body);
        }
        extract_from_statement(
            self.make.allocator,
            self.make.builder,
            &mut body,
            self.hoisted,
            self.kept,
        );
        let rest = if self.tracked {
            // The consumer left its body by something other than reaching its end: the iterator
            // is closing.
            let names = self.names;
            let leave = Statement::new_try_statement(
                span,
                make.block_box([
                    make.labeled(self.next_label, body),
                    make.assign(&names.finished, true),
                ]),
                None,
                Some(make.block_box([make.branch(
                    make.not(&names.finished),
                    make.block([make.assign(&names.closing, true)]),
                    None,
                )])),
                make.builder,
            );
            make.block([make.assign(&names.finished, false), leave])
        } else {
            make.labeled(self.next_label, body)
        };
        // Where the generator stops and goes on again: each side runs while the other is stopped.
        let step = [
            make.mark(span, SuspensionMark::Yielded),
            declaration,
            make.mark(span, SuspensionMark::BodyStarts),
            rest,
            make.mark(span, SuspensionMark::BodyEnds),
        ];
        self.checked
            .suspension_points
            .insert(typeudon_frontend_registration::check::SourceSpan {
                start: span.start,
                end: span.end,
            });
        let step = oxc_allocator::Vec::from_array_in(step, make.builder);
        Statement::new_block_statement(span, step, make.builder)
    }
}

impl<'a> VisitMut<'a> for Replace<'_, 'a> {
    fn visit_function(&mut self, _: &mut Function<'a>, _: oxc_semantic::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &mut ArrowFunctionExpression<'a>) {}
    fn visit_class(&mut self, _: &mut Class<'a>) {}
    fn visit_variable_declaration(&mut self, declaration: &mut VariableDeclaration<'a>) {
        if self.vars_as_let && declaration.kind == VariableDeclarationKind::Var {
            declaration.kind = VariableDeclarationKind::Let;
        }
        walk_mut::walk_variable_declaration(self, declaration);
    }
    fn visit_try_statement(&mut self, statement: &mut TryStatement<'a>) {
        let in_block = yields_in(|count| count.visit_block_statement(&statement.block));
        if in_block > 0
            && self.guarded
            && let Some(handler) = &mut statement.handler
        {
            // The consumer's exception is passed over this `catch`: it starts by throwing again
            // while the flag of the expansion is set.
            let (name, binding) = match &handler.param {
                Some(parameter) => {
                    let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
                        unreachable!("a catch parameter is a name here")
                    };
                    (id.name.to_string(), id.span.start)
                }
                None => {
                    let (parameter, binding) =
                        self.make.catch_parameter(self.checked, &self.names.caught);
                    handler.param = Some(parameter);
                    (self.names.caught.clone(), binding)
                }
            };
            let again = self.make.branch(
                self.make.read(&self.names.threw),
                self.make
                    .block([self.make.rethrow(self.checked, &name, binding)]),
                None,
            );
            handler.body.body.insert(0, again);
        }
        self.visit_block_statement(&mut statement.block);
        if let Some(handler) = &mut statement.handler {
            self.visit_catch_clause(handler);
        }
        let Some(finalizer) = &mut statement.finalizer else {
            return;
        };
        let held = yields_in(|count| count.visit_block_statement(finalizer)) > 0;
        let index = self.finalizers;
        self.finalizers += 1;
        let outer = std::mem::replace(
            &mut self.in_finalizer,
            (held && self.tracked).then_some(index),
        );
        let quiet = self.quiet.contains(&text_offset(finalizer.span.start));
        let around = self.in_quiet;
        self.in_quiet |= quiet;
        self.visit_block_statement(finalizer);
        self.in_finalizer = outer;
        self.in_quiet = around;
        if self.fallible.contains(&text_offset(finalizer.span.start)) {
            let body = std::mem::replace(
                &mut finalizer.body,
                oxc_allocator::Vec::new_in(self.make.builder),
            );
            let caught = self.make.cleanup(
                self.checked,
                self.names,
                self.make.block(body),
                self.close_failed,
            );
            finalizer.body.push(caught);
        }
        if quiet {
            let span = finalizer.span;
            let starts = self.marked(span, SuspensionMark::QuietStarts);
            finalizer.body.insert(0, starts);
            let ends = self.marked(span, SuspensionMark::QuietEnds);
            finalizer.body.push(ends);
        }
        if self.tracked {
            // Nothing runs after the point where closing abandoned the generator, and a `yield`
            // here is where closing ends.
            let body = std::mem::replace(
                &mut finalizer.body,
                oxc_allocator::Vec::new_in(self.make.builder),
            );
            let inner = if held {
                self.make.block([self.make.labeled(
                    &format!("{PREFIX}{}_fin{index}", self.names.number),
                    self.make.block(body),
                )])
            } else {
                self.make.block(body)
            };
            finalizer.body.push(
                self.make
                    .branch(self.make.not(&self.names.dead), inner, None),
            );
        }
    }
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        let span = statement.span();
        match statement {
            Statement::ExpressionStatement(each)
                if matches!(
                    each.expression.without_parentheses(),
                    Expression::YieldExpression(_)
                ) =>
            {
                let mut expression = std::mem::replace(
                    &mut each.expression,
                    Expression::new_null_literal(span, self.make.builder),
                );
                while let Expression::ParenthesizedExpression(inner) = expression {
                    expression = inner.unbox().expression;
                }
                let Expression::YieldExpression(yielded) = expression else {
                    unreachable!()
                };
                let mut yielded = yielded.unbox();
                let type_source = yielded.argument.as_ref().map(|argument| {
                    (
                        text_offset(argument.span().start),
                        text_offset(argument.span().end),
                    )
                });
                let value = match yielded.argument.take() {
                    Some(argument) => argument,
                    // A bare `yield;` is `undefined`.
                    None => Expression::new_unary_expression(
                        span,
                        UnaryOperator::Void,
                        Expression::new_numeric_literal(
                            span,
                            0.0,
                            None,
                            NumberBase::Decimal,
                            self.make.builder,
                        ),
                        self.make.builder,
                    ),
                };
                *statement = match self.in_finalizer {
                    // Closing runs the `finally` up to this `yield`, evaluates its operand, and
                    // abandons the generator there.
                    Some(index) => {
                        let evaluated = Statement::new_expression_statement(
                            span,
                            value.clone_in(self.make.allocator),
                            self.make.builder,
                        );
                        let abandoned = self.make.block([
                            evaluated,
                            self.make.assign(&self.names.dead, true),
                            self.make
                                .jump(&format!("{PREFIX}{}_fin{index}", self.names.number)),
                        ]);
                        let closing = self.make.read(&self.names.closing);
                        let mut step = self.step(span, value, type_source);
                        if self.in_quiet {
                            // The consumer's side is no part of the cleanup.
                            let ends = self.marked(span, SuspensionMark::QuietEnds);
                            let starts = self.marked(span, SuspensionMark::QuietStarts);
                            step = self.make.block([ends, step, starts]);
                        }
                        self.make
                            .block([self.make.branch(closing, abandoned, Some(step))])
                    }
                    None => self.step(span, value, type_source),
                };
            }
            Statement::ReturnStatement(each) => {
                let mut statements = oxc_allocator::Vec::new_in(self.make.builder);
                if let Some(argument) = each.argument.take() {
                    if let Some(result) = self.result {
                        // The value is what the `yield*` is worth.
                        statements.push(Statement::new_expression_statement(
                            span,
                            Expression::new_assignment_expression(
                                span,
                                AssignmentOperator::Assign,
                                AssignmentTarget::new_assignment_target_identifier(
                                    SPAN,
                                    result,
                                    self.make.builder,
                                ),
                                argument,
                                self.make.builder,
                            ),
                            self.make.builder,
                        ));
                    // Why not evaluate every `return` value: an object literal in the return of a
                    // generator is typed against the generator's return type, which has no
                    // representation, so the statement would have no shape the lowering can make.
                    } else if !reads_only(&argument) {
                        statements.push(Statement::new_expression_statement(
                            span,
                            argument,
                            self.make.builder,
                        ));
                    }
                }
                statements.push(self.make.jump(self.out_label));
                *statement = Statement::new_block_statement(span, statements, self.make.builder);
            }
            _ => walk_mut::walk_statement(self, statement),
        }
    }
}

/// A generator that survived the shared loop/collection/held-iterator normalization
/// cannot be cataloged as a scalar callable. Use the actual final method and its checked
/// declaration, not merely the absence of a scalar signature. Generic copies retain their
/// existing typed refusal; an unregistered authored generator is a metadata defect.
pub(super) fn residual_method(
    checked: &CheckedSource,
    method: &MethodDefinition<'_>,
    identity: SourceOffset,
) -> anyhow::Result<()> {
    if !method.value.generator {
        return Ok(());
    }
    if text_offset(identity.0) != identity.0 {
        return Err(typeudon_hir::Unsupported::reject(
            "a generator method of a generic class, or a generic generator method, is unsupported where code outside its class may run it: loop over it only through `this` in a method of the class and hand outside code an array of its values, or remove the type parameters",
        ));
    }
    if checked
        .held_iterators
        .registered_generator_method(InstancePosition::from_oxc(identity.0))
    {
        return Err(typeudon_hir::Unsupported::reject(
            "this generator method remains after normalization and has no scalar callable representation: consume it through a supported loop, collection or held iterator",
        ));
    }
    Err(super::missing_method_signature())
}

/// Removes the generators nothing names any more: the module's generator functions and the
/// generator methods no property access mentions. Why not leave them to the checker's unused
/// function pass: a method is not dropped by it, so its return type would be compiled on its own.
/// An exported generator is named from outside the module and stays.
pub(super) fn prune<'a>(
    program: &mut Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    expanded: bool,
) -> bool {
    if !expanded && !checked.held_iterators.has_unreferenced_methods() {
        return false;
    }
    /// What the property accesses left in the program can reach (`check::instance_flow`).
    struct Reached<'s> {
        checked: &'s CheckedSource,
        /// The generator methods reached, by the start of their name.
        methods: HashSet<InstancePosition>,
        /// The names of accesses the checker recorded nothing for, which reach any.
        unknown: HashSet<std::string::String>,
    }
    impl Reached<'_> {
        fn access(&mut self, at: u32, name: &str) {
            match self
                .checked
                .held_iterators
                .generator_reach
                .get(&InstancePosition::from_oxc(at))
            {
                Some(reached) => self.methods.extend(reached),
                None => {
                    self.unknown.insert(name.to_owned());
                }
            }
        }
    }
    impl<'a> Visit<'a> for Reached<'_> {
        fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
            let at = InstancePosition::from_oxc(member.property.span.start);
            let facts = &self.checked.object_facts;
            // This checked occurrence reads or writes scalar field storage, not a method.
            // Its receiver and nested expressions may still name one.
            if facts
                .primitive_field_references
                .get(&at)
                .is_none_or(|target| facts.object_field_references.get(&at) != Some(target))
            {
                self.access(member.property.span.start, &member.property.name);
            }
            walk::walk_static_member_expression(self, member);
        }
        fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
            if let Expression::StringLiteral(key) = &member.expression
                && let Some(value) = key.value.as_str()
            {
                self.access(key.span.start, value);
            }
            walk::walk_computed_member_expression(self, member);
        }
    }
    let mut reached = Reached {
        checked,
        methods: HashSet::default(),
        unknown: HashSet::default(),
    };
    if expanded {
        reached.visit_program(program);
    }
    let methods = class_generators(program, scoping)
        .into_keys()
        .collect::<HashSet<_>>();
    let functions: HashSet<SymbolId> = module_generators(program).into_keys().collect();
    let mut pruned = false;
    program.body.retain(|statement| {
        if !expanded {
            return true;
        }
        let Statement::FunctionDeclaration(function) = statement else {
            return true;
        };
        let Some(symbol) = function.id.as_ref().and_then(|id| id.symbol_id.get()) else {
            return true;
        };
        let unused =
            functions.contains(&symbol) && scoping.get_resolved_references(symbol).next().is_none();
        pruned |= unused;
        !unused
    });
    for class in top_level::classes_mut(program) {
        let Some(class_symbol) = class.id.as_ref().and_then(|id| id.symbol_id.get()) else {
            continue;
        };
        class.body.body.retain(|element| {
            let ClassElement::MethodDefinition(method) = element else {
                return true;
            };
            let PropertyKey::StaticIdentifier(name) = &method.key else {
                return true;
            };
            let name = name.name.as_str();
            if !methods.contains(&(class_symbol, name.to_owned(), method.r#static)) {
                return true;
            }
            // A negative checked receipt belongs only to this actual authored occurrence,
            // not a generic or synthetic method whose span projects to the same source.
            if checked
                .held_iterators
                .unreferenced_method(InstancePosition::from_oxc(method.key.span().start))
            {
                pruned = true;
                return false;
            }
            if !expanded {
                return true;
            }
            // Why by the text: a generic class's copy carries its instance in its spans, and the
            // checker reaches the method of the template.
            let position = InstancePosition::from_oxc(method.key.span().start);
            let mentioned = reached.methods.contains(&position)
                || reached
                    .methods
                    .contains(&InstancePosition::authored(position.offset))
                || reached.unknown.contains(name);
            pruned |= !mentioned;
            mentioned
        });
    }
    pruned
}

/// Whether a type annotation holds a `typeof` query.
fn has_type_query(annotation: &TSTypeAnnotation<'_>) -> bool {
    struct Query(bool);
    impl<'a> Visit<'a> for Query {
        fn visit_ts_type_query(&mut self, _: &TSTypeQuery<'a>) {
            self.0 = true;
        }
    }
    let mut query = Query(false);
    query.visit_ts_type_annotation(annotation);
    query.0
}
