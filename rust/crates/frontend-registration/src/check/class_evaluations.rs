//! The checked consumers of a local or returned class evaluation. A layout describes
//! the available slots, never which invocation installed those slots.
use super::called_body::CalledBodies;
use super::registration::SymbolAt;
use super::shared_writes::flow::whole;
use super::value_flow::order::{Order, declaration_statement, direct_member};
use super::value_flow::{self, ElementReads, Sink, Source, Sources};
use super::*;
use crate::edit_set::EditSet;
use crate::files::GlobalPosition as _;
use std::ops::Range;

#[derive(Default)]
pub(crate) struct Instances {
    type_names: Vec<Range<usize>>,
    constructions: Vec<Construction>,
    tests: Vec<(Range<usize>, Range<usize>)>,
}

struct Construction {
    site: Range<usize>,
    receiver: Range<usize>,
    first_argument: Option<usize>,
}

/// Offset of the object literal in the text `Instances::emit` opens an instance without members with.
pub(crate) const EMPTY_INSTANCE_LITERAL: usize = 1;

impl Instances {
    pub(crate) fn needs_layout(&self) -> bool {
        !self.type_names.is_empty()
    }

    pub(crate) fn has_constructions(&self) -> bool {
        !self.constructions.is_empty()
    }

    /// Returns the replaced ranges whose text opens the object literal of an instance without
    /// members, so that the writer can record where each literal ends up.
    pub(crate) fn emit(
        self,
        edits: &mut EditSet<'_>,
        key: &str,
        layout: Option<&str>,
    ) -> Vec<Range<usize>> {
        let mut literals = Vec::new();
        if let Some(layout) = layout {
            for name in self.type_names {
                edits.replace(name, layout.to_owned());
            }
        }
        // Keep each receiver expression in place. In particular a conditional
        // can select a different evaluation every time this site executes.
        for Construction {
            site,
            receiver,
            first_argument,
        } in self.constructions
        {
            if let Some(layout) = layout {
                edits.replace(site.start..receiver.start, format!("new {layout}(("));
                if let Some(first) = first_argument {
                    // Leave authored arguments in place, including their own nested edits.
                    edits.replace(receiver.end..first, "), ");
                } else {
                    edits.replace(receiver.end..site.end, "))");
                }
            } else {
                let opening = site.start..receiver.start;
                edits.replace(opening.clone(), format!("({{ {key}: ("));
                edits.replace(receiver.end..site.end, ") })");
                literals.push(opening);
            }
        }
        for (site, operator) in self.tests {
            edits.insert(site.start, "((");
            edits.replace(operator, format!(").{key} === ("));
            edits.insert(site.end, "))");
        }
        literals
    }

    /// A selected environment record that carries static methods shares one
    /// printable wrapper object with its constructed instance slots and methods.
    pub(crate) fn emit_wrapped_with_layout(
        self,
        edits: &mut EditSet<'_>,
        key: &str,
        instance_members: &str,
    ) {
        for Construction { site, receiver, .. } in self.constructions {
            edits.replace(site.start..receiver.start, format!("({{ {key}: ("));
            edits.replace(receiver.end..site.end, format!("), {instance_members} }})"));
        }
        for (site, operator) in self.tests {
            edits.insert(site.start, "((");
            edits.replace(operator, format!(").{key} === ("));
            edits.insert(site.end, "))");
        }
    }
}

/// Complete actual occurrences of one mutable lexical binding in the
/// retained syntax. The checker joins these to its own unique declaration,
/// reference census and assignment authority before any edit is emitted.
pub(crate) struct MutableCapture {
    pub binding: (u32, u32),
    pub uses: HashMap<(u32, u32), (bool, bool)>,
    pub entry_reads: HashSet<(u32, u32)>,
}

#[derive(Clone, Copy)]
enum CaptureActivation {
    Ordinary(P<Node>),
    ClosedGenerator(P<Node>),
}

impl CaptureActivation {
    fn owner(self) -> P<Node> {
        match self {
            Self::Ordinary(owner) | Self::ClosedGenerator(owner) => owner,
        }
    }
}

fn mutable_captures(
    checker: &mut Checker,
    source: &str,
    class: P<Node>,
    activation: CaptureActivation,
    nodes: &[P<Node>],
    references: &HashMap<P<tsrs_ast::Symbol>, Vec<P<Node>>>,
    captures: &[MutableCapture],
) -> Option<Vec<Primitive>> {
    use super::mutable_captures::{self, Placement};
    let factory = activation.owner();
    let at = class.global_pos()?;
    let mut kinds = Vec::new();
    for demand in captures {
        let declaration = nodes.iter().copied().find(|node| {
            node.name().is_some_and(|name| {
                name.global_pos()
                    .is_some_and(|pos| tsrs_scanner::skip_trivia(source, pos) == demand.binding.0)
                    && name.global_end() == Some(demand.binding.1)
            })
        })?;
        let name = declaration.name()?;
        let symbol = checker.symbol_at(name)?;
        if symbol.declarations() != [declaration]
            || symbol.value_declaration() != Some(declaration)
            || super::value_flow::enclosing_function(declaration) != Some(factory)
        {
            return None;
        }
        let placed = mutable_captures::placement(checker, declaration, declaration, at)?;
        // The original scalar before publication is the initialized parameter
        // value. Before-body read-only uses stay raw; later uses share the cell.
        // Only the common exact earlier-parameter receipt of a closed copied
        // activation can authorize this phase distinction.
        let entry_reads: HashSet<_> = match placed {
            Placement::ParameterEntry { owner, reads } if matches!(activation, CaptureActivation::ClosedGenerator(actual) if actual == owner) => {
                reads
                    .into_iter()
                    .map(|read| {
                        Some((
                            tsrs_scanner::skip_trivia(source, read.global_pos()?),
                            read.global_end()?,
                        ))
                    })
                    .collect::<Option<_>>()?
            }
            placed if placed.ordinary() => HashSet::default(),
            _ => return None,
        };
        if entry_reads != demand.entry_reads {
            return None;
        }
        let declared = super::element_types::symbol_type(checker, symbol);
        let kind = Primitive::exact_checked(checker, declared)?;
        let mut observed = HashMap::default();
        let mut assigned = false;
        for &reference in references.get(&symbol)? {
            if reference == name {
                continue;
            }
            if (!tsrs_ast::is_expression_node(reference)
                && crate::symbol_uses::shorthand_name(reference).is_none())
                || is_nameof_argument(checker, reference)
            {
                return None;
            }
            let owner = super::value_flow::enclosing_function(reference)?;
            if owner != factory
                && !(owner.kind() == Kind::MethodDeclaration && owner.parent() == Some(class))
            {
                // A separate closure or evaluation needs the same shared cell
                // transport proof before it can participate in this plan.
                return None;
            }
            if declaration.kind() == Kind::VariableDeclaration
                && reference.global_pos()? < declaration.global_end()?
            {
                return None;
            }
            if let Some(write) = super::value_flow::write_of(reference) {
                if !write.is_direct()
                    || write.deletes
                    || ordinary_primitive(checker, write.node) != Some(kind)
                    || write
                        .value
                        .is_some_and(|value| ordinary_primitive(checker, value) != Some(kind))
                {
                    return None;
                }
                assigned = true;
            }
            if ordinary_primitive(checker, reference) != Some(kind) {
                return None;
            }
            let occurrence = (
                tsrs_scanner::skip_trivia(source, reference.global_pos()?),
                reference.global_end()?,
            );
            if observed
                .insert(occurrence, super::value_flow::accessed(reference))
                .is_some()
            {
                return None;
            }
        }
        if !assigned || observed != demand.uses {
            return None;
        }
        kinds.push(kind);
    }
    Some(kinds)
}

fn ordinary_primitive(checker: &mut Checker, node: P<Node>) -> Option<Primitive> {
    let ty = if crate::symbol_uses::shorthand_name(node).is_some() {
        super::element_types::shorthand_value_type(checker, node)
    } else {
        checker.get_type_at_location(node)
    };
    let widened = checker.get_widened_literal_type_exported(ty);
    Primitive::exact_checked(checker, widened)
}

pub(crate) struct Returned {
    pub instances: Instances,
    pub captures: Vec<Primitive>,
    pub environment_type: Option<String>,
}

fn authored_span(source: &str, node: P<Node>) -> Option<Range<usize>> {
    let lo = tsrs_scanner::skip_trivia(source, node.global_pos()?);
    Some(lo as usize..node.global_end()? as usize)
}

fn with_class<T>(
    source: &str,
    binding: u32,
    start: u32,
    consume: impl FnOnce(&InputProgram, &mut Checker, &[P<Node>], P<Node>, P<Node>) -> Option<T>,
) -> Option<T> {
    let program = input_program(source);
    let ctx = &program.context;
    if !verdict(&program).messages.is_empty() {
        return None;
    }
    let file = program.get_source_file(&crate::check::input_path())?;
    let mut checker = program.get_type_checker_for_file(ctx, file);
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let class = *nodes.iter().find(|node| {
        matches!(node.kind(), Kind::ClassDeclaration | Kind::ClassExpression)
            && authored_span(source, **node).is_some_and(|range| range.start == start as usize)
    })?;
    let declaration = if class.kind() == Kind::ClassExpression {
        class.parent()?
    } else {
        class
    };
    if authored_span(source, declaration.name()?)?.start != binding as usize {
        return None;
    }
    consume(&program, &mut checker, &nodes, class, declaration)
}

#[derive(Default)]
pub(crate) struct MethodCaptures {
    // Authored reference to the exact lexical declaration chosen for its slot.
    pub reads: std::collections::HashMap<u32, (u32, u32)>,
    pub headers: std::collections::HashSet<u32>,
}

fn represented_capture(
    checker: &mut Checker,
    source: &str,
    owner: P<Node>,
    node: P<Node>,
    declaration: P<Node>,
    remaining: &mut std::collections::HashMap<u32, (u32, u32)>,
    headers: &std::collections::HashSet<u32>,
) -> Option<()> {
    let name = declaration.name()?;
    let symbol = checker.symbol_at(name)?;
    let declared = super::element_types::symbol_type(checker, symbol);
    let widened = checker.get_widened_literal_type_exported(declared);
    let kind = Primitive::exact_checked(checker, widened)?;
    let span = authored_span(source, name)?;
    let at = authored_span(source, node)?.start as u32;
    if remaining.remove(&at)? != (span.start as u32, span.end as u32)
        || value_flow::enclosing_function(declaration)? != owner
        || is_nameof_argument(checker, node)
        || symbol.declarations() != [declaration]
        || ordinary_primitive(checker, node) != Some(kind)
    {
        return None;
    }
    if headers.contains(&(span.start as u32))
        && !super::mutable_captures::written_by_header_only(
            checker,
            source,
            declaration,
            declaration,
        )
    {
        return None;
    }
    Some(())
}

fn check_method_bindings(
    checker: &mut Checker,
    source: &str,
    class: P<Node>,
    owner: P<Node>,
    declared: &mut StaticDeclarations,
    captures: &MethodCaptures,
) -> Option<()> {
    let mut remaining = captures.reads.clone();
    let file = tsrs_ast::get_source_file_of_node(class)?;
    for &method in &declared.methods {
        let before = remaining.len();
        if super::literal_methods::unrepresented_outer_binding(
            checker,
            method,
            |checker, node, declaration| {
                if tsrs_ast::get_source_file_of_node(declaration) != Some(file) {
                    return false;
                }
                represented_capture(
                    checker,
                    source,
                    owner,
                    node,
                    declaration,
                    &mut remaining,
                    &captures.headers,
                )
                .is_none()
            },
        ) {
            return None;
        }
        // Relocated outer reads now go through the selected receiver,
        // even when the authored method had no explicit use of this.
        if remaining.len() != before {
            declared.receiver_free.remove(&method);
        }
    }
    remaining.is_empty().then_some(())
}

/// Join every relocated occurrence to the checked binding and its actual owner.
pub(crate) fn method_captures(
    source: &str,
    binding: u32,
    start: u32,
    names: &std::collections::HashSet<(u32, u32)>,
    captures: &MethodCaptures,
    mutable: &[MutableCapture],
) -> Option<Vec<Primitive>> {
    with_class(
        source,
        binding,
        start,
        |program, checker, nodes, class, _| {
            let owner = value_flow::enclosing_function(class)?;
            let references = source::reference_inventory(checker, nodes, |_| {});
            let copied = value_flow::is_generator(owner);
            if owner.modifier_flags().contains(ModifierFlags::Async)
                || (copied
                    && !super::held_generators::closed_capture_activation(
                        checker,
                        program,
                        nodes,
                        owner,
                        &references,
                    ))
            {
                return None;
            }
            let mut declared = static_declarations(source, class, names, None)?;
            check_method_bindings(checker, source, class, owner, &mut declared, captures)?;
            let activation = if copied {
                CaptureActivation::ClosedGenerator(owner)
            } else {
                CaptureActivation::Ordinary(owner)
            };
            mutable_captures(
                checker,
                source,
                class,
                activation,
                nodes,
                &references,
                mutable,
            )
        },
    )
}

pub(crate) struct ReturnedInputs<'a> {
    pub capture_reads: &'a std::collections::HashSet<u32>,
    pub mutable: &'a [MutableCapture],
    pub static_methods: Option<&'a std::collections::HashSet<(u32, u32)>>,
    pub detached_static_methods: Option<&'a std::collections::HashSet<(u32, u32)>>,
    pub method_bearing_layout: bool,
    pub method_captures: &'a MethodCaptures,
}

pub(crate) fn returned(
    source: &str,
    binding: u32,
    start: u32,
    inputs: ReturnedInputs<'_>,
) -> Option<Returned> {
    with_class(
        source,
        binding,
        start,
        |program, checker, nodes, class, declaration| {
            returned_checked(source, program, checker, nodes, class, declaration, inputs)
        },
    )
}

fn returned_checked(
    source: &str,
    program: &InputProgram,
    checker: &mut Checker,
    nodes: &[P<Node>],
    class: P<Node>,
    declaration: P<Node>,
    inputs: ReturnedInputs<'_>,
) -> Option<Returned> {
    let factory = value_flow::enclosing_function(class)?;
    if factory.kind() != Kind::FunctionDeclaration
        || factory.parent()?.kind() != Kind::SourceFile
        || factory
            .modifier_flags()
            .intersects(ModifierFlags::Export | ModifierFlags::Async)
        || factory.type_node().is_some()
        || value_flow::is_generator(factory)
    {
        return None;
    }
    let body = factory.body()?;
    let mut returns = Vec::new();
    tsrs_ast::for_each_return_statement(body, |statement| {
        returns.push(statement);
        false
    });
    let [exit] = returns[..] else { return None };
    let result = exit.expression()?;
    let mut flow = EvaluationFlow::new(checker, nodes, class, None);
    if let Some(methods) = inputs.static_methods {
        let mut declared =
            static_declarations(source, class, methods, inputs.detached_static_methods)?;
        if !inputs.method_captures.reads.is_empty() {
            // Only the mixed layout retains the selected factory result as
            // the type home for the method-bearing environment.
            if !inputs.method_bearing_layout {
                return None;
            }
            check_method_bindings(
                flow.checker,
                source,
                class,
                factory,
                &mut declared,
                inputs.method_captures,
            )?;
        }
        flow.static_methods = declared.methods;
        flow.receiver_free_static_methods = declared.receiver_free;
    } else if !inputs.method_captures.reads.is_empty()
        || inputs
            .detached_static_methods
            .is_some_and(|detached| !detached.is_empty())
    {
        return None;
    }
    if result.kind() != Kind::Identifier
        || flow.checker.symbol_at(result)?.declarations() != [declaration]
        || !flow.order.precedes(direct_member(class)?, exit)?
    {
        return None;
    }
    let capture_types = mutable_captures(
        flow.checker,
        source,
        class,
        CaptureActivation::Ordinary(factory),
        nodes,
        &flow.references,
        inputs.mutable,
    )?;
    let mut calls = CalledBodies::default();
    let mut evaluations = HashSet::default();
    let symbol = flow.checker.symbol_at(factory.name()?)?;
    if symbol.declarations() != [factory] {
        return None;
    }
    let mut names = whole::Names::default();
    for &reference in flow.references.get(&symbol)? {
        if Some(reference) == factory.name() {
            continue;
        }
        if let Some(query) = super::lexical_type_homes::enclosing_query(reference) {
            let annotation = query.parent()?;
            let parameter = annotation.parent()?;
            if annotation.kind() != Kind::TypeReference
                || annotation.type_arguments() != [query]
                || query.as_type_query_node().expr_name != reference
                || parameter.kind() != Kind::Parameter
                || parameter.type_node() != Some(annotation)
                || flow
                    .checker
                    .symbol_at(annotation.as_type_reference_node().type_name())?
                    != return_type_utility(program, flow.checker, factory.parent()?)?
            {
                return None;
            }
            let arguments =
                whole::stable_parameter_arguments(flow.checker, nodes, &mut names, parameter)?;

            let name = parameter.name()?;
            let binding = flow.checker.symbol_at(name)?;
            for argument in arguments {
                flow.constructor_arguments.insert(argument, binding);
            }
            continue;
        }
        let Sink::Callee(call) = value_flow::sink(reference) else {
            return None;
        };
        if call.kind() != Kind::CallExpression || calls.of(flow.checker, nodes, call)? != factory {
            return None;
        }
        evaluations.insert(call);
    }
    flow.members(source, inputs.capture_reads)?;
    let instances = flow.instances(source, &evaluations)?;
    let environment_type = if inputs.method_bearing_layout {
        Some(selected_factory_result(
            program,
            flow.checker,
            factory,
            symbol,
        )?)
    } else {
        None
    };
    Some(Returned {
        instances,
        captures: capture_types,
        environment_type,
    })
}

/// The generated instance layout must refer to the actual method-owning
/// factory result, not a structural restatement of its data fields or methods.
/// Authenticate both names at the source-file home of that generated layout.
fn selected_factory_result(
    program: &InputProgram,
    checker: &mut Checker,
    factory: P<Node>,
    symbol: P<tsrs_ast::Symbol>,
) -> Option<String> {
    let root = factory.parent()?;
    let name = factory.name()?.text();
    if !factory.type_parameters().is_empty()
        || checker.resolve_name_exported(name, root, SymbolFlags::Value, false) != Some(symbol)
    {
        return None;
    }
    return_type_utility(program, checker, root)?;
    Some(format!("ReturnType<typeof {name}>"))
}

fn return_type_utility(
    program: &InputProgram,
    checker: &mut Checker,
    root: P<Node>,
) -> Option<P<tsrs_ast::Symbol>> {
    let utility = checker.resolve_name_exported("ReturnType", root, SymbolFlags::Type, false)?;
    if checker.get_global_symbol_exported("ReturnType", SymbolFlags::Type, None) != Some(utility)
        || !super::library_identity::only_default_library_declarations(
            program,
            utility.declarations(),
        )
    {
        return None;
    }
    Some(utility)
}

/// Every use of the local constructor binding is authenticated in its actual
/// activation. The storage layout is shared with returned evaluations.
pub(crate) struct Local {
    pub instances: Instances,
    pub references: std::collections::HashSet<(u32, u32)>,
}

pub(crate) struct LocalInputs<'a> {
    pub static_methods: Option<&'a std::collections::HashSet<(u32, u32)>>,
    pub instance_captures: Option<&'a std::collections::HashMap<u32, (u32, u32)>>,
}

/// Whether `declaration` is the checked immutable header of a synchronous
/// `for...of` loop whose body actually contains this class.
fn iteration_header(class: P<Node>, declaration: P<Node>) -> bool {
    let iteration = declaration.parent().and_then(|list| list.parent());
    iteration.is_some_and(|statement| {
        statement.kind() == Kind::ForOfStatement
            && statement
                .as_for_in_or_of_statement()
                .await_modifier()
                .is_none()
            && tsrs_ast::is_var_const(declaration)
            && tsrs_ast::is_node_descendant_of(
                class,
                statement.as_for_in_or_of_statement().statement(),
            )
    })
}

/// A distinct immutable local initialized by an actual checked read of this
/// copied activation's iteration value, possibly through stable const aliases.
/// Each step uses the existing value binding and checked initialization order;
/// the final source must be an iteration header in the same owner activation.
fn initialized_iteration_local(
    checker: &mut Checker,
    class: P<Node>,
    owner: P<Node>,
    node: P<Node>,
    declaration: P<Node>,
) -> bool {
    let Some((actual, mut initializer)) = super::held_literal::constant_at(checker, node) else {
        return false;
    };
    if actual != declaration
        || value_flow::enclosing_function(actual) != Some(owner)
        || iteration_header(class, actual)
        || !tsrs_ast::is_var_const(actual)
        || actual
            .name()
            .is_none_or(|name| name.kind() != Kind::Identifier)
    {
        return false;
    }
    let mut seen = std::collections::HashSet::new();
    loop {
        if !seen.insert(initializer) {
            return false;
        }
        let expression = tsrs_ast::skip_parentheses(initializer);
        if expression.kind() != Kind::Identifier {
            return false;
        }
        let Some(symbol) = super::registration::use_symbol(checker, expression) else {
            return false;
        };
        let Some(source) = symbol.value_declaration() else {
            return false;
        };
        if symbol.declarations() != [source]
            || value_flow::enclosing_function(source) != Some(owner)
            || !tsrs_ast::is_var_const(source)
        {
            return false;
        }
        if iteration_header(class, source) {
            return true;
        }
        let Some((next, source_initializer)) =
            super::held_literal::constant_at(checker, expression)
        else {
            return false;
        };
        if next != source {
            return false;
        }
        initializer = source_initializer;
    }
}

/// Join a local instance's captured reads to the same checked declaration
/// receipt used by ordinary method captures. The actual iteration body and
/// checked initialization order, not the later copied name, establish readiness.
fn instance_snapshot_captures(
    checker: &mut Checker,
    source: &str,
    class: P<Node>,
    owner: P<Node>,
    captures: &std::collections::HashMap<u32, (u32, u32)>,
) -> Option<()> {
    let file = tsrs_ast::get_source_file_of_node(class)?;
    let mut remaining = captures.clone();
    let headers = std::collections::HashSet::new();
    for &method in class.members().iter() {
        if !tsrs_ast::is_method_declaration(method)
            || method.modifier_flags().contains(ModifierFlags::Static)
        {
            continue;
        }
        if super::literal_methods::unrepresented_outer_binding(
            checker,
            method,
            |checker, node, declaration| {
                if tsrs_ast::get_source_file_of_node(declaration) != Some(file)
                    || value_flow::enclosing_function(declaration).is_none()
                {
                    return false;
                }
                if !tsrs_ast::is_var_const(declaration)
                    || super::value_flow::write_of(node).is_some()
                {
                    return true;
                }
                let ready = iteration_header(class, declaration)
                    || initialized_iteration_local(checker, class, owner, node, declaration);
                !ready
                    || represented_capture(
                        checker,
                        source,
                        owner,
                        node,
                        declaration,
                        &mut remaining,
                        &headers,
                    )
                    .is_none()
            },
        ) {
            return None;
        }
    }
    remaining.is_empty().then_some(())
}

pub(crate) fn local(
    source: &str,
    binding: u32,
    start: u32,
    inputs: LocalInputs<'_>,
) -> Option<Local> {
    with_class(
        source,
        binding,
        start,
        |_program, checker, nodes, class, declaration| {
            let owner = value_flow::enclosing_function(class)?;
            if owner.modifier_flags().contains(ModifierFlags::Async) {
                return None;
            }
            if let Some(captures) = inputs.instance_captures {
                instance_snapshot_captures(checker, source, class, owner, captures)?;
            }
            let home = LocalHome {
                owner,
                declaration: direct_member(class)?,
            };
            let name = declaration.name()?;
            let symbol = checker.symbol_at(name)?;
            if symbol.declarations() != [declaration] {
                return None;
            }
            let mut flow = EvaluationFlow::new(checker, nodes, class, Some(home));
            if let Some(methods) = inputs.static_methods {
                let declared = static_declarations(source, class, methods, None)?;
                flow.static_methods = declared.methods;
                flow.receiver_free_static_methods = declared.receiver_free;
            }
            let mut type_names = Vec::new();
            let mut origins = HashSet::default();
            let mut references = std::collections::HashSet::new();
            for reference in flow.references.get(&symbol)?.clone() {
                if reference == name {
                    continue;
                }
                let span = authored_span(source, reference)?;
                if authored_span(source, class)?.contains(&span.start) {
                    // Own methods may access the already selected static slots.
                    let Sink::Member(access) = value_flow::sink(reference) else {
                        return None;
                    };
                    flow.member(access, true)?;
                    continue;
                }
                references.insert((span.start as u32, span.end as u32));
                let parent = reference.parent()?;
                if parent.kind() == Kind::TypeReference
                    && parent.as_type_reference_node().type_name() == reference
                    && parent.type_arguments().is_empty()
                    && super::lexical_type_homes::source_checked_type_node(flow.checker, parent)?
                        == flow.checker.get_declared_type_of_symbol_exported(symbol)
                {
                    flow.annotations.insert(parent);
                    type_names.push(span);
                    continue;
                }
                flow.at_home(reference)?;
                origins.insert(reference);
            }
            flow.members(source, &std::collections::HashSet::new())?;
            let mut instances = flow.instances(source, &origins)?;
            instances.type_names = type_names;
            Some(Local {
                instances,
                references,
            })
        },
    )
}

struct StaticDeclarations {
    methods: HashSet<P<Node>>,
    receiver_free: HashSet<P<Node>>,
}

fn static_declarations(
    source: &str,
    class: P<Node>,
    names: &std::collections::HashSet<(u32, u32)>,
    receiver_free: Option<&std::collections::HashSet<(u32, u32)>>,
) -> Option<StaticDeclarations> {
    let mut methods = HashSet::default();
    let mut detached = HashSet::default();
    for &member in class.members().iter() {
        if tsrs_ast::is_method_declaration(member)
            && member.modifier_flags().contains(ModifierFlags::Static)
        {
            let span = authored_span(source, member.name()?)?;
            let name = (span.start as u32, span.end as u32);
            if !names.contains(&name) {
                return None;
            }
            if receiver_free.is_some_and(|free| free.contains(&name)) {
                detached.insert(member);
            }
            methods.insert(member);
        }
    }
    let detached_count = receiver_free.map_or(0, std::collections::HashSet::len);
    (methods.len() == names.len() && !methods.is_empty() && detached.len() == detached_count)
        .then_some(StaticDeclarations {
            methods,
            receiver_free: detached,
        })
}

#[derive(Clone, Copy)]
struct LocalHome {
    owner: P<Node>,
    declaration: P<Node>,
}

struct EvaluationFlow<'a> {
    nodes: &'a [P<Node>],
    calls: CalledBodies,
    constructor_arguments: HashMap<P<Node>, P<tsrs_ast::Symbol>>,
    annotations: HashSet<P<Node>>,
    arguments: HashSet<P<Node>>,
    assigned: std::cell::OnceCell<HashSet<P<Node>>>,
    class: P<Node>,
    references: HashMap<P<tsrs_ast::Symbol>, Vec<P<Node>>>,
    order: Order,
    sources: Sources,
    checker: &'a mut Checker,
    home: Option<LocalHome>,
    static_methods: HashSet<P<Node>>,
    receiver_free_static_methods: HashSet<P<Node>>,
}

impl<'a> EvaluationFlow<'a> {
    fn new(
        checker: &'a mut Checker,
        nodes: &'a [P<Node>],
        class: P<Node>,
        home: Option<LocalHome>,
    ) -> Self {
        let mut order = Order::default();
        let references = source::reference_inventory(checker, nodes, |node| {
            if node.kind() == Kind::Block {
                order.block(node);
            }
        });
        let sources = Sources::new(checker, nodes, &[]);
        Self {
            nodes,
            calls: CalledBodies::default(),
            constructor_arguments: HashMap::default(),
            annotations: HashSet::default(),
            arguments: HashSet::default(),
            assigned: Default::default(),
            class,
            references,
            order,
            sources,
            checker,
            home,
            static_methods: HashSet::default(),
            receiver_free_static_methods: HashSet::default(),
        }
    }

    fn at_home(&self, value: P<Node>) -> Option<()> {
        let owner = value_flow::enclosing_function(value)?;
        if let Some(home) = self.home {
            (owner == home.owner
                && self
                    .order
                    .precedes(home.declaration, direct_member(value)?)?)
            .then_some(())
        } else {
            (!value_flow::is_generator(owner)
                && !owner.modifier_flags().contains(ModifierFlags::Async))
            .then_some(())
        }
    }

    /// A method may neither leak its receiver nor expose a detached
    /// prototype method. The original name must remain observable to nameof.
    fn members(
        &mut self,
        source: &str,
        capture_reads: &std::collections::HashSet<u32>,
    ) -> Option<()> {
        let mut members = Vec::new();
        collect_nodes(self.class, &mut members);
        for node in members {
            // A replacement object would not carry the selected evaluation.
            if tsrs_ast::is_constructor_declaration(node)
                && tsrs_ast::for_each_return_statement(node.body()?, |_| true)
            {
                return None;
            }
            if !capture_reads.is_empty()
                && node.kind() == Kind::Identifier
                && capture_reads.contains(&tsrs_scanner::skip_trivia(source, node.global_pos()?))
                && is_nameof_argument(self.checker, node)
            {
                return None;
            }
            if node.kind() == Kind::ThisKeyword {
                let Sink::Member(access) = value_flow::sink(node) else {
                    return None;
                };
                let static_side = value_flow::enclosing_function(node)
                    .is_some_and(|method| self.static_methods.contains(&method))
                    || wrappers::outer(access, wrappers::TYPED)
                        .parent()
                        .is_some_and(|parent| {
                            tsrs_ast::is_property_declaration(parent)
                                && parent.modifier_flags().contains(ModifierFlags::Static)
                        });
                self.member(access, static_side)?;
            }
        }
        Some(())
    }

    fn instances(&mut self, source: &str, origins: &HashSet<P<Node>>) -> Option<Instances> {
        let mut builds = HashSet::default();
        let (right, observed_constructor) = self.consumers(origins, true, &mut builds)?;
        let (left, _) = self.consumers(&builds, false, &mut HashSet::default())?;
        self.close_arguments()?;
        if left != right || (builds.is_empty() && !observed_constructor) {
            return None;
        }
        let mut plan = Instances::default();
        for build in builds {
            if !build.arguments().is_empty() {
                let constructor = self
                    .checker
                    .get_resolved_signature_exported(build)
                    .declaration()?;
                if self.home.is_some()
                    || !tsrs_ast::is_constructor_declaration(constructor)
                    || constructor.parent() != Some(self.class)
                    || constructor.parameters().len() != build.arguments().len()
                {
                    return None;
                }
                for (&parameter, &argument) in constructor
                    .parameters()
                    .iter()
                    .zip(build.arguments().iter())
                {
                    // Contextually typed arguments can be regular literals, which
                    // fresh-literal widening leaves unchanged.
                    let actual = self.checker.get_type_at_location(argument);
                    let base = self.checker.get_base_type_of_literal_type_exported(actual);
                    if tsrs_ast::is_spread_element(argument)
                        || ordinary_primitive(self.checker, parameter.name()?)?
                            != Primitive::exact_checked(self.checker, base)?
                    {
                        return None;
                    }
                }
            }

            let first_argument = if let Some(&first) = build.arguments().first() {
                Some(authored_span(source, first)?.start)
            } else {
                None
            };
            plan.constructions.push(Construction {
                site: authored_span(source, build)?,
                receiver: authored_span(source, build.expression()?)?,
                first_argument,
            });
        }
        for test in right {
            // Opening parentheses at the beginning of a statement could
            // turn a preceding expression into a call across an ASI boundary.
            if authored_span(source, direct_member(test)?)?.start
                == authored_span(source, test)?.start
            {
                return None;
            }
            plan.tests.push((
                authored_span(source, test)?,
                authored_span(source, test.as_binary_expression().operator_token())?,
            ));
        }
        Some(plan)
    }

    /// Whether this selected receiver is invoked as an authenticated static method.
    fn member(&mut self, access: P<Node>, static_side: bool) -> Option<bool> {
        let field = self
            .checker
            .get_symbol_at_location_exported(access.name()?)?;
        let [slot] = field.declarations()[..] else {
            return None;
        };
        if slot.parent() != Some(self.class)
            || slot.modifier_flags().contains(ModifierFlags::Static) != static_side
        {
            return None;
        }
        if tsrs_ast::is_property_declaration(slot) {
            return Some(false);
        }
        if !tsrs_ast::is_method_declaration(slot) {
            return None;
        }
        match value_flow::sink(access) {
            Sink::Callee(call) if tsrs_ast::is_call_expression(call) => {
                if !static_side {
                    return Some(false);
                }
                return (self.static_methods.contains(&slot)
                    && access.question_dot_token().is_none()
                    && call.question_dot_token().is_none()
                    && self
                        .checker
                        .get_resolved_signature_exported(call)
                        .declaration()
                        == Some(slot))
                .then_some(true);
            }
            Sink::Callee(_) | Sink::Tag(_) | Sink::Declares(_) => return None,
            _ => {}
        }
        // A detached read carries the selected evaluation only when the
        // method itself uses no dynamic receiver. The shared callable closure
        // conversion then supplies the lexical class environment.
        if !(static_side
            && self.receiver_free_static_methods.contains(&slot)
            && access.question_dot_token().is_none()
            && !tsrs_ast::is_write_access(access))
        {
            return None;
        }
        self.method_value(access)?;
        Some(true)
    }

    /// A detached method value stays in the closed local callable flow of an
    /// activation: const aliases, conditional choices, equality and direct
    /// calls. Returning, passing, storing or any unknown use is an escape.
    fn method_value(&mut self, value: P<Node>) -> Option<()> {
        let home = value_flow::enclosing_function(value)?;
        let mut pending = vec![value];
        let mut seen = HashSet::default();
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            if value_flow::enclosing_function(value) != Some(home) {
                return None;
            }
            self.at_home(value)?;
            match value_flow::sink(value) {
                Sink::Through(parent)
                    if parent.kind() == Kind::ConditionalExpression
                        || parent.kind() == Kind::ParenthesizedExpression =>
                {
                    pending.push(parent);
                }
                Sink::Initializes(binding)
                    if binding.kind() == Kind::VariableDeclaration
                        && tsrs_ast::is_var_const(binding)
                        && binding.type_node().is_none()
                        && binding
                            .name()
                            .is_some_and(|name| name.kind() == Kind::Identifier) =>
                {
                    if value_flow::enclosing_function(binding) != Some(home) {
                        return None;
                    }
                    let statement = declaration_statement(binding)?;
                    let symbol = self.checker.symbol_at(binding.name()?)?;
                    if symbol.declarations() != [binding] {
                        return None;
                    }
                    for &reference in self.references.get(&symbol)? {
                        if Some(reference) == binding.name() {
                            continue;
                        }
                        if !self
                            .order
                            .precedes_nested(statement, direct_member(reference)?)?
                        {
                            return None;
                        }
                        pending.push(reference);
                    }
                }
                Sink::Callee(call)
                    if tsrs_ast::is_call_expression(call)
                        && call.question_dot_token().is_none() => {}
                Sink::Compared => {}
                _ => return None,
            }
        }
        Some(())
    }

    // A query is not a read. Its annotation can nevertheless give a foreign
    // value the same structural type. Require every such input to be an
    // actual edge from the constructions of this evaluation family.
    fn close_arguments(&mut self) -> Option<()> {
        if self.annotations.is_empty() {
            return Some(());
        }
        let mut covered = HashSet::default();
        for &call in self.nodes {
            if call.kind() != Kind::CallExpression {
                continue;
            }
            let signature = self.checker.get_resolved_signature_exported(call);
            for (index, symbol) in signature.parameters().iter().enumerate() {
                let Some(annotation) = symbol
                    .value_declaration()
                    .and_then(|parameter| parameter.type_node())
                else {
                    continue;
                };
                if self.annotations.contains(&annotation) {
                    if !self.arguments.contains(call.arguments().get(index)?) {
                        return None;
                    }
                    covered.insert(annotation);
                }
            }
        }
        (self.annotations == covered).then_some(())
    }

    // A compatible signature alone cannot establish what will consume the
    // instance. Follow every actual target and check reads against this class.
    fn instance_argument(&mut self, call: P<Node>, value: P<Node>) -> Option<()> {
        if call.kind() != Kind::CallExpression {
            return None;
        }
        let index = super::shared_writes::flow::whole::position_of(call, value)?;
        let targets = self
            .calls
            .functions(self.checker, self.nodes, call.expression()?)?;
        if targets.is_empty() {
            return None;
        }
        let instance = self.checker.type_at(value);
        if instance.symbol()?.declarations() != [self.class] {
            return None;
        }
        for target in targets {
            let signature = self.checker.get_signature_from_declaration_exported(target);
            let parameter = signature.parameters().get(index)?.value_declaration()?;
            let name = parameter.name()?;
            let symbol = self.checker.symbol_at(name)?;
            if name.kind() != Kind::Identifier
                || symbol.declarations() != [parameter]
                || parameter.parent()? != target
                || !super::lexical_type_homes::source_required_parameter(
                    parameter,
                    self.assigned
                        .get_or_init(|| super::types::assigned_symbols(self.checker, self.nodes)),
                )
                || super::element_types::symbol_type(self.checker, symbol) != instance
            {
                return None;
            }
            for reference in self.references.get(&symbol)?.clone() {
                if reference == name {
                    continue;
                }
                let Sink::Member(access) = value_flow::sink(reference) else {
                    return None;
                };
                if tsrs_ast::is_write_access(access)
                    || value_flow::enclosing_function(reference)? != target
                {
                    return None;
                }
                self.member(access, false)?;
            }
        }
        self.arguments.insert(value);
        Some(())
    }

    // Follow every use forward, then ask Sources about the complete set
    // of incoming values at a join. Following only the outgoing edges
    // would silently admit a foreign arm of a conditional.
    fn consumers(
        &mut self,
        origins: &HashSet<P<Node>>,
        constructor: bool,
        builds: &mut HashSet<P<Node>>,
    ) -> Option<(HashSet<P<Node>>, bool)> {
        let mut pending: Vec<_> = origins.iter().copied().collect();
        let mut seen = HashSet::default();
        let mut tests = HashSet::default();
        let mut observed_constructor = false;
        let mut required = HashSet::default();
        let mut parameters = HashSet::default();
        let mut held = value_flow::HeldObjects::default();
        if constructor {
            // Each incoming argument must itself be reachable from a real factory call.
            required.extend(self.constructor_arguments.keys().copied());
        }
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            self.at_home(value)?;
            match value_flow::sink(value) {
                Sink::Through(parent)
                    if matches!(
                        parent.kind(),
                        Kind::ConditionalExpression | Kind::ParenthesizedExpression
                    ) =>
                {
                    self.sources.of(
                        self.checker,
                        parent,
                        false,
                        ElementReads::Refused,
                        false,
                        |_, origin, written| match origin {
                            Source::Made(node) if !written && origins.contains(&node) => Some(()),
                            _ => None,
                        },
                    )?;
                    pending.push(parent);
                }
                Sink::Initializes(binding)
                    if binding.kind() == Kind::VariableDeclaration
                        && tsrs_ast::is_var_const(binding)
                        && binding.type_node().is_none()
                        && binding.name()?.kind() == Kind::Identifier =>
                {
                    let statement = declaration_statement(binding)?;
                    let symbol = self.checker.symbol_at(binding.name()?)?;
                    if symbol.declarations() != [binding] {
                        return None;
                    }
                    for &reference in self.references.get(&symbol)? {
                        if Some(reference) == binding.name() {
                            continue;
                        }
                        if !constructor
                            && let Some((query, _)) = super::lexical_type_homes::source_query(
                                reference,
                                symbol,
                                |owner| owner == binding,
                            )
                        {
                            self.annotations.insert(query);
                            continue;
                        }
                        if !self
                            .order
                            .precedes_nested(statement, direct_member(reference)?)?
                        {
                            return None;
                        }
                        pending.push(reference);
                    }
                }
                Sink::Argument(_) if constructor => {
                    let symbol = *self.constructor_arguments.get(&value)?;
                    if parameters.insert(symbol) {
                        let parameter = symbol.value_declaration()?;
                        for &read in self.references.get(&symbol)? {
                            if Some(read) != parameter.name() {
                                if value_flow::enclosing_function(read)? != parameter.parent()? {
                                    return None;
                                }
                                pending.push(read);
                            }
                        }
                    }
                }
                Sink::Compared if constructor => {
                    // Both operands must select actual allocations of this family.
                    // Leave the comparison in place, including its evaluation order.
                    required.insert(value_flow::compared_with(value)?);
                    observed_constructor = true;
                }
                Sink::Property { literal, .. }
                    if constructor && literal.kind() == Kind::ObjectLiteralExpression =>
                {
                    let Sink::Initializes(binding) = value_flow::sink(literal) else {
                        return None;
                    };
                    let observations = held
                        .stable_record_observations(
                            self.checker,
                            self.nodes,
                            literal,
                            binding,
                            |_| false,
                        )?
                        .clone();
                    for access in observations {
                        let selected =
                            held.selected_record_member(self.checker, self.nodes, access)?;
                        if selected.producer == value {
                            pending.push(access);
                        }
                    }
                }
                Sink::Argument(call) if !constructor => self.instance_argument(call, value)?,
                Sink::Member(access) => {
                    if !constructor && tsrs_ast::is_write_access(access) {
                        return None;
                    }
                    observed_constructor |= self.member(access, constructor)?;
                }
                Sink::Callee(build) if constructor && build.kind() == Kind::NewExpression => {
                    builds.insert(build);
                }
                Sink::Unused if value.parent()?.kind() == Kind::BinaryExpression => {
                    let test = value.parent()?;
                    let binary = test.as_binary_expression();
                    if binary.operator_token().kind() != Kind::InstanceOfKeyword
                        || (binary.right() == value) != constructor
                    {
                        return None;
                    }
                    tests.insert(test);
                }
                _ => return None,
            }
        }
        required
            .is_subset(&seen)
            .then_some((tests, observed_constructor))
    }
}
