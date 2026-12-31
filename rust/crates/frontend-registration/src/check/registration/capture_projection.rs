//! The only additional printable type for a narrowed ordinary capture is an actual
//! checker flow receipt. No hypothetical reference or carrier-only type guess is used.
use super::*;
use crate::check::{
    type_projection::{
        GuardedCaptureCall, InitializedCapture, InitializerSource, NarrowedCapture, PrintableType,
        ReturnedParameter,
    },
    value_flow::enclosing_function,
};
use crate::files::GlobalPosition as _;
use tsrs_ast::{FlowFlags, FlowNode};

pub(super) use super::flow_conditions::FlowAuthority;
use super::flow_conditions::{
    Dependency, preceding_condition, preceding_invocation_condition, reaches_entry,
    unrelated_declaration,
};

pub(super) struct Candidate {
    pub declaration: P<Node>,
    pub function: P<Node>,
    pub span: InstanceSpan,
}

/// Exact source occurrences, distinguished from possible guarded home entries.
struct InvocationSites<'a> {
    calls: &'a [P<Node>],
    home_candidates: &'a [P<Node>],
}

pub(super) fn wanted(capture: &ClosureCapture) -> bool {
    capture.printable.is_none()
        && !capture.cell
        && !capture.deferred
        && matches!(
            capture.ty.payload,
            Some(crate::hir::PayloadKind::Scalar(_) | crate::hir::PayloadKind::Mixed(_))
        )
}

fn wanted_delayed(capture: &ClosureCapture) -> bool {
    capture.deferred
        && !capture.cell
        && capture.printable.is_none()
        && capture.declaration.instance == 0
        && capture.reads.iter().all(|read| read.start.instance == 0)
        && matches!(capture.ty.payload, Some(crate::hir::PayloadKind::Scalar(_)))
}

/// Build one source census for the candidates which actually need checked narrowing.
/// A value use is not a direct invocation receipt; a call through an only called copy is one of
/// the function that the copy names.
pub(super) fn collect(
    checker: &mut Checker,
    tags: &crate::check::function_tags::Tags,
    source: &str,
    nodes: &[P<Node>],
    authority: &FlowAuthority<'_>,
    candidates: &[Candidate],
    functions: &HashMap<InstanceSpan, LocalFunction>,
) -> HashMap<InstanceSpan, Vec<NarrowedCapture>> {
    if !functions.values().any(|f| f.captures.iter().any(wanted)) {
        return HashMap::default();
    }
    let mut calls: HashMap<P<Node>, Option<Vec<P<Node>>>> = HashMap::default();
    let mut targets = HashMap::default();
    let mut wanted_reads = HashSet::default();
    let mut body_readers = HashMap::default();
    for candidate in candidates {
        if calls.insert(candidate.function, Some(Vec::new())).is_some() {
            calls.insert(candidate.function, None);
        }
        targets
            .entry(candidate.span)
            .and_modify(|known| *known = None)
            .or_insert(Some(candidate.function));
        if let Some(function) = functions.get(&candidate.span) {
            wanted_reads.extend(wanted_read_spans(&function.captures));
            wanted_reads.extend(
                function
                    .captures
                    .iter()
                    .filter(|capture| capture.body_guarded)
                    .flat_map(read_spans),
            );
            body_readers
                .entry(candidate.function)
                .and_modify(|known| *known = None)
                .or_insert(Some((candidate.span, function)));
        }
    }
    let mut references = HashMap::<SourceSpan, Option<P<Node>>>::default();
    for &node in nodes {
        if node.kind() != Kind::Identifier {
            continue;
        }
        record_reference(source, node, &wanted_reads, &mut references);
        let Some(declaration) =
            use_symbol(checker, node).and_then(|symbol| symbol.value_declaration())
        else {
            continue;
        };
        let named = if declaration.kind() == Kind::FunctionDeclaration {
            Some(declaration)
        } else {
            tags.named_function(declaration)
        };
        let Some(target) = named.and_then(|function| calls.get_mut(&function)) else {
            continue;
        };
        if declaration.name() == Some(node) || tags.names_copy(node) {
            continue;
        }
        let Some(sites) = target else {
            continue;
        };
        if node.parent().is_some_and(|parent| {
            parent.kind() == Kind::CallExpression && parent.expression() == Some(node)
        }) {
            sites.push(node);
        } else {
            *target = None;
        }
    }
    let mut direct_sites = HashMap::<Option<P<Node>>, Vec<P<Node>>>::default();
    for &call in calls.values().flatten().flatten() {
        direct_sites
            .entry(enclosing_function(call))
            .or_default()
            .push(call);
    }
    let mut result = HashMap::default();
    for candidate in candidates {
        let Some(Some(target)) = targets.get(&candidate.span) else {
            continue;
        };
        let Some(Some(sites)) = calls.get(target) else {
            continue;
        };
        let Some(function) = functions.get(&candidate.span) else {
            continue;
        };
        if sites.is_empty() {
            continue;
        }
        let proofs: Vec<_> = function
            .captures
            .iter()
            .filter(|capture| wanted(capture))
            .filter_map(|capture| {
                let mut proof = prove(
                    checker,
                    source,
                    authority,
                    candidate,
                    capture,
                    &references,
                    InvocationSites {
                        calls: sites,
                        home_candidates: direct_sites
                            .get(&enclosing_function(candidate.declaration))
                            .map_or(&[], Vec::as_slice),
                    },
                )?;
                proof.guarded_calls = guarded_body_calls(
                    checker,
                    source,
                    authority,
                    &proof,
                    capture.ty,
                    sites,
                    &GuardedCallSources {
                        readers: &body_readers,
                        references: &references,
                    },
                );
                Some(proof)
            })
            .collect();
        if !proofs.is_empty() {
            result.insert(candidate.span, proofs);
        }
    }
    result
}

struct GuardedCallSources<'a> {
    readers: &'a HashMap<P<Node>, Option<(InstanceSpan, &'a LocalFunction)>>,
    references: &'a HashMap<SourceSpan, Option<P<Node>>>,
}

/// Each crossing from a full source entry to a narrower reader must use an
/// actual selected call in the same proven body condition as an actual narrowed
/// occurrence of that captured declaration. No hypothetical read is inserted.
fn guarded_body_calls(
    checker: &mut Checker,
    source: &str,
    authority: &FlowAuthority<'_>,
    proof: &NarrowedCapture,
    carrier: ValueType,
    calls: &[P<Node>],
    sources: &GuardedCallSources<'_>,
) -> Vec<GuardedCaptureCall> {
    if proof.home_calls.is_none()
        || proof.entry != proof.declared
        || !carrier.null
        || carrier.undefined
        || !carrier.ordinary_capture_payload()
    {
        return Vec::new();
    }
    // Observe each actual reader once per receiving projection, rather than
    // repeating its complete read set at every invocation.
    let mut bodies = HashMap::default();
    let mut guarded: Vec<_> = calls
        .iter()
        .copied()
        .filter_map(|call| {
            let owner = enclosing_function(call)?;
            let body = bodies
                .entry(owner)
                .or_insert_with(|| {
                    guarded_body_conditions(
                        checker, source, authority, proof, carrier, owner, sources,
                    )
                })
                .as_ref()?;
            let condition =
                preceding_invocation_condition(checker, call.flow_node()?, body.symbol, authority)?;
            body.conditions
                .contains(&condition)
                .then(|| {
                    Some(GuardedCaptureCall {
                        caller: body.caller,
                        call: span(source, call)?,
                    })
                })
                .flatten()
        })
        .collect();
    guarded.sort_by_key(|site| (site.call.start, site.call.end));
    guarded.dedup();
    guarded
}

struct GuardedBody {
    caller: InstanceSpan,
    symbol: P<Symbol>,
    conditions: HashSet<P<FlowNode>>,
}

fn guarded_body_conditions(
    checker: &mut Checker,
    source: &str,
    authority: &FlowAuthority<'_>,
    proof: &NarrowedCapture,
    carrier: ValueType,
    owner: P<Node>,
    sources: &GuardedCallSources<'_>,
) -> Option<GuardedBody> {
    let (caller, function) = *sources.readers.get(&owner)?.as_ref()?;
    let mut captures = function
        .captures
        .iter()
        .filter(|capture| capture.declaration == proof.declaration);
    let capture = captures.next()?;
    if captures.next().is_some()
        || capture.ty != carrier
        || capture.cell
        || capture.deferred
        || !capture.body_guarded
        || capture.printable.as_ref() != Some(&proof.declared)
    {
        return None;
    }
    let mut symbol = None;
    let mut conditions = HashSet::default();
    for read in
        read_spans(capture).filter_map(|site| sources.references.get(&site).copied().flatten())
    {
        let Some((actual, condition)) =
            guarded_body_condition(checker, source, authority, proof, owner, read)
        else {
            continue;
        };
        if symbol.replace(actual).is_some_and(|prior| prior != actual) {
            return None;
        }
        conditions.insert(condition);
    }
    Some(GuardedBody {
        caller,
        symbol: symbol?,
        conditions,
    })
}

fn guarded_body_condition(
    checker: &mut Checker,
    source: &str,
    authority: &FlowAuthority<'_>,
    proof: &NarrowedCapture,
    owner: P<Node>,
    node: P<Node>,
) -> Option<(P<Symbol>, P<FlowNode>)> {
    let symbol = use_symbol(checker, node)?;
    let declaration = symbol.value_declaration()?;
    let name = span(source, declaration.name()?)?;
    if crate::site::InstancePosition::of_checker(name.start) != proof.declaration
        || enclosing_function(node) != Some(owner)
        || authority.assigned.contains(&declaration)
    {
        return None;
    }
    let actual = super::super::element_types::symbol_type(checker, symbol);
    let read = checker.type_at(node);
    if PrintableType::checked(checker, actual)? != proof.declared
        || PrintableType::checked(checker, read)? != proof.projection
    {
        return None;
    }
    let BodyRead::Narrowed(condition) = body_read_flow(
        checker,
        owner,
        symbol,
        node,
        actual,
        &proof.declared,
        authority,
    )?
    else {
        return None;
    };
    Some((symbol, condition))
}

fn wanted_read_spans(captures: &[ClosureCapture]) -> impl Iterator<Item = SourceSpan> + '_ {
    captures
        .iter()
        .filter(|capture| wanted(capture))
        .flat_map(read_spans)
}

fn read_spans(capture: &ClosureCapture) -> impl Iterator<Item = SourceSpan> + '_ {
    capture
        .reads
        .iter()
        .filter(|read| read.start.instance == 0)
        .map(|read| SourceSpan {
            start: read.start.offset,
            end: read.end,
        })
}

fn record_reference(
    source: &str,
    node: P<Node>,
    wanted: &HashSet<SourceSpan>,
    references: &mut HashMap<SourceSpan, Option<P<Node>>>,
) {
    if let Some(site) = span(source, node).filter(|site| wanted.contains(site)) {
        references
            .entry(site)
            .and_modify(|known| *known = None)
            .or_insert(Some(node));
    }
}

/// A closure object takes a snapshot at its actual expression allocation, rather
/// than transporting a live value through each direct lifted invocation. Reuse
/// the same entry checker receipt; a current snapshot consumer must separately
/// authenticate the actual retained allocation and captured lexical binding.
pub(super) fn register_allocations(registration: &mut Registration<'_>) {
    let source = registration.input.text;
    let nodes = registration.input.judged().1;
    let functions = &registration.checked.function_tags.closure_functions;
    let narrowed = &registration.checked.captured_narrowed_reads;
    let snapshot = |site: InstanceSpan, capture: &ClosureCapture| {
        wanted(capture) && capture.followed(site.start, narrowed)
    };
    let initialized = |site: InstanceSpan, capture: &ClosureCapture| {
        wanted(capture) && !capture.body_guarded && capture.declaration < site.start
    };
    let assigned = registration.input.assigned(registration.checker);
    registration
        .checked
        .function_tags
        .returned_parameters
        .clear();
    registration
        .checked
        .function_tags
        .initialized_capture_projections
        .clear();
    let wanted_reads: HashSet<_> = functions
        .values()
        .filter(|f| f.owner.is_none() && f.resolver.is_none())
        .flat_map(|f| {
            f.captures
                .iter()
                .filter(|capture| wanted(capture) || wanted_delayed(capture))
                .flat_map(read_spans)
        })
        .collect();
    if wanted_reads.is_empty() {
        registration
            .checked
            .function_tags
            .closure_capture_projections
            .clear();
        return;
    }
    let mut references = HashMap::default();
    let mut candidates = HashMap::<InstanceSpan, Option<P<Node>>>::default();
    for &node in nodes {
        if node.kind() == Kind::Identifier {
            record_reference(source, node, &wanted_reads, &mut references);
        }
        let Some(site) = span(source, node) else {
            continue;
        };
        let site = InstanceSpan::authored(site.start, site.end);
        if functions.get(&site).is_some_and(|f| {
            f.owner.is_none()
                && f.resolver.is_none()
                && f.captures.iter().any(|capture| {
                    snapshot(site, capture)
                        || initialized(site, capture)
                        || (wanted(capture) && directly_returned(node))
                        || (wanted_delayed(capture) && capture.declaration.offset >= site.end)
                })
        }) && crate::check::value_methods::is_function_expression(registration.checker, node)
            && !crate::check::value_methods::is_value_method(registration.checker, node)
        {
            candidates
                .entry(site)
                .and_modify(|known| *known = None)
                .or_insert(Some(node));
        }
    }
    let code = &registration.code;
    let library = &registration.host.library;
    let array_targets = registration.host.core.array_targets;
    let inert = |checker: &mut Checker, node| code.runs_none(checker, node, array_targets, library);
    let authority = FlowAuthority {
        assigned,
        inert: &inert,
    };
    let mut projections = HashMap::default();
    for (span, node) in candidates {
        let Some(node) = node else { continue };
        let candidate = Candidate {
            declaration: node,
            function: node,
            span,
        };
        let captures = &functions[&span].captures;
        let delayed: Vec<_> = captures
            .iter()
            .filter(|capture| wanted_delayed(capture) && capture.declaration.offset >= span.end)
            .filter_map(|capture| {
                delayed_capture(
                    registration.checker,
                    source,
                    assigned,
                    node,
                    capture,
                    &references,
                    &registration.checked.literals.ordinary_scalar_reads,
                )
            })
            .collect();
        if !delayed.is_empty() {
            registration
                .checked
                .function_tags
                .initialized_capture_projections
                .insert(span, delayed);
        }
        if directly_returned(node) {
            let parameters: Vec<_> = captures
                .iter()
                .filter(|capture| wanted(capture) && !snapshot(span, capture))
                .filter_map(|capture| {
                    returned_parameter(
                        registration.checker,
                        source,
                        assigned,
                        node,
                        capture,
                        &references,
                    )
                })
                .collect();
            if !parameters.is_empty() {
                registration
                    .checked
                    .function_tags
                    .returned_parameters
                    .insert(span, parameters);
            }
        }
        let proofs: Vec<_> = functions[&candidate.span]
            .captures
            .iter()
            .filter(|capture| snapshot(span, capture))
            .filter_map(|capture| {
                prove(
                    registration.checker,
                    source,
                    &authority,
                    &candidate,
                    capture,
                    &references,
                    InvocationSites {
                        calls: &[],
                        home_candidates: &[],
                    },
                )
            })
            .collect();
        let initialized: Vec<_> = captures
            .iter()
            .filter(|capture| {
                initialized(span, capture)
                    && !proofs
                        .iter()
                        .any(|proof| proof.declaration == capture.declaration)
            })
            .filter_map(|capture| {
                initialized_capture(
                    registration.checker,
                    source,
                    &authority,
                    node,
                    capture,
                    &references,
                )
            })
            .collect();
        if !initialized.is_empty() {
            registration
                .checked
                .function_tags
                .initialized_capture_projections
                .entry(span)
                .or_default()
                .extend(initialized);
        }
        if !proofs.is_empty() {
            projections.insert(candidate.span, proofs);
        }
    }
    registration
        .checked
        .function_tags
        .closure_capture_projections = projections;
}

/// The direct reader and held snapshot share the same exact initializer
/// reduction. The retained allocation census separately establishes where
/// that declaration and all captured reads actually occur.
fn initialized_capture(
    checker: &mut Checker,
    source: &str,
    authority: &FlowAuthority<'_>,
    function: P<Node>,
    capture: &ClosureCapture,
    references: &HashMap<SourceSpan, Option<P<Node>>>,
) -> Option<InitializedCapture> {
    let mut projection = None;
    for site in read_spans(capture) {
        let read = references.get(&site)?.as_ref().copied()?;
        let entry =
            initializer_entry_reader(checker, source, function, read, capture.ty, authority)?;
        let PrintableType::DirectEntry(receipt) = &entry else {
            return None;
        };
        if receipt.declaration() != capture.declaration
            || projection.as_ref().is_some_and(|known| known != &entry)
        {
            return None;
        }
        projection = Some(entry);
    }
    let projection = projection?;
    let PrintableType::DirectEntry(receipt) = &projection else {
        return None;
    };
    Some(InitializedCapture {
        declaration: receipt.declaration(),
        annotation: Some(receipt.annotation()),
        initializer: receipt.initializer(),
        projection,
    })
}

/// Read types come from the actual immutable binding, not its scalar witness.
/// The existing delayed-scalar admission already proves every closed invocation.
fn delayed_capture(
    checker: &mut Checker,
    source: &str,
    assigned: &HashSet<P<Node>>,
    function: P<Node>,
    capture: &ClosureCapture,
    references: &HashMap<SourceSpan, Option<P<Node>>>,
    scalar_reads: &HashMap<crate::site::Site<crate::site::Ident>, OrdinaryScalarRead>,
) -> Option<InitializedCapture> {
    let first = references
        .get(&read_spans(capture).next()?)?
        .as_ref()
        .copied()?;
    let symbol = use_symbol(checker, first)?;
    let declaration = symbol.value_declaration()?;
    let initializer = super::super::held_literal::constant_initializer(declaration)?;
    let name = declaration.name()?;
    let binding = crate::site::Site::of_tsrs_ident(source, name)?;
    if assigned.contains(&declaration) || span(source, name)?.start != capture.declaration.offset {
        return None;
    }
    let actual = super::super::element_types::symbol_type(checker, symbol);
    let annotation = if let Some(annotation) = declaration.type_node() {
        if checker.get_type_from_type_node_exported(annotation) != actual {
            return None;
        }
        Some(span(source, annotation)?)
    } else {
        None
    };
    let checker_read = checker.type_at(first);
    let projection = PrintableType::same_capture(checker, actual, checker_read, capture.ty)?;
    for site in read_spans(capture) {
        let read = references.get(&site)?.as_ref().copied()?;
        let proof = scalar_reads.get(&crate::site::Site::of_tsrs_ident(source, read)?)?;
        if use_symbol(checker, read)? != symbol
            || enclosing_function(read)? != function
            || {
                let observed = checker.type_at(read);
                PrintableType::same_capture(checker, actual, observed, capture.ty).as_ref()
                    != Some(&projection)
            }
            || proof.declaration != binding
            || !matches!(proof.value, OrdinaryScalarSource::Held(_))
        {
            return None;
        }
    }
    Some(InitializedCapture {
        declaration: capture.declaration,
        annotation,
        initializer: span(source, initializer)?,
        projection,
    })
}

fn directly_returned(function: P<Node>) -> bool {
    function.parent().is_some_and(|parent| {
        parent.kind() == Kind::ReturnStatement && parent.expression() == Some(function)
    })
}

fn returned_parameter(
    checker: &mut Checker,
    source: &str,
    assigned: &HashSet<P<Node>>,
    function: P<Node>,
    capture: &ClosureCapture,
    references: &HashMap<SourceSpan, Option<P<Node>>>,
) -> Option<ReturnedParameter> {
    let mut reads = read_spans(capture);
    let first = references.get(&reads.next()?)?.as_ref().copied()?;
    let symbol = use_symbol(checker, first)?;
    let parameter = symbol.value_declaration()?;
    if !super::super::lexical_type_homes::source_required_parameter(parameter, assigned)
        || parameter.parent()? != enclosing_function(function)?
        || capture.declaration.instance != 0
        || span(source, parameter.name()?)?.start != capture.declaration.offset
        || capture.reads.iter().any(|r| r.start.instance != 0)
    {
        return None;
    }
    let annotation = parameter.type_node()?;
    let written = checker.get_type_from_type_node_exported(annotation);
    let actual = super::super::element_types::symbol_type(checker, symbol);
    if written != actual || !tsrs_ast::is_keyword(annotation.kind()) {
        return None;
    }
    let checker_read = checker.type_at(first);
    let projection = PrintableType::same_capture(checker, written, checker_read, capture.ty)?;
    for site in read_spans(capture) {
        let read = references.get(&site)?.as_ref().copied()?;
        if use_symbol(checker, read)? != symbol
            || enclosing_function(read)? != function
            || checker.type_at(read) != actual
        {
            return None;
        }
    }
    Some(ReturnedParameter {
        declaration: capture.declaration,
        annotation: span(source, annotation)?,
        projection,
    })
}

fn span(source: &str, node: P<Node>) -> Option<SourceSpan> {
    Some(SourceSpan {
        start: tsrs_scanner::skip_trivia(source, node.global_pos()?),
        end: node.global_end()?,
    })
}

/// An ordinary reader may retain its actual full or initializer-reduced domain only
/// when its immutable source binding and exact function-entry read agree.
/// The lift planner still proves initialization at every actual invocation.
pub(super) fn direct_entry_reader(
    checker: &mut Checker,
    source: &str,
    function: P<Node>,
    node: P<Node>,
    carrier: ValueType,
    authority: &FlowAuthority<'_>,
) -> Option<PrintableType> {
    if !(carrier.ordinary_capture_payload()
        || matches!(carrier.payload, Some(crate::hir::PayloadKind::Mixed(_)))
        || carrier.nullable()
            && matches!(carrier.payload, Some(crate::hir::PayloadKind::Scalar(_))))
    {
        return None;
    }
    initializer_entry_reader(checker, source, function, node, carrier, authority)
}

/// The exact immutable declaration/assignment-reduced source fact is
/// shared by direct transport and an initialized held allocation.
fn initializer_entry_reader(
    checker: &mut Checker,
    source: &str,
    function: P<Node>,
    node: P<Node>,
    carrier: ValueType,
    authority: &FlowAuthority<'_>,
) -> Option<PrintableType> {
    let symbol = use_symbol(checker, node)?;
    let (declaration, initializer) = super::super::held_literal::constant_at(checker, node)?;
    if symbol.value_declaration() != Some(declaration)
        || authority.assigned.contains(&declaration)
        || enclosing_function(node) != Some(function)
    {
        return None;
    }
    reaches_entry(checker, node.flow_node()?, symbol, function, authority)?;
    let actual = super::super::element_types::symbol_type(checker, symbol);
    let annotation = declaration.type_node()?;
    let written = checker.get_type_from_type_node_exported(annotation);
    if written != actual {
        return None;
    }
    let assigned = checker.type_at(initializer);
    let reduced = checker.get_assignment_reduced_type(actual, assigned);
    let read = checker.type_at(node);
    if read != reduced || !checker.is_type_assignable_to_exported(reduced, actual) {
        return None;
    }
    let identity =
        crate::site::InstancePosition::of_checker(span(source, declaration.name()?)?.start);
    let initializer = span(source, initializer)?;
    let aliases = super::super::lexical_type_homes::scalar_annotation_aliases(
        checker,
        source,
        annotation,
        authority.assigned,
    );
    let annotation = span(source, annotation)?;
    PrintableType::initialized_entry(
        checker,
        InitializerSource {
            declaration: identity,
            annotation: (annotation.start, annotation.end),
            initializer: (initializer.start, initializer.end),
            aliases,
        },
        actual,
        reduced,
        carrier,
    )
}

/// A narrower occurrence can belong to a full declared-domain entry only
/// when its actual checked guard belongs to this body and starts from the
/// exact declared domain. The body itself must establish the narrower read;
/// the caller never inherits this receipt.
pub(super) fn body_guarded_read(
    checker: &mut Checker,
    function: P<Node>,
    symbol: P<Symbol>,
    node: P<Node>,
    declared: P<Type>,
    projection: &PrintableType,
    authority: &FlowAuthority<'_>,
) -> Option<()> {
    body_read_flow(
        checker, function, symbol, node, declared, projection, authority,
    )
    .map(|_| ())
}

enum BodyRead {
    Declared,
    Narrowed(P<FlowNode>),
}

/// The same independently established body condition is also the authority
/// for an actual direct invocation that reaches this exact flow edge.
fn body_read_flow(
    checker: &mut Checker,
    function: P<Node>,
    symbol: P<Symbol>,
    node: P<Node>,
    declared: P<Type>,
    projection: &PrintableType,
    authority: &FlowAuthority<'_>,
) -> Option<BodyRead> {
    if use_symbol(checker, node) != Some(symbol) || enclosing_function(node) != Some(function) {
        return None;
    }
    let read = checker.type_at(node);
    if read == declared {
        return Some(BodyRead::Declared);
    }
    let observed = PrintableType::checked(checker, read)?;
    let subset = if projection.nonnullable_scalar_domain() {
        observed.scalar_subset_of(projection)
    } else {
        observed.scalar_subset_of_with_null(projection, true)
    };
    if !checker.is_type_assignable_to_exported(read, declared) || !subset {
        return None;
    }
    let condition = preceding_condition(checker, node.flow_node()?, symbol, authority, None)?;
    if enclosing_function(condition.node()?) != Some(function)
        || !matches!(
            condition_entry(checker, condition, symbol, projection, declared, read)?,
            Entry::Declared
        )
    {
        return None;
    }
    // Unlike an entry-narrowing receipt, this proof does not rely on
    // the path before the guard reaching a particular FlowStart. The
    // guard reads the full declared domain in this execution home and
    // reestablishes the narrower type; the HIR walk verifies that read.
    Some(BodyRead::Narrowed(condition))
}

fn in_branch(node: P<Node>, branch: P<Node>) -> bool {
    std::iter::successors(Some(node), |node| node.parent()).any(|node| node == branch)
}

fn prove(
    checker: &mut Checker,
    source: &str,
    authority: &FlowAuthority<'_>,
    candidate: &Candidate,
    capture: &ClosureCapture,
    references: &HashMap<SourceSpan, Option<P<Node>>>,
    InvocationSites {
        calls,
        home_candidates,
    }: InvocationSites<'_>,
) -> Option<NarrowedCapture> {
    if capture.declaration.instance != 0 {
        return None;
    }
    let first = capture.reads.first()?;
    let read_at = |read: &crate::site::InstanceSpan| {
        (read.start.instance == 0)
            .then(|| {
                references
                    .get(&SourceSpan {
                        start: read.start.offset,
                        end: read.end,
                    })
                    .copied()
                    .flatten()
            })
            .flatten()
    };
    let first_read = read_at(first)?;
    let symbol = use_symbol(checker, first_read)?;
    let declaration = symbol.value_declaration()?;
    if !super::super::lexical_type_homes::source_immutable_local(declaration, authority.assigned)
        || span(source, declaration.name()?)?.start != capture.declaration.offset
    {
        return None;
    }
    let annotation = declaration.type_node()?;
    let annotation_span = span(source, annotation)?;
    if annotation_span.end.checked_sub(annotation_span.start)? > 1024 {
        return None;
    }
    let aliases = super::super::lexical_type_homes::scalar_annotation_aliases(
        checker,
        source,
        annotation,
        authority.assigned,
    )?;
    let written = checker.get_type_from_type_node_exported(annotation);
    let declared = PrintableType::checked(checker, written)?;
    let actual = super::super::element_types::symbol_type(checker, symbol);
    if PrintableType::checked(checker, actual).as_ref() != Some(&declared) {
        return None;
    }
    let read = checker.type_at(first_read);
    let projected = PrintableType::checked(checker, read)?;
    if projected == declared
        || !projected.compatible_with(capture.ty)
        || !checker.is_type_assignable_to_exported(read, actual)
    {
        return None;
    }
    for occurrence in &capture.reads {
        let node = read_at(occurrence)?;
        let flow = node.flow_node()?;
        if use_symbol(checker, node) != Some(symbol) {
            return None;
        }
        reaches_entry(checker, flow, symbol, candidate.function, authority)?;
        let ty = checker.type_at(node);
        if PrintableType::checked(checker, ty).as_ref() != Some(&projected) {
            return None;
        }
    }
    let flow = candidate.function.flow_node()?;
    let condition = if calls.is_empty() {
        preceding_condition(checker, flow, symbol, authority, None)?
    } else {
        preceding_invocation_condition(checker, flow, symbol, authority)?
    };
    let last = condition.node()?;
    let parent = std::iter::successors(last.parent(), |node| node.parent())
        .find(|node| node.kind() == Kind::IfStatement)?;
    let test = parent.expression()?;
    let guard_span = span(source, test)?;
    if guard_span.end - guard_span.start > 1024 || !in_branch(last, test) {
        return None;
    }
    let consequent = parent.as_if_statement().then_statement();
    let truth = in_branch(candidate.declaration, consequent);
    let branch = if truth {
        consequent
    } else {
        parent.as_if_statement().else_statement()?
    };
    if !in_branch(candidate.declaration, branch) {
        return None;
    }
    let mut guard_reads = Vec::new();
    let narrowing = if last == test {
        if truth != condition.flags().intersects(FlowFlags::TrueCondition) {
            return None;
        }
        condition
    } else {
        // Only direct lifts transport a value along the checked invocation route.
        if calls.is_empty() {
            return None;
        }
        composed_condition(
            checker,
            source,
            condition,
            test,
            symbol,
            authority,
            &mut guard_reads,
        )?
    };
    let initializer = condition_entry(checker, narrowing, symbol, &declared, actual, read)?;
    let home = enclosing_function(candidate.declaration);
    let mut at_entry = |call: P<Node>| {
        enclosing_function(call) == home
            && in_branch(call, branch)
            && call.flow_node().is_some_and(|flow| {
                preceding_condition(checker, flow, symbol, authority, Some(condition)).is_some()
            })
    };
    let routed = calls.iter().any(|&call| enclosing_function(call) != home);
    let mut sites = Vec::new();
    for &call in calls {
        if !in_branch(call, branch) || (enclosing_function(call) == home && !at_entry(call)) {
            return None;
        }
        sites.push(span(source, call)?);
    }
    sites.sort_by_key(|site| (site.start, site.end));
    if sites.windows(2).any(|pair| pair[0] == pair[1]) {
        return None;
    }
    // Source flow proves only the home entries. The retained lift planner must
    // separately authenticate every intervening direct caller and its edges.
    let home_calls = if routed {
        let mut entries: Vec<_> = home_candidates
            .iter()
            .copied()
            .filter(|&call| at_entry(call))
            .filter_map(|call| span(source, call))
            .collect();
        entries.sort_by_key(|site| (site.start, site.end));
        if entries.is_empty() || entries.windows(2).any(|pair| pair[0] == pair[1]) {
            return None;
        }
        Some(entries)
    } else {
        None
    };
    Some(NarrowedCapture {
        declaration: capture.declaration,
        entry: match &initializer {
            Entry::Declared => declared.clone(),
            Entry::Initialized(_, entry) => entry.clone(),
        },
        declared,
        aliases,
        projection: projected,
        annotation: annotation_span,
        initializer: match initializer {
            Entry::Declared => None,
            Entry::Initialized(node, _) => Some(span(source, node)?),
        },
        guard: guard_span,
        guard_reads,
        branch: span(source, branch)?,
        truth,
        calls: sites,
        guarded_calls: Vec::new(),
        home_calls,
    })
}

/// Follow the actual single path through this test. A join cannot supply a
/// common condition identity. Only one term may depend on the captured value;
/// the invocation target remains the final edge, even for an independent tail.
fn composed_condition(
    checker: &mut Checker,
    source: &str,
    mut flow: P<FlowNode>,
    test: P<Node>,
    captured: P<Symbol>,
    authority: &FlowAuthority<'_>,
    reads: &mut Vec<(SourceSpan, crate::site::InstancePosition)>,
) -> Option<P<FlowNode>> {
    let mut dependency = Dependency::new(captured, authority);
    let mut narrowing = None;
    for _ in 0..64 {
        let term = flow.node()?;
        if !super::super::tested::is_condition(term) {
            return None;
        }
        let mut nodes = Vec::new();
        super::super::collect_nodes(term, &mut nodes);
        let mut depends = false;
        for node in nodes
            .into_iter()
            .filter(|node| node.kind() == Kind::Identifier)
        {
            let symbol = use_symbol(checker, node)?;
            depends |= symbol == captured;
            let declaration = symbol.value_declaration()?.name()?;
            reads.push((
                span(source, node)?,
                crate::site::InstancePosition::authored(span(source, declaration)?.start),
            ));
        }
        if depends {
            if narrowing.replace(flow).is_some() {
                return None;
            }
            flow = flow.antecedent()?;
        } else {
            flow = dependency.independent_antecedent(checker, flow)?;
        }
        if !flow.flags().intersects(FlowFlags::Condition) || !in_branch(flow.node()?, test) {
            reads.sort_by_key(|(site, _)| site.start);
            return narrowing;
        }
    }
    None
}

enum Entry {
    Declared,
    Initialized(P<Node>, PrintableType),
}

/// Observe one actual entry type across all references in the guard. An earlier
/// branch can also narrow a const, so assignability alone cannot identify the
/// initializer as the source of a narrower entry.
fn condition_entry(
    checker: &mut Checker,
    condition: P<FlowNode>,
    symbol: P<Symbol>,
    declared: &PrintableType,
    actual: P<Type>,
    read: P<Type>,
) -> Option<Entry> {
    let mut nodes = Vec::new();
    super::super::collect_nodes(condition.node()?, &mut nodes);
    let mut observed = None;
    for node in nodes {
        if node.kind() != Kind::Identifier {
            continue;
        }
        if use_symbol(checker, node) != Some(symbol) {
            return None;
        }
        let ty = checker.type_at(node);
        let entry = PrintableType::checked(checker, ty)?;
        if entry != *declared && node.flow_node()? != condition.antecedent()? {
            return None;
        }
        if let Some((_, _, prior)) = &observed {
            if prior != &entry {
                return None;
            }
        } else {
            observed = Some((node, ty, entry));
        }
    }
    let (node, ty, entry) = observed?;
    if entry == *declared {
        return Some(Entry::Declared);
    }
    let (declaration, initializer) = super::super::held_literal::constant_at(checker, node)?;
    let mut flow = condition.antecedent()?;
    for _ in 0..64 {
        if flow.flags().intersects(FlowFlags::Assignment) && flow.node() == Some(declaration) {
            let assigned = checker.type_at(initializer);
            let reduced = checker.get_assignment_reduced_type(actual, assigned);
            return (PrintableType::checked(checker, reduced)? == entry
                && checker.is_type_assignable_to_exported(read, ty))
            .then_some(Entry::Initialized(initializer, entry));
        }
        flow = unrelated_declaration(checker, flow, symbol)?;
    }
    None
}
