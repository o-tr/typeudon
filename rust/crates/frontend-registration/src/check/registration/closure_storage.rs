//! Exact callable storage in the checked local closure-object representation.
//! The source use/write authority is shared with the other value-flow consumers.
//! A component that can leave this closed local domain publishes no type receipt.
use super::*;
use crate::check::{
    FunctionTagFacts, held_literal, method_values, mixed_reads, nullability, storage_queries,
    type_projection::{
        ClosureStorageBinding, ClosureStorageBindingOrigins, ClosureStorageComponent,
        ClosureStorageOrdered, ClosureStorageQuery, ClosureStorageUse,
    },
    value_flow::{self, Sink},
};
use crate::{hir::PayloadKind, wrappers};

mod captures;
mod ordered;
mod queries;
mod returns;

#[derive(Clone)]
struct Binding {
    // The selected callable is captured by the returned closure. It is not
    // an ordinary module formal eligible for a wider direct entry.
    bound_target: bool,
    factory_call: Option<P<Node>>,
    inputs: Vec<P<Node>>,
    returned: Vec<P<Node>>,
    result_calls: Vec<P<Node>>,
    field: Option<SelectedField>,
    omitted: Vec<SelectedField>,
    home: P<Node>,
    signature: usize,
    printable: ClosureStorageBinding,
    inferred_exact: bool,
}

struct SlotOrigins<'a> {
    nodes: &'a [P<Node>],
    names: &'a mut crate::check::shared_writes::flow::whole::Names,
}

#[derive(Clone, Copy)]
struct SelectedField {
    declaration: P<Node>,
    target: ObjectFieldTarget,
}

struct Census<'a> {
    stores: super::callable_arrays::ScalarStores,
    transfers: HashMap<P<Node>, P<Node>>,
    results: HashMap<P<Node>, P<Node>>,
    member_reads: HashMap<P<Node>, P<Node>>,
    trailing_calls: HashMap<SourceSpan, (SourceSpan, usize)>,
    record_alias_reads: HashMap<P<Node>, (P<Node>, P<Node>)>,
    record_alias_roots: HashSet<P<Node>>,
    omission_proven: HashSet<P<Node>>,
    source: &'a str,
    facts: &'a FunctionTagFacts,
    objects: &'a ObjectFacts,
    bindings: HashMap<P<Node>, Binding>,
    type_aliases: &'a crate::check::source::LocalBindingUseMap,
}

#[derive(Clone, Copy)]
enum StoredValue {
    Origin(SourceSpan),
    /// A complete set of actual origins in the whole-slot union, not an
    /// ordered local value receipt.
    ClosedOrigins,
    Alias(P<Node>),
    Absent,
}

#[derive(Clone, Copy)]
struct StoredWrite {
    target: P<Node>,
    site: P<Node>,
    statement: Option<P<Node>>,
    input: StoredValue,
}

struct AliasOrigins {
    origins: HashSet<SourceSpan>,
    expressions: HashSet<SourceSpan>,
}

#[derive(Default)]
struct Uses {
    factory_origin: bool,
    array_inputs: Vec<(usize, SourceSpan)>,
    valid: bool,
    references: Vec<ClosureStorageUse>,
    edges: HashSet<P<Node>>,
    /// Deferred until the existing ordinary component proves a complete
    /// actual module formal entrance. Never invalidate an independent slot.
    formal_slots: HashSet<P<Node>>,
    /// Actual checked calls of this module parameter, separate from transfers.
    invocations: Vec<SourceSpan>,
    direct_observation: bool,
    /// A checked implementation may have inherited its wider contextual
    /// signature already, even though it consumes fewer arguments.
    wider_entrance: bool,
    /// Exact origins of an annotated immutable local alias, consumed only
    /// when its ordinary component closes an actual formal-slot transport.
    formal_alias: Option<AliasOrigins>,
    origins: HashSet<SourceSpan>,
    expressions: HashSet<SourceSpan>,
    assignments: HashSet<(SourceSpan, SourceSpan)>,
    undefined_reads: HashSet<SourceSpan>,
    queries: Vec<ClosureStorageQuery>,
    writes: Vec<StoredWrite>,
    query_sites: Vec<(SourceSpan, P<Node>)>,
}

pub(super) fn register(registration: &mut Registration<'_>) {
    let stores = super::callable_arrays::register_closures(registration);
    let source = registration.input.text;
    let facts = &registration.checked.function_tags;
    if facts.closures.is_empty() {
        return;
    }
    let uses = registration.local_uses.by_declaration(registration.checker);
    let trailing_calls = facts
        .trailing_receivers
        .iter()
        .filter_map(|(call, receiver)| {
            let site = crate::site::InstanceSpan::authored(call.start, call.end);
            Some((*receiver, (*call, *facts.closure_calls.get(&site)?)))
        })
        .collect();
    let mut census = Census {
        stores,
        transfers: HashMap::default(),
        results: HashMap::default(),
        member_reads: HashMap::default(),
        trailing_calls,
        record_alias_reads: HashMap::default(),
        record_alias_roots: HashSet::default(),
        omission_proven: HashSet::default(),
        source,
        facts,
        objects: &registration.checked.object_facts,
        bindings: HashMap::default(),
        type_aliases: registration.local_uses.type_aliases(registration.checker),
    };
    let mut names = Default::default();
    let nodes = registration.local_uses.source_nodes();
    let returns = registration.input.return_inventory();
    let context = BindingContext {
        source,
        checked: registration.checked,
        project: registration.project,
        nodes,
        returns,
    };
    let parameters = registration.local_uses.by_parameter(registration.checker);
    let fields = registration.local_uses.by_field(registration.checker);
    for &declaration in uses.keys().chain(parameters.keys()).chain(fields.keys()) {
        if let Some(mut binding) = binding(
            registration.checker,
            &context,
            declaration,
            &mut names,
            None,
        ) {
            if binding.inferred_exact
                && declaration.kind() == Kind::VariableDeclaration
                && uses
                    .get(&declaration)
                    .or_else(|| parameters.get(&declaration))
                    .or_else(|| fields.get(&declaration))
                    .is_some_and(|references| {
                        references.iter().any(|node| {
                            mixed_reads::span(*node, source).is_some_and(|site| {
                                census
                                    .trailing_calls
                                    .get(&site)
                                    .is_some_and(|(_, signature)| *signature == binding.signature)
                            })
                        })
                    })
            {
                binding.printable.inferred_holder = true;
            }
            census.bindings.insert(declaration, binding);
        }
    }
    for &function in &registration.input.function_declarations {
        if let Some(binding) = binding(registration.checker, &context, function, &mut names, None) {
            census.bindings.insert(function, binding);
        }
    }
    let mut direct_members = Vec::new();
    for &node in nodes {
        if node.kind() == Kind::MethodDeclaration {
            if let Some(binding) = binding(registration.checker, &context, node, &mut names, None) {
                census.bindings.insert(node, binding);
            }
        } else if let Some(demand) = census.direct_member_call(node) {
            direct_members.push(demand);
        }
    }
    for &(field, _) in &registration.input.fields {
        if census.bindings.contains_key(&field) {
            continue;
        }
        if let Some(binding) = binding(registration.checker, &context, field, &mut names, None) {
            census.bindings.insert(field, binding);
        }
    }
    for (&target, binding) in &census.bindings {
        for &input in &binding.inputs {
            census.transfers.insert(input, target);
        }
        for &call in binding.result_calls.iter().chain(&binding.factory_call) {
            census.results.insert(call, target);
        }
    }
    census.collect_member_reads(registration.checker, &context, &mut names, direct_members);
    captures::mark(facts, source, &mut census.bindings);
    if !census.bindings.iter().any(|(declaration, b)| {
        b.printable.annotation.is_some()
            || !b.printable.capture_reads.is_empty()
            || b.printable.inferred_holder
            || b.inferred_exact
                && uses
                    .get(declaration)
                    .or_else(|| fields.get(declaration))
                    .or_else(|| parameters.get(declaration))
                    .is_some_and(|nodes| {
                        nodes.iter().any(|&node| {
                            crate::check::lexical_type_homes::enclosing_query(node).is_some()
                                || !b.printable.constant && value_flow::write_of(node).is_some()
                        })
                    })
    }) {
        return;
    }
    let mut results = HashMap::default();
    let mut slot_origins = SlotOrigins {
        nodes,
        names: &mut names,
    };
    for (&declaration, binding) in &census.bindings {
        let mut found = Uses::default();
        let empty_refs = Vec::new();
        let property_buf;
        let references: &[P<Node>] = if !binding.returned.is_empty() {
            &empty_refs
        } else {
            let direct = uses
                .get(&declaration)
                .or_else(|| fields.get(&declaration))
                .or_else(|| parameters.get(&declaration));
            if declaration.kind() == Kind::PropertyDeclaration && direct.is_none_or(Vec::is_empty) {
                property_buf = property_references(registration.checker, declaration, nodes);
                &property_buf
            } else {
                direct.unwrap_or(&empty_refs)
            }
        };
        if declaration.kind() == Kind::PropertyDeclaration {
            let _ = property_assignment_writes(
                registration.checker,
                &census,
                declaration,
                binding,
                nodes,
                &mut found,
            );
        }
        found.valid = census
            .binding_uses(
                registration.checker,
                declaration,
                binding,
                references,
                &mut found,
                &mut slot_origins,
            )
            .is_some()
            || declaration.kind() == Kind::PropertyDeclaration && !found.origins.is_empty();
        if crate::check::method_fields::is_slot(declaration) {
            // Unlike a partial printable annotation, an inferred slot needs
            // every stored class, not a subset from another binding.
            found.valid &= found.edges.is_empty()
                && found.writes.len() >= 2
                && found.writes.iter().all(|write| {
                    matches!(
                        write.input,
                        StoredValue::Origin(_) | StoredValue::ClosedOrigins
                    )
                });
        }
        results.insert(declaration, found);
    }
    registration
        .checked
        .function_tags
        .closure_storage_components = components(source, &census, &results);
}

fn enclosing_class(node: P<Node>) -> Option<P<Node>> {
    std::iter::successors(node.parent(), |node| node.parent())
        .find(|node| node.kind() == Kind::ClassDeclaration)
}

fn property_assignment_writes(
    checker: &mut Checker,
    census: &Census<'_>,
    declaration: P<Node>,
    binding: &Binding,
    nodes: &[P<Node>],
    found: &mut Uses,
) -> Option<()> {
    for &node in nodes {
        if node.kind() != Kind::BinaryExpression {
            continue;
        }
        let binary = node.as_binary_expression();
        if !tsrs_ast::is_assignment_operator(binary.operator_token().kind()) {
            continue;
        }
        let left = wrappers::skip_outer_expressions(binary.left(), wrappers::PARENTHESES);
        if left.kind() != Kind::PropertyAccessExpression {
            continue;
        }
        let key = left.as_property_access_expression().name();
        let Some(property) = checker
            .symbol_at(key)
            .and_then(|symbol| symbol.value_declaration())
        else {
            continue;
        };
        if property != declaration {
            continue;
        }
        let value = binary.right();
        let input = census.origin(checker, value, binding, found)?;
        let site = mixed_reads::span(value, census.source)?;
        found.expressions.insert(site);
        found.writes.push(StoredWrite {
            site: value,
            target: node,
            statement: Some(node),
            input,
        });
        found.references.push(ClosureStorageUse {
            span: mixed_reads::span(node, census.source)?,
            write: true,
            type_query: false,
        });
    }
    Some(())
}

fn property_references(
    checker: &mut Checker,
    declaration: P<Node>,
    nodes: &[P<Node>],
) -> Vec<P<Node>> {
    if declaration.kind() != Kind::PropertyDeclaration {
        return Vec::new();
    }
    let Some(name) = declaration.name().filter(|n| n.kind() == Kind::Identifier) else {
        return Vec::new();
    };
    let mut hits: Vec<P<Node>> = nodes
        .iter()
        .copied()
        .filter(|&node| {
            node.kind() == Kind::Identifier
                && node != name
                && checker
                    .symbol_at(node)
                    .and_then(|symbol| symbol.value_declaration())
                    == Some(declaration)
        })
        .collect();
    for &node in nodes {
        let Some(write) = value_flow::write_of(node) else {
            continue;
        };
        let Some(value) = write.value else {
            continue;
        };
        let target = wrappers::skip_outer_expressions(write.node, wrappers::PARENTHESES);
        if target.kind() != Kind::PropertyAccessExpression {
            continue;
        }
        let access = target.as_property_access_expression();
        if access.name() != name {
            continue;
        }
        if !crate::check::value_methods::is_function_expression(checker, value) {
            continue;
        }
        hits.push(node);
    }
    hits.sort_by_key(|node| node.global_pos().unwrap_or(0));
    hits.dedup();
    hits
}

pub(super) fn binding_storage_type(
    checker: &mut Checker,
    checked: &CheckedSource,
    source: &str,
    name: P<Node>,
    tags: &crate::check::function_tags::Tags,
) -> Option<crate::hir::ValueType> {
    let site = crate::site::Site::of_tsrs_ident(source, name)?;
    if let Some(&ty) = checked.locals.local_types.get(&site)
        && matches!(
            ty.payload,
            Some(PayloadKind::View(_) | PayloadKind::Object(_))
        )
    {
        return Some(ty);
    }
    let declared = checker
        .symbol_at(name)
        .map(|symbol| crate::check::element_types::symbol_type(checker, symbol))?;
    let (index, _) = tags.view_of(declared)?;
    let view = checked.function_tags.closures[index].view;
    Some(crate::hir::ValueType {
        payload: Some(PayloadKind::View(view)),
        null: crate::check::declared_types::members(&declared)
            .iter()
            .copied()
            .any(nullability::is_null),
        undefined: nullability::states_undefined(declared),
    })
}

struct BindingContext<'a> {
    source: &'a str,
    checked: &'a CheckedSource,
    project: &'a ProjectTypes,
    nodes: &'a [P<Node>],
    returns: &'a value_flow::ReturnInventory,
}

fn selected_arguments(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut crate::check::shared_writes::flow::whole::Names,
    home: P<Node>,
    declaration: P<Node>,
) -> Option<Vec<P<Node>>> {
    let inputs = crate::check::shared_writes::flow::whole::stable_parameter_arguments(
        checker,
        nodes,
        names,
        declaration,
    )?;
    for &argument in &inputs {
        let call = argument.parent()?;
        if call.arguments().len() != home.parameters().len()
            || checker.get_resolved_signature_exported(call).declaration() != Some(home)
        {
            return None;
        }
    }
    Some(inputs)
}

fn binding(
    checker: &mut Checker,
    context: &BindingContext<'_>,
    declaration: P<Node>,
    names: &mut crate::check::shared_writes::flow::whole::Names,
    record_input: Option<(SelectedField, ValueType, P<Node>)>,
) -> Option<Binding> {
    let BindingContext {
        source,
        checked,
        project,
        nodes,
        returns,
    } = *context;
    let name = declaration
        .name()
        .filter(|n| n.kind() == Kind::Identifier)?;
    let site = crate::site::Site::of_tsrs_ident(source, name)?;
    let method_slot = crate::check::method_fields::is_slot(declaration);
    let class_storage = declaration.kind() == Kind::PropertyDeclaration || method_slot;
    if site.instance() != 0 && !class_storage {
        return None;
    }
    let tags = &project.function_tags;
    let home = if class_storage {
        enclosing_class(declaration)?
    } else if super::closed_results::is_result(declaration) {
        declaration
    } else {
        value_flow::enclosing_function(declaration)?
    };
    let home_span = mixed_reads::span(home, source)?;
    let bound_target = |name| {
        !checked.function_tags.bound_targets.is_empty()
            && mixed_reads::span(name, source).is_some_and(|site| {
                checked
                    .function_tags
                    .bound_targets
                    .contains(&crate::site::InstancePosition::authored(site.start))
            })
    };
    let mut factory_call = None;
    let mut result_calls = Vec::new();
    let mut method = None;
    let (field, ty, inputs) = if declaration.kind() == Kind::Parameter {
        let home_span = mixed_reads::span(home, source)?;
        let signature = checked
            .function_tags
            .local_functions
            .get(&crate::site::InstanceSpan::authored(
                home_span.start,
                home_span.end,
            ))
            .map(|local| &local.signature)
            .or_else(|| {
                if !module_function_home(home) {
                    return None;
                }
                super::ordinary_function_signature(checked, source, home)
            })?;
        let at = home.parameters().iter().position(|&p| p == declaration)?;
        let ty = signature.parameters.get(at)?.ty;
        if !matches!(ty.payload, Some(PayloadKind::View(_))) || declaration.type_node().is_none() {
            return None;
        }
        let inputs = selected_arguments(checker, nodes, names, home, declaration)?;
        (None, ty, inputs)
    } else if class_storage {
        if !method_slot
            && (declaration.question_token().is_some()
                || declaration.modifier_flags().contains(ModifierFlags::Static))
        {
            return None;
        }
        let ty = binding_storage_type(checker, checked, source, name, tags).or_else(|| {
            let declared = checker
                .symbol_at(name)
                .map(|symbol| crate::check::element_types::symbol_type(checker, symbol))?;
            let (index, _) = tags.view_of(declared)?;
            let view = checked.function_tags.closures[index].view;
            Some(crate::hir::ValueType {
                payload: Some(PayloadKind::View(view)),
                null: crate::check::declared_types::members(&declared)
                    .iter()
                    .copied()
                    .any(nullability::is_null),
                undefined: nullability::states_undefined(declared),
            })
        })?;
        (None, ty, Vec::new())
    } else if declaration.kind() == Kind::MethodDeclaration {
        let result = returns::method(
            checker,
            source,
            checked,
            declaration,
            nodes,
            names,
            tags.overload_calls.get(&declaration).map(Vec::as_slice),
        )?;
        result_calls = result.calls;
        method = Some(result.proof);
        (None, result.ty, Vec::new())
    } else if declaration.kind() == Kind::FunctionDeclaration {
        declaration.body()?;
        if let Some(calls) = tags.overload_calls.get(&declaration) {
            result_calls.clone_from(calls);
        } else if let Some(&target) = declaration.parameters().first()
            && target.name().is_some_and(bound_target)
        {
            // Each generated factory has its own creation site. Connect its
            // actual result use to the same return inventory as other calls.
            let args = selected_arguments(checker, nodes, names, declaration, target)?;
            let [argument] = args.as_slice() else {
                return None;
            };
            factory_call = Some(argument.parent()?);
        }
        let return_type = declaration.type_node()?;
        let declared = checker.get_type_from_type_node_exported(return_type);
        let (index, _) = tags.view_of(declared)?;
        let view = checked.function_tags.closures[index].view;
        let ty = crate::hir::ValueType {
            payload: Some(PayloadKind::View(view)),
            null: crate::check::declared_types::members(&declared)
                .iter()
                .copied()
                .any(nullability::is_null),
            undefined: nullability::states_undefined(declared),
        };
        (None, ty, Vec::new())
    } else {
        if !(tsrs_ast::is_var_const(declaration) || tsrs_ast::is_var_let(declaration))
            || crate::check::module_evaluation::module_owned_declaration(declaration)
        {
            return None;
        }
        let ty = binding_storage_type(checker, checked, source, name, tags)?;
        if let Some(PayloadKind::Object(shape)) = ty.payload {
            let (field, ty, input) = match record_input {
                Some(input) => input,
                None => holder(checker, project, declaration, shape)?,
            };
            (Some(field), ty, vec![input])
        } else {
            (None, ty, Vec::new())
        }
    };
    let Some(PayloadKind::View(view)) = ty.payload else {
        return None;
    };
    let signature = checked
        .function_tags
        .closures
        .iter()
        .position(|closure| closure.view == view)?;
    let return_declaration = !method_slot && super::closed_results::is_result(declaration);
    let slot = field.map_or(declaration, |f| f.declaration);
    // An assigned method's written type is its return type, never an
    // annotation of the field the method becomes.
    let authored_type = if method_slot { None } else { slot.type_node() };
    let authored =
        authored_type.map(|annotation| checker.get_type_from_type_node_exported(annotation));
    let declared = if return_declaration {
        let signature = checker.get_signature_from_declaration_exported(declaration);
        Some(checker.get_return_type_of_signature_exported(signature))
    } else {
        checker
            .symbol_at(slot.name()?)
            .map(|symbol| crate::check::element_types::symbol_type(checker, symbol))
    };
    // An optional property contributes the undefined alternative at the slot,
    // independently of the written value type.
    let written_exact = authored.is_some_and(|authored| {
        exact_slot_type(
            tags,
            authored,
            ty,
            field.is_some_and(|field| field.declaration.question_token().is_some()),
        )
    });
    let declared_exact =
        declared.is_some_and(|declared| exact_storage_type(tags, declared, ty)) || written_exact;
    let annotation = if return_declaration {
        if let Some(return_type) = declaration.type_node() {
            if !written_exact {
                return None;
            }
            Some(mixed_reads::span(return_type, source)?)
        } else {
            if method.is_none() || !declared_exact {
                return None;
            }
            None
        }
    } else if let Some(annotation) = authored_type {
        let authored = authored?;
        let authored_matches_declared = match declared {
            Some(declared) => {
                authored == declared
                    || written_exact
                    || (checker.is_type_assignable_to_exported(authored, declared)
                        && checker.is_type_assignable_to_exported(declared, authored))
            }
            None => true,
        };
        if !authored_matches_declared || !declared_exact {
            return None;
        }
        Some(mixed_reads::span(annotation, source)?)
    } else {
        None
    };
    let inferred_exact = annotation.is_none() && declared_exact;
    let returned = if return_declaration {
        returns.sites(checker, declaration)?
    } else {
        Vec::new()
    };
    let initializer = if method_slot {
        Some(crate::check::value_methods::function_span(checker, source, declaration)?.1)
    } else if class_storage || return_declaration {
        None
    } else {
        declaration
            .initializer()
            .and_then(|node| mixed_reads::span(node, source))
    };
    let arguments = if declaration.kind() == Kind::Parameter {
        inputs
            .iter()
            .map(|&arg| {
                Some((
                    mixed_reads::span(arg.parent()?, source)?,
                    mixed_reads::span(arg, source)?,
                ))
            })
            .collect::<Option<Vec<_>>>()?
    } else {
        Vec::new()
    };
    let omitted = match field {
        Some(field) => omitted_slots(checker, project, field, ty)?,
        None => Vec::new(),
    };
    let omitted_properties = if declaration.type_node().is_some() {
        omitted
            .iter()
            .map(|field| mixed_reads::span(field.declaration.type_node()?, source))
            .collect::<Option<Vec<_>>>()?
    } else {
        Vec::new()
    };
    Some(Binding {
        bound_target: bound_target(name),
        factory_call,
        inputs,
        returned,
        result_calls,
        field,
        omitted,
        home,
        signature,
        inferred_exact,
        printable: ClosureStorageBinding {
            method,
            declaration: mixed_reads::span(name, source)?,
            arguments,
            home: Some(home_span),
            property: declaration.type_node().and(field).and(annotation),
            omitted_properties,
            annotation: if field.is_some() {
                declaration
                    .type_node()
                    .and_then(|node| mixed_reads::span(node, source))
            } else {
                annotation
            },
            initializer,
            constant: declaration.kind() == Kind::Parameter || tsrs_ast::is_var_const(declaration),
            null: ty.null,
            undefined: ty.undefined,
            uses: Vec::new(),
            origins: Vec::new(),
            capture_reads: Vec::new(),
            inferred_holder: method_slot && inferred_exact,
        },
    })
}

/// The authored selected field and its actual checked physical layout, shared
/// by the allocation initializer and each retained lexical holder alias.
fn holder_slot(
    checker: &mut Checker,
    project: &ProjectTypes,
    node: P<Node>,
    shape: crate::hir::ShapeId,
    selected: &str,
) -> Option<(SelectedField, ValueType)> {
    if node.type_node()?.kind() != Kind::TypeLiteral {
        return None;
    }
    let mut result = None;
    for &field in node.type_node()?.members() {
        let (slot, ty) = record_slot(checker, project, field, shape)?;
        let key = checker.symbol_at(field.name()?)?;
        if key.name() == selected {
            if result.replace((slot, ty)).is_some() {
                return None;
            }
        } else if field.question_token().is_none() {
            return None;
        }
    }
    result
}

fn record_slot(
    checker: &mut Checker,
    project: &ProjectTypes,
    field: P<Node>,
    shape: crate::hir::ShapeId,
) -> Option<(SelectedField, ValueType)> {
    if field.kind() != Kind::PropertySignature {
        return None;
    }
    let key = field.name().filter(|n| n.kind() == Kind::Identifier)?;
    let symbol = checker.symbol_at(key)?;
    let layout = project.records.field(shape, symbol.name())?;
    if layout.optional != field.question_token().is_some() {
        return None;
    }
    Some((
        SelectedField {
            declaration: field,
            target: ObjectFieldTarget {
                shape,
                field: layout.identity,
            },
        },
        layout.ty,
    ))
}

/// These members have no producer. Their exact optional source annotation
/// accepts the same checked callable representation as the actual selected
/// member; the closed allocation census separately proves omission.
fn omitted_slots(
    checker: &mut Checker,
    project: &ProjectTypes,
    selected: SelectedField,
    storage: ValueType,
) -> Option<Vec<SelectedField>> {
    let mut siblings = Vec::new();
    let mut identities = HashSet::default();
    identities.insert(selected.target.field);
    for &field in selected.declaration.parent()?.members() {
        if field == selected.declaration {
            continue;
        }
        let (slot, ty) = record_slot(checker, project, field, selected.target.shape)?;
        if field.question_token().is_none()
            || !ty.undefined
            || ty.payload != storage.payload
            || ty.null != storage.null
            || !identities.insert(slot.target.field)
        {
            return None;
        }
        let written = checker.get_type_from_type_node_exported(field.type_node()?);
        let symbol = checker.symbol_at(field.name()?)?;
        if crate::check::records::OBJECT_PROTOTYPE_MEMBERS.contains(&symbol.name()) {
            return None;
        }
        let declared = crate::check::element_types::symbol_type(checker, symbol);
        if !exact_storage_type(&project.function_tags, declared, ty)
            || !exact_slot_type(&project.function_tags, written, ty, true)
        {
            return None;
        }
        siblings.push(slot);
    }
    Some(siblings)
}

fn holder(
    checker: &mut Checker,
    project: &ProjectTypes,
    node: P<Node>,
    shape: crate::hir::ShapeId,
) -> Option<(SelectedField, ValueType, P<Node>)> {
    if !tsrs_ast::is_var_const(node) {
        return None;
    }
    let literal = node
        .initializer()
        .filter(|v| v.kind() == Kind::ObjectLiteralExpression)?;
    // A second member can overwrite the same key or introduce an alias through a spread.
    let [property] = literal.as_object_literal_expression().properties().nodes() else {
        return None;
    };
    if property.kind() != Kind::PropertyAssignment {
        return None;
    }
    let written = property.name().filter(|n| n.kind() == Kind::Identifier)?;
    let key = checker.symbol_at(written)?.name().to_owned();
    let (field, ty) = holder_slot(checker, project, node, shape, &key)?;
    Some((field, ty, property.initializer()?))
}

/// An inferred alias has no nested authored annotation to rewrite. Authenticate
/// its exact checked record view and inherited property declaration instead.
fn alias_slot(
    checker: &mut Checker,
    context: &BindingContext<'_>,
    declaration: P<Node>,
    root: SelectedField,
) -> Option<(SelectedField, ValueType)> {
    let name = declaration.name()?;
    let actual = binding_storage_type(
        checker,
        context.checked,
        context.source,
        name,
        &context.project.function_tags,
    )?;
    let Some(PayloadKind::Object(shape)) = actual.payload else {
        return None;
    };
    if actual.null || actual.undefined {
        return None;
    }
    let root_name = checker
        .symbol_at(root.declaration.name()?)?
        .name()
        .to_owned();
    if declaration.type_node().is_some() {
        let (field, ty) = holder_slot(checker, context.project, declaration, shape, &root_name)?;
        return (checker.symbol_at(field.declaration.name()?)?.name() == root_name)
            .then_some((field, ty));
    }
    if shape != root.target.shape {
        return None;
    }
    let symbol = checker.symbol_at(name)?;
    let declared = crate::check::element_types::symbol_type(checker, symbol);
    let property = checker.get_property_of_type_exported(declared, &root_name)?;
    if property.value_declaration() != Some(root.declaration) {
        return None;
    }
    let layout = context.project.records.field(shape, &root_name)?;
    (layout.identity == root.target.field
        && layout.optional == root.declaration.question_token().is_some())
    .then_some((root, layout.ty))
}

/// An actual declared type (authored or inferred) must name exactly the
/// checked closure view and the same absence alternatives.
fn exact_storage_type(
    tags: &crate::check::function_tags::Tags,
    declared: P<Type>,
    storage: crate::hir::ValueType,
) -> bool {
    let Some(PayloadKind::View(view)) = storage.payload else {
        return false;
    };
    let Some((index, _)) = tags.view_of(declared) else {
        return false;
    };
    tags.view_declarations
        .get(index)
        .is_some_and(|declaration| declaration.1.0 == view.0)
        && nullability::states_undefined(declared) == storage.undefined
        && crate::check::declared_types::members(&declared)
            .iter()
            .copied()
            .any(nullability::is_null)
            == storage.null
}

fn same_omitted_slots(
    checker: &mut Checker,
    root: &[SelectedField],
    alias: &[SelectedField],
) -> bool {
    let names = |checker: &mut Checker, slots: &[SelectedField]| {
        slots
            .iter()
            .map(|slot| {
                Some(
                    checker
                        .symbol_at(slot.declaration.name()?)?
                        .name()
                        .to_owned(),
                )
            })
            .collect::<Option<HashSet<_>>>()
    };
    names(checker, root)
        .zip(names(checker, alias))
        .is_some_and(|(root, alias)| root == alias)
}

/// The optional token contributes undefined to checked record storage but
/// is not part of the written property type itself.
fn exact_slot_type(
    tags: &crate::check::function_tags::Tags,
    authored: P<Type>,
    mut storage: ValueType,
    optional: bool,
) -> bool {
    if optional {
        if !storage.undefined {
            return false;
        }
        storage.undefined = nullability::states_undefined(authored);
    }
    exact_storage_type(tags, authored, storage)
}

/// A discarded result has no value consumer to authenticate the assignment site.
fn assignment_statement(write: &value_flow::Write) -> Option<P<Node>> {
    if !write.is_direct() || write.reads || write.deletes || write.value.is_none() {
        return None;
    }
    let outer = wrappers::outer(write.node, wrappers::PARENTHESES);
    outer.parent().filter(|statement| {
        statement.kind() == Kind::ExpressionStatement && statement.expression() == Some(outer)
    })
}

impl Census<'_> {
    /// A wider signature describes the destination of a checked entrance.
    /// Ordinary storage edges still require an identical view.
    fn accepts(&self, target: &Binding, actual: usize) -> bool {
        actual == target.signature
            || (module_formal(target)
                && self
                    .facts
                    .closure_supers
                    .contains(&(actual, target.signature)))
    }

    fn checked_origin(
        &self,
        checker: &mut Checker,
        producer: P<Node>,
        function: &crate::check::ClosureFunction,
        binding: &Binding,
        found: &mut Uses,
    ) -> Option<()> {
        if !self.accepts(binding, function.signature)
            || !checked_function_origin(checker, producer, function, false)
        {
            return None;
        }
        if module_formal(binding) {
            let view = self.facts.closures.get(binding.signature)?;
            found.wider_entrance |= function.signature != binding.signature
                || producer.parameters().len() < view.signature.parameters.len();
        }
        Some(())
    }

    fn component_binding(
        &self,
        checker: &mut Checker,
        source: P<Node>,
        binding: &Binding,
    ) -> Option<P<Node>> {
        let source = wrappers::skip_outer_expressions(source, wrappers::PARENTHESES);
        if source.kind() != Kind::Identifier {
            return None;
        }
        let declaration = method_values::read_symbol(checker, source)?.value_declaration()?;
        let other = self.bindings.get(&declaration)?;
        (other.field.is_none()
            && self.accepts(binding, other.signature)
            && (other.home == binding.home
                || self
                    .transfers
                    .contains_key(&wrappers::outer(source, wrappers::PARENTHESES))))
        .then_some(declaration)
    }

    /// An immutable actual formal may be transported into a proved assigned
    /// method slot. The same checked declaration/signature and slot write
    /// census must participate in its storage component.
    fn formal_slot_target(
        &self,
        checker: &mut Checker,
        target: P<Node>,
        binding: &Binding,
    ) -> Option<P<Node>> {
        if !module_function_home(binding.home)
            || !binding.printable.constant
            || binding.printable.null
            || binding.printable.undefined
            || binding.field.is_some()
            || (binding.printable.arguments.is_empty()
                && !binding.inferred_exact
                && binding.printable.annotation.is_none())
        {
            return None;
        }
        let target = wrappers::skip_outer_expressions(target, wrappers::PARENTHESES);
        let symbol = crate::check::called_body::possible_symbol(checker, target)?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        let slot = self.bindings.get(declaration)?;
        (crate::check::method_fields::is_slot(*declaration)
            && slot.printable.inferred_holder
            && slot.signature == binding.signature)
            .then_some(*declaration)
    }

    fn nullish(
        &self,
        checker: &mut Checker,
        value: P<Node>,
        binding: &Binding,
        found: &mut Uses,
    ) -> Option<()> {
        if !held_literal::written_nullish(checker, value) {
            return None;
        }
        let exact = wrappers::skip_outer_expressions(value, wrappers::PARENTHESES);
        // The actual absence literal can be retained as-is. A name for absence
        // must be the canonical global, not an unproved alias.
        if exact.kind() == Kind::Identifier {
            let symbol = method_values::read_symbol(checker, exact)?;
            if !checker.is_undefined_symbol(symbol) {
                return None;
            }
            found
                .undefined_reads
                .insert(mixed_reads::span(exact, self.source)?);
        }
        let ty = checker.type_at(exact);
        (binding.printable.null && nullability::is_null(ty)
            || binding.printable.undefined && nullability::is_undefined(ty))
        .then_some(())
    }

    fn matches_field(
        &self,
        checker: &mut Checker,
        member: P<Node>,
        field: SelectedField,
    ) -> Option<()> {
        let key = member.name()?;
        let offset = InstancePosition::authored(mixed_reads::span(key, self.source)?.start);
        (self.objects.object_field_references.get(&offset) == Some(&field.target)
            && checker.symbol_at(key)?.value_declaration() == Some(field.declaration))
        .then_some(())
    }

    /// Project the complete alias census from the shared allocation authority,
    /// not from an annotation or a receiver's spelling.
    fn register_holder_aliases(
        &mut self,
        checker: &mut Checker,
        context: &BindingContext<'_>,
        names: &mut crate::check::shared_writes::flow::whole::Names,
        selected: &value_flow::SelectedRecordMember,
    ) -> Option<()> {
        let root_declaration = selected.root.binding()?;
        if selected.aliases.is_empty() || self.record_alias_roots.contains(&root_declaration) {
            return Some(());
        }
        let root = self.bindings.get(&root_declaration)?;
        let root_field = root.field?;
        let (signature, home, null, undefined) = (
            root.signature,
            root.home,
            root.printable.null,
            root.printable.undefined,
        );
        let mut children = HashMap::<_, Vec<_>>::default();
        for alias in &selected.aliases {
            children
                .entry(alias.source.binding()?)
                .or_default()
                .push(alias);
        }
        let mut frontier = vec![(root_declaration, root_field)];
        let mut seen = HashSet::default();
        seen.insert(root_declaration);
        let mut pending = Vec::new();
        while let Some((source, source_field)) = frontier.pop() {
            for alias in children.remove(&source).unwrap_or_default() {
                if !seen.insert(alias.declaration) {
                    return None;
                }
                let edge = (source, alias.declaration);
                if let Some(existing) = self.bindings.get(&alias.declaration) {
                    if self.record_alias_reads.get(&alias.read) != Some(&edge) {
                        return None;
                    }
                    frontier.push((alias.declaration, existing.field?));
                    continue;
                }
                let (field, ty) = alias_slot(checker, context, alias.declaration, source_field)?;
                let input = alias.declaration.initializer()?;
                if wrappers::skip_outer_expressions(input, wrappers::PARENTHESES) != alias.read {
                    return None;
                }
                let projected = binding(
                    checker,
                    context,
                    alias.declaration,
                    names,
                    Some((field, ty, input)),
                )?;
                if projected.home != home
                    || projected.signature != signature
                    || projected.printable.null != null
                    || projected.printable.undefined != undefined
                    || !same_omitted_slots(checker, &root.omitted, &projected.omitted)
                {
                    return None;
                }
                frontier.push((alias.declaration, projected.field?));
                pending.push((alias.read, edge, projected));
            }
        }
        if !children.is_empty() {
            return None;
        }
        for (read, edge, projected) in pending {
            self.record_alias_reads.insert(read, edge);
            self.bindings.insert(edge.1, projected);
        }
        self.record_alias_roots.insert(root_declaration);
        Some(())
    }

    /// The actual checked closure invocation demands the same member/holder
    /// origin even when no scalar alias is authored.
    fn direct_member_call(&self, call: P<Node>) -> Option<(P<Node>, usize, P<Node>)> {
        if call.kind() != Kind::CallExpression {
            return None;
        }
        let member = wrappers::skip_outer_expressions(call.expression()?, wrappers::PARENTHESES);
        if member.kind() != Kind::PropertyAccessExpression
            || value_flow::called_by(member) != Some(call)
        {
            return None;
        }
        let site = mixed_reads::span(call, self.source)?;
        let signature = *self
            .facts
            .closure_calls
            .get(&crate::site::InstanceSpan::authored(site.start, site.end))?;
        Some((member, signature, value_flow::enclosing_function(member)?))
    }

    fn collect_member_reads(
        &mut self,
        checker: &mut Checker,
        context: &BindingContext<'_>,
        names: &mut crate::check::shared_writes::flow::whole::Names,
        mut candidates: Vec<(P<Node>, usize, P<Node>)>,
    ) {
        let mut held = value_flow::HeldObjects::default();
        // The alias proof may add whole-holder bindings, not new scalar read candidates.
        candidates.extend(self.bindings.iter().filter_map(|(&declaration, binding)| {
            if binding.field.is_some() || declaration.kind() != Kind::VariableDeclaration {
                return None;
            }
            let member =
                wrappers::skip_outer_expressions(declaration.initializer()?, wrappers::PARENTHESES);
            (member.kind() == Kind::PropertyAccessExpression).then_some((
                member,
                binding.signature,
                binding.home,
            ))
        }));
        for (member, signature, home) in candidates {
            let Some(selected) =
                held.selected_callable_record_member(checker, context.nodes, member)
            else {
                continue;
            };
            let Some(root_declaration) = selected.root.binding() else {
                continue;
            };
            let Some(root) = self.bindings.get(&root_declaration) else {
                continue;
            };
            if root.signature != signature
                || root.home != home
                || root.inputs.as_slice() != [selected.producer]
                || !root.omitted.is_empty() && !selected.complete_immutable
                || self
                    .register_holder_aliases(checker, context, names, &selected)
                    .is_none()
            {
                continue;
            }
            if selected.complete_immutable {
                self.omission_proven.insert(root_declaration);
                self.omission_proven
                    .extend(selected.aliases.iter().map(|alias| alias.declaration));
            }
            let Some(receiver) = self.bindings.get(&selected.receiver) else {
                continue;
            };
            let Some(field) = receiver.field else {
                continue;
            };
            if self.matches_field(checker, member, field).is_some() {
                self.member_reads.insert(member, selected.receiver);
            }
        }
    }

    fn origin(
        &self,
        checker: &mut Checker,
        value: P<Node>,
        binding: &Binding,
        found: &mut Uses,
    ) -> Option<StoredValue> {
        found
            .expressions
            .insert(mixed_reads::span(value, self.source)?);
        let inner = wrappers::skip_outer_expressions(value, wrappers::PARENTHESES);
        let site = mixed_reads::span(inner, self.source)?;
        if let Some(&method) = self.results.get(&inner) {
            let result = self.bindings.get(&method)?;
            if result.signature != binding.signature {
                return None;
            }
            // The factory's own return annotation is independent of its
            // consumers. Carry the actual created origin into the caller,
            // without making that annotation depend on every caller use.
            if result.factory_call == Some(inner) {
                let [statement] = result.returned.as_slice() else {
                    return None;
                };
                let producer = statement.expression()?;
                let site = mixed_reads::span(producer, self.source)?;
                let function = self
                    .facts
                    .closure_functions
                    .get(&crate::site::InstanceSpan::authored(site.start, site.end))?;
                self.checked_origin(checker, producer, function, binding, found)?;
                found.expressions.insert(result.printable.home?);
                found.origins.insert(site);
                found.factory_origin = true;
                return Some(StoredValue::Origin(site));
            }
            found.edges.insert(method);
            return Some(StoredValue::Alias(method));
        }
        if let Some(&(source, target)) = self.record_alias_reads.get(&inner) {
            if binding.field.is_none()
                || self.bindings.get(&target)?.printable.declaration
                    != binding.printable.declaration
            {
                return None;
            }
            found.edges.insert(source);
            return Some(StoredValue::Alias(source));
        }
        if let Some(&holder) = self.member_reads.get(&inner) {
            if self.bindings.get(&holder)?.signature != binding.signature {
                return None;
            }
            found.edges.insert(holder);
            return Some(StoredValue::Alias(holder));
        }
        if let Some(function) = self
            .facts
            .closure_functions
            .get(&crate::site::InstanceSpan::authored(site.start, site.end))
        {
            self.checked_origin(checker, inner, function, binding, found)
                .or_else(|| self.local_resolver_origin(checker, inner, value, function, binding))?;
            found.origins.insert(site);
            return Some(StoredValue::Origin(site));
        }
        if let Some(alias) = self.component_binding(checker, value, binding) {
            found.edges.insert(alias);
            return Some(StoredValue::Alias(alias));
        }
        if inner.kind() == Kind::BinaryExpression {
            let left = wrappers::skip_outer_expressions(
                inner.as_binary_expression().left(),
                wrappers::PARENTHESES,
            );
            let write = value_flow::write_of(left)?;
            if write.node == inner
                && write.is_direct()
                && !write.reads
                && !write.deletes
                && write.value.is_some()
            {
                let assigned = self.component_binding(checker, left, binding)?;
                found.edges.insert(assigned);
                return Some(StoredValue::Alias(assigned));
            }
        }
        self.nullish(checker, value, binding, found)?;
        Some(StoredValue::Absent)
    }

    /// A resolving function is an existing generated closure allocation at its
    /// authenticated single read, not an authored function-expression producer.
    /// The receipt here applies only to the immutable local initialized by that
    /// read in the same executor; outgoing formals and fields need their own
    /// complete entrance/transport proof.
    fn local_resolver_origin(
        &self,
        checker: &mut Checker,
        inner: P<Node>,
        value: P<Node>,
        function: &crate::check::ClosureFunction,
        binding: &Binding,
    ) -> Option<()> {
        (function.resolver.is_some()
            && function.signature == binding.signature
            && binding.field.is_none()
            && binding.printable.constant
            && binding.printable.annotation.is_some()
            && binding.printable.arguments.is_empty()
            && mixed_reads::span(value, self.source) == binding.printable.initializer)
            .then_some(())?;
        let local = value.parent().filter(|parent| {
            parent.kind() == Kind::VariableDeclaration && parent.initializer() == Some(value)
        })?;
        (mixed_reads::span(local.name()?, self.source)? == binding.printable.declaration)
            .then_some(())?;
        let [capture] = function.captures.as_slice() else {
            return None;
        };
        let declaration = super::use_symbol(checker, inner)?.value_declaration()?;
        (declaration.parent() == Some(binding.home)).then_some(())?;
        let site = mixed_reads::span(declaration.name()?, self.source)?;
        (capture.declaration == crate::site::InstancePosition::authored(site.start)).then_some(())
    }

    /// The assigned slot publishes the union of every actual replacement
    /// value, not a local lexical binding's ordered read. Reuse the lower
    /// shared origin census for selected, returned or aliased function values.
    fn slot_replacement(
        &self,
        checker: &mut Checker,
        value: P<Node>,
        binding: &Binding,
        found: &mut Uses,
        origins: &mut SlotOrigins<'_>,
    ) -> Option<StoredValue> {
        found
            .expressions
            .insert(mixed_reads::span(value, self.source)?);
        let functions = crate::check::shared_writes::flow::whole::spelled_functions(
            checker,
            origins.nodes,
            origins.names,
            value,
        )?;
        let mut sites = HashSet::default();
        for producer in functions {
            let (_, site) =
                crate::check::value_methods::function_span(checker, self.source, producer)?;
            let function = self
                .facts
                .closure_functions
                .get(&crate::site::InstanceSpan::authored(site.start, site.end))?;
            self.checked_origin(checker, producer, function, binding, found)?;
            // An exact retained RHS subtree authenticates its own actual
            // producer nodes too. A producer reached through an alias or
            // call outside that subtree retains its own independent site.
            if !std::iter::successors(Some(producer), |node| node.parent())
                .any(|node| node == value)
            {
                found.expressions.insert(site);
            }
            sites.insert(site);
        }
        found.origins.extend(sites.iter().copied());
        if sites.len() == 1 {
            Some(StoredValue::Origin(*sites.iter().next()?))
        } else {
            (!sites.is_empty()).then_some(StoredValue::ClosedOrigins)
        }
    }

    /// A retained named local producer has no scalar variable binding.
    /// Consume the existing complete function-origin census and the exact
    /// receiverless declaration receipt, never the written callable type.
    fn named_record_origin(
        &self,
        checker: &mut Checker,
        value: P<Node>,
        binding: &Binding,
        found: &mut Uses,
        origins: &mut SlotOrigins<'_>,
    ) -> Option<StoredValue> {
        let inner = wrappers::skip_outer_expressions(value, wrappers::PARENTHESES);
        let producer = method_values::read_symbol(checker, inner)?.value_declaration()?;
        if !crate::check::shared_writes::flow::whole::receiverless_declared_function(
            checker,
            origins.nodes,
            origins.names,
            producer,
        ) {
            return None;
        }
        let mut functions = crate::check::shared_writes::flow::whole::spelled_functions(
            checker,
            origins.nodes,
            origins.names,
            value,
        )?;
        if functions.next() != Some(producer) || functions.next().is_some() {
            return None;
        }
        let (_, site) = crate::check::value_methods::function_span(checker, self.source, producer)?;
        let function = self
            .facts
            .closure_functions
            .get(&crate::site::InstanceSpan::authored(site.start, site.end))?;
        if function.resolver.is_some() || function.signature != binding.signature {
            return None;
        }
        found
            .expressions
            .insert(mixed_reads::span(value, self.source)?);
        found.expressions.insert(site);
        found.origins.insert(site);
        Some(StoredValue::Origin(site))
    }

    /// Initial values supplied by the actual closed entrance or selected
    /// record property, before the ordinary read/write census.
    fn binding_inputs(
        &self,
        checker: &mut Checker,
        binding: &Binding,
        found: &mut Uses,
        slot_origins: &mut SlotOrigins<'_>,
    ) -> Option<()> {
        if binding.field.is_some() {
            found.expressions.insert(binding.printable.initializer?);
        }
        for &input in &binding.inputs {
            let origin = self.origin(checker, input, binding, found).or_else(|| {
                binding.field?;
                self.named_record_origin(checker, input, binding, found, slot_origins)
            })?;
            if module_formal(binding) {
                match origin {
                    StoredValue::Origin(_) => {}
                    StoredValue::Alias(_) => {
                        // The actual slot input authority also answers
                        // the complete classes through a supplied alias.
                        self.slot_replacement(checker, input, binding, found, slot_origins)?;
                    }
                    StoredValue::Absent | StoredValue::ClosedOrigins => return None,
                }
            }
        }
        Some(())
    }

    fn binding_uses(
        &self,
        checker: &mut Checker,
        declaration: P<Node>,
        binding: &Binding,
        uses: &[P<Node>],
        found: &mut Uses,
        slot_origins: &mut SlotOrigins<'_>,
    ) -> Option<()> {
        if !binding.omitted.is_empty() && !self.omission_proven.contains(&declaration) {
            return None;
        }
        let method_slot = crate::check::method_fields::is_slot(declaration);
        let class_storage = declaration.kind() == Kind::PropertyDeclaration || method_slot;
        if method_slot {
            // The actual authored method is the first stored function. Its
            // existing value-method origin starts at the parameter list, as
            // does the arrow in the checked slot rewrite.
            let site = binding.printable.initializer?;
            let function = self
                .facts
                .closure_functions
                .get(&crate::site::InstanceSpan::authored(site.start, site.end))?;
            if function.signature != binding.signature
                || !checked_function_origin(checker, declaration, function, true)
            {
                return None;
            }
            found.origins.insert(site);
            // The property initializer is authenticated as the checked
            // method-to-arrow rewrite, not as an authored expression.
            found.writes.push(StoredWrite {
                site: declaration,
                target: declaration,
                statement: None,
                input: StoredValue::Origin(site),
            });
        } else if !binding.returned.is_empty() {
            for &statement in &binding.returned {
                let value = statement.expression()?;
                let input = self.origin(checker, value, binding, found)?;
                found.writes.push(StoredWrite {
                    site: value,
                    target: declaration,
                    statement: Some(statement),
                    input,
                });
                found.references.push(ClosureStorageUse {
                    span: mixed_reads::span(statement, self.source)?,
                    write: true,
                    type_query: false,
                });
            }
            for &call in &binding.result_calls {
                self.read_use(checker, call, binding, found)?;
                found.references.push(ClosureStorageUse {
                    span: mixed_reads::span(call, self.source)?,
                    write: false,
                    type_query: false,
                });
            }
        } else if !binding.inputs.is_empty() {
            self.binding_inputs(checker, binding, found, slot_origins)?;
        } else if let Some(value) = declaration.initializer() {
            let input = self.origin(checker, value, binding, found)?;
            if matches!(input, StoredValue::Alias(_))
                && module_function_home(binding.home)
                && binding.printable.constant
                && binding.printable.annotation.is_some()
            {
                let mut exact = Uses::default();
                if self
                    .slot_replacement(checker, value, binding, &mut exact, slot_origins)
                    .is_some()
                {
                    found.formal_alias = Some(AliasOrigins {
                        origins: exact.origins,
                        expressions: exact.expressions,
                    });
                }
            }
            found.writes.push(StoredWrite {
                site: value,
                target: declaration,
                statement: value_flow::order::declaration_statement(declaration),
                input,
            });
        } else if (binding.printable.constant || !binding.printable.undefined)
            && !class_storage
            && declaration.kind() != Kind::FunctionDeclaration
        {
            return None;
        }
        for &node in uses {
            if method_slot {
                let symbol = crate::check::called_body::possible_symbol(checker, node)?;
                if symbol.declarations() != [declaration] {
                    return None;
                }
                if let Some(write) = value_flow::write_of(node) {
                    if !write.is_direct() || write.reads || write.deletes {
                        return None;
                    }
                    let value = write.value?;
                    let input =
                        self.slot_replacement(checker, value, binding, found, slot_origins)?;
                    found.writes.push(StoredWrite {
                        site: value,
                        target: node,
                        statement: assignment_statement(&write),
                        input,
                    });
                    found.references.push(ClosureStorageUse {
                        span: mixed_reads::span(write.node, self.source)?,
                        write: true,
                        type_query: false,
                    });
                } else {
                    let call = value_flow::called_by(node)?;
                    let site = mixed_reads::span(call, self.source)?;
                    if self
                        .facts
                        .closure_calls
                        .get(&crate::site::InstanceSpan::authored(site.start, site.end))
                        != Some(&binding.signature)
                    {
                        return None;
                    }
                    found.expressions.insert(site);
                    found.references.push(ClosureStorageUse {
                        span: site,
                        write: false,
                        type_query: false,
                    });
                }
                continue;
            }
            let site = mixed_reads::span(node, self.source)?;
            if !class_storage
                && value_flow::enclosing_function(node) != Some(binding.home)
                && !binding.printable.capture_reads.contains(&site)
            {
                return None;
            }
            if crate::check::lexical_type_homes::enclosing_query(node).is_some() {
                // Retained callable queries do not authenticate a whole record
                // or a parameter whose execution home may move during lifting.
                if !binding.inputs.is_empty() {
                    return None;
                }
                let proof = storage_queries::prove(
                    checker,
                    &storage_queries::Queried {
                        source: self.source,
                        type_aliases: self.type_aliases,
                        declaration,
                        name: binding.printable.declaration,
                        home: binding.home,
                    },
                    node,
                    |typed| {
                        let target = self.bindings.get(&typed)?;
                        let closed = target.home == binding.home
                            && target.signature == binding.signature
                            && !target.printable.null
                            && !target.printable.undefined;
                        target.printable.annotation.filter(|_| closed)
                    },
                )?;
                found.edges.extend(proof.bindings);
                found.query_sites.push((proof.footprint.query, proof.site));
                found.queries.push(proof.footprint);
                found.references.push(ClosureStorageUse {
                    span: site,
                    write: false,
                    type_query: true,
                });
                continue;
            }
            if let Some(write) = value_flow::write_of(node) {
                if binding.field.is_some() {
                    return None;
                }
                if class_storage {
                    let value = write.value?;
                    let input = self.origin(checker, value, binding, found)?;
                    found.writes.push(StoredWrite {
                        site: value,
                        target: node,
                        statement: assignment_statement(&write),
                        input,
                    });
                    found.references.push(ClosureStorageUse {
                        span: site,
                        write: true,
                        type_query: false,
                    });
                    continue;
                }
                let statement = assignment_statement(&write);
                if let Some(statement) = statement {
                    found.assignments.insert((
                        mixed_reads::span(statement, self.source)?,
                        mixed_reads::span(
                            wrappers::outer(write.node, wrappers::PARENTHESES),
                            self.source,
                        )?,
                    ));
                } else {
                    if !write.is_direct() || write.reads || write.deletes {
                        return None;
                    }
                    self.read_use(checker, write.node, binding, found)?;
                }
                let value = write.value?;
                let input = self.origin(checker, value, binding, found)?;
                found.writes.push(StoredWrite {
                    site: value,
                    target: node,
                    statement,
                    input,
                });
                found.references.push(ClosureStorageUse {
                    span: site,
                    write: true,
                    type_query: false,
                });
                continue;
            }
            if let Some(field) = binding.field {
                self.record_binding_read(checker, declaration, binding, node, field, found)?;
            } else if class_storage {
                let access = node
                    .parent()
                    .filter(|parent| parent.kind() == Kind::PropertyAccessExpression)
                    .filter(|parent| parent.as_property_access_expression().name() == node)?;
                if let Some(write) = value_flow::write_of(access) {
                    let value = write.value?;
                    let input = self.origin(checker, value, binding, found)?;
                    found.writes.push(StoredWrite {
                        site: value,
                        target: node,
                        statement: assignment_statement(&write),
                        input,
                    });
                    found.references.push(ClosureStorageUse {
                        span: site,
                        write: true,
                        type_query: false,
                    });
                    continue;
                }
                if let Some(call) = value_flow::called_by(access) {
                    let call_site = mixed_reads::span(call, self.source)?;
                    if self
                        .facts
                        .closure_calls
                        .get(&crate::site::InstanceSpan::authored(
                            call_site.start,
                            call_site.end,
                        ))
                        != Some(&binding.signature)
                    {
                        return None;
                    }
                    found.expressions.insert(call_site);
                    found.references.push(ClosureStorageUse {
                        span: call_site,
                        write: false,
                        type_query: false,
                    });
                    continue;
                }
                return None;
            } else if let Some(&index) = self.stores.inputs.get(&node) {
                found.array_inputs.push((index, site));
            } else {
                self.read_use(checker, node, binding, found)?;
            }
            found.references.push(ClosureStorageUse {
                span: site,
                write: false,
                type_query: false,
            });
        }
        found
            .references
            .sort_by_key(|use_| (use_.span.start, use_.span.end));
        (!found
            .references
            .windows(2)
            .any(|pair| pair[0].span == pair[1].span))
        .then_some(())
    }

    /// Observe only the actual member, an exact whole-holder edge, or
    /// a closed omitted sibling's optional invocation.
    fn record_binding_read(
        &self,
        checker: &mut Checker,
        declaration: P<Node>,
        binding: &Binding,
        node: P<Node>,
        field: SelectedField,
        found: &mut Uses,
    ) -> Option<()> {
        let outer = wrappers::outer(node, wrappers::PARENTHESES);
        if let Some(&(source, target)) = self.record_alias_reads.get(&node) {
            if source != declaration
                || !matches!(value_flow::sink(outer), Sink::Initializes(actual) if actual == target)
            {
                return None;
            }
            return self.read_use(checker, node, binding, found);
        }
        let Sink::Member(member) = value_flow::sink(outer) else {
            return None;
        };
        if self.matches_field(checker, member, field).is_some() {
            if value_flow::called_by(member).is_none()
                && self.member_reads.get(&member) != Some(&declaration)
            {
                return None;
            }
        } else {
            let omitted = binding
                .omitted
                .iter()
                .any(|&slot| self.matches_field(checker, member, slot).is_some());
            if !omitted
                || member.question_dot_token().is_some()
                || !value_flow::called_by(member)
                    .is_some_and(|call| call.question_dot_token().is_some())
            {
                return None;
            }
        }
        self.read_use(checker, member, binding, found)
    }

    fn read_use(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        binding: &Binding,
        found: &mut Uses,
    ) -> Option<()> {
        let outer = wrappers::outer(node, wrappers::PARENTHESES);
        if let Some(&(call, signature)) = self
            .trailing_calls
            .get(&mixed_reads::span(outer, self.source)?)
        {
            // The checked held invocation identifies the terminal call of
            // this actual stored value, not any arbitrary member use.
            if signature != binding.signature {
                return None;
            }
            found.expressions.insert(call);
            return Some(());
        }
        match value_flow::sink(outer) {
            Sink::Callee(call) => {
                let site = mixed_reads::span(call, self.source)?;
                let actual = *self
                    .facts
                    .closure_calls
                    .get(&crate::site::InstanceSpan::authored(site.start, site.end))?;
                if actual != binding.signature
                    && !(binding.result_calls.contains(&node)
                        && self.facts.result_forwards.contains(&site)
                        && self
                            .facts
                            .closure_supers
                            .contains(&(binding.signature, actual)))
                {
                    return None;
                }
                if module_formal(binding) {
                    found.invocations.push(site);
                }
                found.expressions.insert(site);
            }
            Sink::Compared => {
                let comparison = outer.parent()?;
                let other = value_flow::compared_with(outer)?;
                if binding.printable.constant
                    && self
                        .component_binding(checker, other, binding)
                        .is_some_and(|node| {
                            let peer = &self.bindings[&node];
                            peer.printable.constant && peer.signature == binding.signature
                        })
                {
                    // Comparing two retained local identities observes neither
                    // call signature and does not transfer an origin.
                    found.direct_observation = true;
                } else {
                    self.nullish(checker, other, binding, found)?;
                }
                found
                    .expressions
                    .insert(mixed_reads::span(comparison, self.source)?);
            }
            Sink::Initializes(target) if value_flow::opaque_const(checker, target) => {
                // Keep this read in the direct call's census. The erased
                // destination cannot supply an origin or receive a callable view.
                found.direct_observation = true;
                found
                    .expressions
                    .insert(mixed_reads::span(outer, self.source)?);
            }
            Sink::Initializes(target) => {
                let other = self.bindings.get(&target)?;
                if (other.home != binding.home && !binding.result_calls.contains(&node))
                    || other.signature != binding.signature
                {
                    return None;
                }
                found.edges.insert(target);
                found
                    .expressions
                    .insert(mixed_reads::span(outer, self.source)?);
            }
            Sink::Argument(_) | Sink::Property { .. } => {
                let target = *self.transfers.get(&outer)?;
                if !self.accepts(self.bindings.get(&target)?, binding.signature) {
                    return None;
                }
                found.edges.insert(target);
            }
            Sink::Unused if binding.result_calls.contains(&node) => {}
            Sink::Through(_) => {
                let value_flow::ObjectUse::Kept(Sink::Assigned { binary, target }) =
                    value_flow::object_use(outer)
                else {
                    return None;
                };
                let write = value_flow::write_of(wrappers::skip_outer_expressions(
                    target,
                    wrappers::PARENTHESES,
                ))?;
                if write.node != binary || assignment_statement(&write).is_none() {
                    return None;
                }
                // The slot's complete whole-RHS source proof authenticates
                // every selected producer, including both conditional arms.
                found
                    .formal_slots
                    .insert(self.formal_slot_target(checker, target, binding)?);
            }
            Sink::Assigned { binary, target } => {
                let write = value_flow::write_of(wrappers::skip_outer_expressions(
                    target,
                    wrappers::PARENTHESES,
                ))?;
                if write.node != binary || write.value != Some(outer) {
                    return None;
                }
                // The target's write census owns the result sink, including a used assignment.
                if let Some(other) = self.component_binding(checker, target, binding) {
                    found.edges.insert(other);
                } else {
                    assignment_statement(&write)?;
                    found
                        .formal_slots
                        .insert(self.formal_slot_target(checker, target, binding)?);
                }
            }
            _ => return None,
        }
        Some(())
    }
}

fn sorted(set: HashSet<SourceSpan>) -> Vec<SourceSpan> {
    let mut values: Vec<_> = set.into_iter().collect();
    values.sort_by_key(|site| (site.start, site.end));
    values
}

fn checked_function_origin(
    checker: &mut Checker,
    producer: P<Node>,
    function: &crate::check::ClosureFunction,
    value_method: bool,
) -> bool {
    function.resolver.is_none()
        && crate::check::value_methods::is_function_expression(checker, producer)
        && crate::check::value_methods::is_value_method(checker, producer) == value_method
}

fn module_function_home(home: P<Node>) -> bool {
    home.kind() == Kind::FunctionDeclaration
        && value_flow::enclosing_function(home).is_none()
        && home.type_parameters().is_empty()
        && !home.modifier_flags().contains(ModifierFlags::Export)
}

fn module_formal(binding: &Binding) -> bool {
    !binding.bound_target
        && !binding.printable.arguments.is_empty()
        && module_function_home(binding.home)
}

/// Close the new slot transfers using the ordinary component's existing
/// edges, before joining to the independent complete slot components.
#[derive(Default)]
struct FormalSlotLinks {
    blocked: HashSet<P<Node>>,
    transported: HashSet<P<Node>>,
    direct: HashMap<P<Node>, usize>,
}

fn direct_view(
    members: &[P<Node>],
    bindings: &HashMap<P<Node>, Binding>,
    uses: &HashMap<P<Node>, Uses>,
) -> Option<usize> {
    let mut view = None;
    for node in members {
        let binding = &bindings[node];
        let found = &uses[node];
        if !module_formal(binding) {
            continue;
        }
        if !found.wider_entrance
            || found.invocations.is_empty()
            || found.invocations.len() != found.references.len()
            || view
                .replace(binding.signature)
                .is_some_and(|prior| prior != binding.signature)
        {
            return None;
        }
    }
    view
}

/// A union of primary entries can take the full checked argument list
/// when one has the exact view and every other entry takes an exact prefix.
/// A uniformly wider call instead uses the generated forwarding method.
fn direct_entries(
    component: &mut ClosureStorageComponent,
    members: &[P<Node>],
    census: &Census<'_>,
    uses: &HashMap<P<Node>, Uses>,
) -> Option<()> {
    let facts = census.facts;
    let view = facts.closures.get(component.signature)?;
    for node in members {
        let found = &uses[node];
        if found.invocations.is_empty() {
            continue;
        }
        let mut primary = false;
        let mut prefixes = true;
        for origin in &found.origins {
            let site = crate::site::InstanceSpan::authored(origin.start, origin.end);
            let actual = facts.closure_functions.get(&site)?.signature;
            if !census.accepts(&census.bindings[node], actual) {
                return None;
            }
            if actual == component.signature {
                primary = true;
            } else {
                let entry = facts.closures.get(actual)?;
                prefixes &= view
                    .signature
                    .parameters
                    .starts_with(&entry.signature.parameters)
                    && entry.exact_parameters.iter().all(Option::is_some)
                    && view.exact_parameters.starts_with(&entry.exact_parameters);
            }
        }
        if found.origins.is_empty() || primary && !prefixes {
            return None;
        }
        if !primary {
            component.forwards.extend(&found.invocations);
        }
    }
    Some(())
}

fn connect_formal_slots(
    bindings: &HashMap<P<Node>, Binding>,
    uses: &HashMap<P<Node>, Uses>,
    edges: &mut HashMap<P<Node>, HashSet<P<Node>>>,
) -> FormalSlotLinks {
    let mut seen = HashSet::default();
    let mut links = FormalSlotLinks::default();
    let mut joins = Vec::new();
    for (&root, binding) in bindings {
        if seen.contains(&root) || (!module_formal(binding) && uses[&root].formal_slots.is_empty())
        {
            continue;
        }
        let mut pending = vec![root];
        let mut component = Vec::new();
        let mut transfers = Vec::new();
        let mut formal = false;
        let mut valid = true;
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            component.push(node);
            if let Some(neighbours) = edges.get(&node) {
                pending.extend(neighbours.iter().copied());
            }
            let found = &uses[&node];
            let binding = &bindings[&node];
            valid &= found.valid
                && binding.printable.constant
                && (binding.printable.annotation.is_none()
                    || !found.origins.is_empty()
                    || found.formal_alias.is_some());
            formal |= module_formal(binding) && !found.origins.is_empty();
            transfers.extend(found.formal_slots.iter().map(|&target| (node, target)));
        }
        // A direct call is also a storage demand. Keep a single checked
        // destination view for the whole immutable component, regardless
        // of which declaration starts the graph walk.
        if valid
            && formal
            && transfers.is_empty()
            && let Some(view) = direct_view(&component, bindings, uses)
        {
            links
                .direct
                .extend(component.iter().map(|&node| (node, view)));
            links.transported.extend(component);
        } else if valid
            && formal
            && !transfers.is_empty()
            && component.iter().all(|node| {
                !uses[node].direct_observation && bindings[node].signature == binding.signature
            })
            && transfers.iter().all(|(_, target)| uses[target].valid)
        {
            joins.extend(transfers);
            links.transported.extend(component);
        } else {
            links.blocked.extend(component);
        }
    }
    for (source, target) in joins {
        edges.entry(source).or_default().insert(target);
        edges.entry(target).or_default().insert(source);
    }
    links
}

/// A shared signature alone cannot connect a scalar and an array. Require
/// every store to be an actual read in this same immutable local component.
fn attach_arrays(
    component: &mut ClosureStorageComponent,
    members: &[P<Node>],
    census: &Census<'_>,
    uses: &HashMap<P<Node>, Uses>,
) -> bool {
    if component.origins.len() != 1
        || !component.queries.is_empty()
        || !members.iter().all(|&node| {
            let binding = &census.bindings[&node];
            tsrs_ast::is_var_const(node)
                && binding.field.is_none()
                && !binding.printable.null
                && !binding.printable.undefined
                && binding.printable.capture_reads.is_empty()
                && (binding.printable.annotation.is_some() || binding.inferred_exact)
        })
    {
        return false;
    }
    let inputs: HashSet<_> = members
        .iter()
        .flat_map(|node| uses[node].array_inputs.iter().copied())
        .collect();
    let mut indices: Vec<_> = inputs.iter().map(|&(index, _)| index).collect();
    indices.sort_unstable();
    indices.dedup();
    for index in indices {
        let array = &census.stores.arrays[index];
        if array.signature != component.signature
            || array.storage.origins != component.origins
            || !array
                .storage
                .stores
                .iter()
                .all(|store| inputs.contains(&(index, store.value)))
        {
            return false;
        }
        component.arrays.push(array.clone());
    }
    true
}

fn components(
    source: &str,
    census: &Census<'_>,
    uses: &HashMap<P<Node>, Uses>,
) -> Vec<ClosureStorageComponent> {
    let bindings = &census.bindings;
    let mut edges = HashMap::<P<Node>, HashSet<P<Node>>>::default();
    for (&declaration, found) in uses {
        for &other in &found.edges {
            edges.entry(declaration).or_default().insert(other);
            edges.entry(other).or_default().insert(declaration);
        }
    }
    let links = connect_formal_slots(bindings, uses, &mut edges);
    let mut seen = HashSet::default();
    let mut result = Vec::new();
    for (&root, binding) in bindings {
        if seen.contains(&root)
            || binding.printable.annotation.is_none()
                && binding.printable.capture_reads.is_empty()
                && !binding.printable.inferred_holder
                && (!binding.inferred_exact
                    || uses[&root].queries.is_empty() && uses[&root].writes.len() < 2)
        {
            continue;
        }
        let mut pending = vec![root];
        let mut component = ClosureStorageComponent {
            arrays: Vec::new(),
            signature: links
                .direct
                .get(&root)
                .copied()
                .unwrap_or(binding.signature),
            forwards: Vec::new(),
            bindings: Vec::new(),
            origins: Vec::new(),
            expressions: Vec::new(),
            assignments: Vec::new(),
            undefined_reads: Vec::new(),
            queries: Vec::new(),
            ordered: None,
        };
        let mut valid = true;
        let mut origins = HashSet::default();
        let mut expressions = HashSet::default();
        let mut assignments = HashSet::default();
        let mut undefined_reads = HashSet::default();
        let mut members = Vec::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            if let Some(other) = edges.get(&node) {
                pending.extend(other.iter().copied());
            }
            let found = &uses[&node];
            members.push(node);
            let mut printable = bindings[&node].printable.clone();
            valid &= found.valid
                && (!found.direct_observation || links.direct.contains_key(&node))
                && !links.blocked.contains(&node)
                && (bindings[&node].signature == component.signature
                    || links.direct.contains_key(&node)
                        && census
                            .facts
                            .closure_supers
                            .contains(&(bindings[&node].signature, component.signature)));
            printable.uses = found.references.clone();
            valid &= captures::authenticates_reads(&printable);
            let actual_origins = if links.transported.contains(&node) {
                if let Some(alias) = &found.formal_alias {
                    expressions.extend(alias.expressions.iter().copied());
                    &alias.origins
                } else {
                    &found.origins
                }
            } else {
                &found.origins
            };
            printable.origins = actual_origins.iter().copied().collect::<Vec<_>>();
            printable.origins.sort_by_key(|site| (site.start, site.end));
            component.bindings.push(printable);
            origins.extend(actual_origins.iter().copied());
            expressions.extend(found.expressions.iter().copied());
            assignments.extend(found.assignments.iter().copied());
            undefined_reads.extend(found.undefined_reads.iter().copied());
            component.queries.extend(found.queries.iter().cloned());
        }
        if !valid || origins.is_empty() {
            continue;
        }
        if links.direct.contains_key(&root)
            && direct_entries(&mut component, &members, census, uses).is_none()
        {
            continue;
        }
        if !captures::complete_component(&component, &origins, &members, bindings, uses) {
            continue;
        }
        if requires_query_order(&component, origins.len()) {
            let Some(receipt) = ordered::prove(source, &members, bindings, uses) else {
                continue;
            };
            component.ordered = Some(receipt);
        } else if component.queries.is_empty()
            && origins.len() > 1
            && members.iter().any(|member| {
                bindings[member].inferred_exact
                    && !crate::check::method_fields::is_slot(*member)
                    && uses[member].writes.len() > 1
            })
        {
            // Ordered storage is useful without a type query as well, but
            // only an actual inferred multi-origin binding needs a receipt.
            // Unproved order must not manufacture an annotation, or disturb
            // an existing authored component's representation.
            component.ordered =
                ordered::prove(source, &members, bindings, uses).filter(|receipt| {
                    receipt
                        .binding_origins
                        .iter()
                        .any(|binding| binding.materialize)
                });
        }
        if component.queries.is_empty()
            && component.ordered.is_none()
            && !component.bindings.iter().any(|binding| {
                binding.annotation.is_some()
                    || !binding.capture_reads.is_empty()
                    || binding.inferred_holder
            })
        {
            continue;
        }
        component.origins = sorted(origins);
        if members
            .iter()
            .any(|node| !uses[node].array_inputs.is_empty())
            && !attach_arrays(&mut component, &members, census, uses)
        {
            continue;
        }
        if !queries::closed_arguments(&component) {
            continue;
        }
        component
            .bindings
            .sort_by_key(|b| (b.declaration.start, b.declaration.end));
        component.expressions = sorted(expressions);
        component.assignments = assignments.into_iter().collect();
        component
            .assignments
            .sort_by_key(|(statement, expression)| {
                (
                    statement.start,
                    statement.end,
                    expression.start,
                    expression.end,
                )
            });
        component.undefined_reads = sorted(undefined_reads);
        component
            .queries
            .sort_by_key(|query| (query.query.start, query.query.end));
        result.push(component);
    }
    result
}

/// A query observes its actual reaching value; an immutable single-origin
/// query needs no statement-order proof. The same ordered proof also supplies
/// independent inferred storage annotations whenever multiple writes reach it.
fn requires_query_order(component: &ClosureStorageComponent, origins: usize) -> bool {
    !component.queries.is_empty()
        && (origins != 1
            || component.queries.iter().any(|query| {
                component.bindings.iter().any(|binding| {
                    binding.declaration == query.binding
                        && (!binding.constant || binding.null || binding.undefined)
                })
            }))
}
