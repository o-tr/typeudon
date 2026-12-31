//! Closing a checked array storage handoff uses actual allocation and
//! local/signature carriers, not agreement of the declared types alone.
use super::*;
use crate::check::shared_writes::flow::{library::CollectionCall, whole};
use crate::check::value_flow::{ArrayComponent, ArrayLayoutDomain, HeldObjects, Object};

pub(in crate::check) fn checked_component_layout(
    checker: &mut Checker,
    component: &ArrayComponent,
    source: &str,
    checked: &CheckedSource,
    host: &HostRegistry,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
) -> Option<ArrayElementKind> {
    checked_component_layout_in_domain(
        checker,
        component,
        source,
        checked,
        host,
        source_shapes,
        ArrayLayoutDomain {
            records,
            tuple_view: None,
        },
    )
}

pub(super) fn checked_component_layout_in_domain(
    checker: &mut Checker,
    component: &ArrayComponent,
    source: &str,
    checked: &CheckedSource,
    host: &HostRegistry,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    domain: ArrayLayoutDomain<'_>,
) -> Option<ArrayElementKind> {
    let records = domain.records;
    component.array_layout(
        checker,
        |_, literal| {
            let site = crate::site::Site::of_tsrs_expr(source, literal)?;
            checked.arrays.array_types.get(&site).copied()
        },
        |_, binding| {
            let name = binding.value_declaration()?.name()?;
            let site = crate::site::Site::of_tsrs_ident(source, name)?;
            checked.locals.local_types.get(&site).copied()
        },
        |_, literal| {
            let site = crate::site::Site::of_tsrs_expr(source, literal)?;
            checked
                .object_facts
                .record_literals
                .get(&site)
                .copied()
                .map(ValueType::object)
        },
        domain,
        |checker, ty, position| {
            stored_type(
                checker,
                ty,
                position,
                host.core.udon_int,
                host.core.array_targets,
                source_shapes,
                records,
            )
            .ok()
        },
    )
}

/// A result layout cannot become a checked host-call fact until the
/// actual returned arrays and their element origins have been established.
pub(in crate::check) struct Pending {
    call: P<Node>,
    site: crate::site::Site<crate::site::MemberName>,
    fact: ArrayCallback,
    shape: ShapeId,
}

impl Pending {
    pub(super) fn of(
        call: P<Node>,
        site: crate::site::Site<crate::site::MemberName>,
        fact: ArrayCallback,
    ) -> Option<Self> {
        if fact.method != ArrayCallbackMethod::FlatMap {
            return None;
        }
        let PayloadKind::Array(ArrayElementKind::Object(shape)) = fact.result?.payload? else {
            return None;
        };
        Some(Self {
            call,
            site,
            fact,
            shape,
        })
    }
}

/// A fresh callback result with no payload can instead use the authenticated
/// carrier of a wider checked destination. Select that carrier once from actual
/// callback allocation origins, not from the spelling of a local alias.
pub(super) fn select_payloadless_callback_layouts(registration: &mut Registration<'_>) {
    let source = registration.input.text;
    let checker = &mut *registration.checker;
    let nodes = &registration.input.nodes;
    let checked = &mut *registration.checked;
    let payloadless = |fact: &ArrayCallback| {
        fact.method == ArrayCallbackMethod::Filter
            && fact.result == Some(ValueType::array(ArrayElementKind::NullOnly))
            && matches!(fact.array.payload, Some(PayloadKind::Array(kind)) if kind.null_holes() || kind.null_payload())
            && fact.array != ValueType::array(ArrayElementKind::NullOnly)
    };
    if !checked
        .host_calls
        .array_callback_calls
        .values()
        .any(payloadless)
    {
        return;
    }
    let mut candidates = HashMap::default();
    let mut direct = HashMap::default();
    for &node in registration.input.registered_nodes.iter() {
        if node.kind() != Kind::CallExpression {
            continue;
        }
        let Some(member) = node
            .expression()
            .and_then(|callee| MemberAccess::checked(callee, checker))
        else {
            continue;
        };
        let Some(site) = crate::site::Site::of_tsrs(source, member.name()) else {
            continue;
        };
        let Some(fact) = checked.host_calls.array_callback_calls.get(&site) else {
            continue;
        };
        if payloadless(fact) {
            candidates.insert(node, (site, fact.array));
            let outer = wrappers::outer(node, wrappers::PARENTHESES);
            if let value_flow::Sink::Initializes(declaration) = value_flow::sink(outer) {
                direct.insert(declaration, node);
            }
        }
    }
    if candidates.is_empty() {
        return;
    }
    let mut objects = HeldObjects::with_behaviour_storage(
        checker,
        nodes,
        source,
        &checked.object_facts,
        &registration.input.fields,
        &checked.project_calls,
    );
    let mut locals = Vec::new();
    let mut selected = HashSet::default();
    let mut incompatible = HashSet::default();
    for &node in registration.input.registered_nodes.iter() {
        if node.kind() != Kind::VariableDeclaration {
            continue;
        }
        let Some(initializer) = node.initializer() else {
            continue;
        };
        let Some(site) = node
            .name()
            .and_then(|name| crate::site::Site::of_tsrs_ident(source, name))
        else {
            continue;
        };
        let Some(&local) = checked.locals.local_types.get(&site) else {
            continue;
        };
        if !matches!(local.payload, Some(PayloadKind::Array(_))) {
            continue;
        }
        // The immediate checked allocation already has its exact receipt.
        // Copies use the same backward allocation authority as other holders.
        let call = if let Some(&call) = direct.get(&node) {
            call
        } else {
            let Some(origins) = objects.of(checker, nodes, initializer) else {
                continue;
            };
            if origins.len() != 1 {
                continue;
            }
            let Some(Object::CallbackArray(call)) = origins.into_iter().next() else {
                continue;
            };
            call
        };
        let Some(&(_, carrier)) = candidates.get(&call) else {
            continue;
        };
        if local == carrier {
            selected.insert(call);
        } else if local == ValueType::array(ArrayElementKind::NullOnly)
            && tsrs_ast::is_var_const(node)
        {
            locals.push((site, call));
        } else {
            incompatible.insert(call);
        }
    }
    selected.retain(|call| !incompatible.contains(call));
    for call in &selected {
        let (site, carrier) = candidates[call];
        if let Some(fact) = checked.host_calls.array_callback_calls.get_mut(&site) {
            fact.result = Some(carrier);
        }
    }
    for (site, call) in locals {
        if selected.contains(&call) {
            checked.locals.local_types.insert(site, candidates[&call].1);
        }
    }
}

pub(super) fn check_callback_returns(registration: &mut Registration<'_>) {
    let candidates = std::mem::take(&mut registration.pending_array_storage);
    if candidates.is_empty() {
        return;
    }
    let source = registration.input.text;
    let checker = &mut *registration.checker;
    let nodes = &registration.input.nodes;
    let mut objects = HeldObjects::with_behaviour_storage(
        checker,
        nodes,
        source,
        &registration.checked.object_facts,
        &registration.input.fields,
        &registration.checked.project_calls,
    );
    let mut names = whole::Names::default();
    for Pending {
        call,
        site,
        fact,
        shape,
    } in candidates
    {
        if prove_returns(
            checker,
            nodes,
            source,
            registration.checked,
            registration.host,
            registration.project,
            &mut objects,
            &mut names,
            call,
            shape,
        )
        .is_some()
        {
            registration
                .checked
                .host_calls
                .array_callback_calls
                .insert(site, fact);
        } else {
            registration.metadata_error.get_or_insert_with(|| crate::files::at_node(
                typeudon_hir::Unsupported::reject(
                    "a flattened callback object array requires closed return storage and exact element origins",
                ), call,
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_returns(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    checked: &CheckedSource,
    host: &HostRegistry,
    project: &ProjectTypes,
    objects: &mut HeldObjects,
    names: &mut whole::Names,
    call: P<Node>,
    shape: ShapeId,
) -> Option<()> {
    let found = CollectionCall::of(checker, call)?;
    let callback = whole::ordinary_element_callback(checker, nodes, names, &found)?;
    let body = callback.body()?;
    let mut returns = Vec::new();
    if body.kind() == Kind::Block {
        super::super::element_types::collect_return_expressions(body, &mut returns);
    } else {
        returns.push(body);
    }
    if returns.is_empty() {
        return None;
    }
    for returned in returns {
        let (component, elements) =
            objects.array_component_with_elements(checker, nodes, returned)?;
        if !component.within_execution(callback) {
            return None;
        }
        let layout = checked_component_layout(
            checker,
            &component,
            source,
            checked,
            host,
            &project.source_shapes,
            &project.records,
        )?;
        if layout != ArrayElementKind::Object(shape) {
            return None;
        }
        for element in elements {
            let actual = match element {
                Object::Literal(literal) => {
                    let site = crate::site::Site::of_tsrs_expr(source, literal)?;
                    *checked.object_facts.record_literals.get(&site)?
                }
                Object::Instance(class) => {
                    project
                        .source_shapes
                        .iter()
                        .find(|(owner, _, _)| *owner == class)?
                        .2
                }
                _ => return None,
            };
            if actual != shape {
                return None;
            }
        }
    }
    Some(())
}
