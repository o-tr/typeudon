//! Which ordinary nominal instance families may need an owner-bound transport.
//! The class declaration and its actual construction census belong to the same
//! source authority as ordinary class views. A candidate is not an ABI admission.
use super::{SourceOffset, constructions::Constructions, inheritance, nominal_behaviours::Facts};
use super::{
    element_types,
    registration::SymbolAt as _,
    value_flow::{self, Sink},
};
use crate::files::GlobalPosition as _;
use tsrs_ast::{Kind, ModifierFlags, Node};
use tsrs_checker::{Checker, Type};
use tsrs_core::P;
use typeudon_hir::{BehaviourClassOrigin, HashMap, ShapeId, ViewId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Role {
    /// The local program constructs the actual concrete allocations.
    Owner(Vec<ShapeId>),
    /// The entry receives an allocation from another owner; it constructs none of this family.
    Remote,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    pub original: BehaviourClassOrigin,
    pub base: ShapeId,
    pub role: Role,
    /// The exact checked public members that this contract transports.
    pub members: HashMap<String, typeudon_hir::BehaviourMemberOrigin>,
}

fn encoded(origin: &BehaviourClassOrigin) -> String {
    use sha2::{Digest, Sha256};
    let mut digest = Sha256::new();
    digest.update((origin.prefix.len() as u64).to_le_bytes());
    digest.update(origin.prefix.as_bytes());
    digest.update(origin.declaration_start.to_le_bytes());
    digest.update(origin.revision);
    format!("{:x}", digest.finalize())
}
impl Contract {
    /// Distinct from a source interface identity: the first '&' is not legal in
    /// a project identity, and is encoded by the existing transport naming rule.
    pub fn segment_identity(&self) -> String {
        format!("&ownerref:{}", encoded(&self.original))
    }
    pub fn method_identity(member: &typeudon_hir::BehaviourMemberOrigin) -> String {
        format!("{}_{}", encoded(&member.class), member.key_start)
    }
}

pub(super) fn selected_member_origin(
    checker: &mut Checker,
    property: P<tsrs_ast::Symbol>,
    source: &str,
    facts: &Facts,
) -> Option<typeudon_hir::BehaviourMemberOrigin> {
    let [declaration] = property.declarations() else {
        return None;
    };
    if !public_method(*declaration) {
        return None;
    }
    let owner = declaration.parent()?;
    let site = facts.original_sites.get(&class_site(source, owner)?)?;
    let symbol = checker.get_symbol_at_location_exported(declaration.name()?)?;
    if symbol.declarations() != [*declaration] {
        return None;
    }
    let mut candidates = site
        .members
        .iter()
        .filter(|member| !member.is_static && member.name == property.name());
    let member = candidates.next()?;
    candidates.next().is_none().then(|| member.clone())
}

fn class_site(source: &str, class: P<Node>) -> Option<SourceOffset> {
    let start = class.name()?.global_pos()?;
    Some(SourceOffset(crate::site::checker_offset(
        tsrs_scanner::skip_trivia(source, start),
    )))
}

pub(super) fn public_method(node: P<Node>) -> bool {
    (tsrs_ast::is_method_declaration(node) || tsrs_ast::is_method_signature_declaration(node))
        && !node
            .modifier_flags()
            .intersects(ModifierFlags::Private | ModifierFlags::Protected | ModifierFlags::Static)
        && node.type_parameters().is_empty()
        && node.question_token().is_none()
}

#[derive(Default)]
struct Boundary {
    incoming: bool,
    outgoing: bool,
}

pub(super) fn prepared_views(
    checker: &mut Checker,
    input: &super::source::SourceInventory,
    classes: &[(P<Node>, P<Type>, ShapeId)],
    host: &super::host_registry::HostRegistry,
    checked: &mut super::CheckedSource,
    mut viewed: Vec<P<Node>>,
    root: bool,
) -> anyhow::Result<Vec<P<Node>>> {
    if root {
        checked.object_facts.owner_reference_views = collect(
            checker,
            &input.source_nodes,
            classes,
            input.text,
            host,
            checked,
        )?;
        for (node, _, shape) in classes {
            if checked
                .object_facts
                .owner_reference_views
                .contains_key(&ViewId(shape.0))
                && !viewed.contains(node)
            {
                viewed.push(*node);
            }
        }
    }
    Ok(viewed)
}

/// The candidates arise only at an actual selected Behaviour receiver or an entry method
/// declaration carrying a plain class instance, not from a name or record shape.
/// A class family with any local construction and an incoming role is mixed and
/// has no single representation here. Unknown constructions also prove none.
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    classes: &[(P<Node>, P<Type>, ShapeId)],
    source: &str,
    host: &super::host_registry::HostRegistry,
    checked: &super::CheckedSource,
) -> anyhow::Result<HashMap<ViewId, Contract>> {
    let facts = &checked.nominal_behaviours;
    // The selected parameter can live outside the linked file. Only its checked
    // declaration participates, never the imported method body or its stores.
    if classes.is_empty() {
        return Ok(HashMap::default());
    }
    let selected = if host.native.behaviour_handles.is_empty() {
        Default::default()
    } else {
        selected_behaviour_parameters(checker, nodes, host, checked)
    };
    let mut boundaries: HashMap<P<Node>, Boundary> = HashMap::default();
    let imported = selected.iter().filter(|&&p| super::in_original_module(p));
    for &parameter in nodes.iter().chain(imported) {
        if parameter.kind() != Kind::Parameter {
            continue;
        }
        let Some(method) = parameter.parent().filter(|method| public_method(*method)) else {
            continue;
        };
        let incoming = !super::in_original_module(method)
            && method
                .parent()
                .and_then(|owner| class_site(source, owner))
                .and_then(|site| facts.original_sites.get(&site))
                .is_some_and(|site| site.behaviour && site.entry)
            && method
                .name()
                .and_then(|name| checker.symbol_at(name))
                .is_some_and(|symbol| symbol.declarations() == [method]);
        let Some(annotation) = parameter.type_node() else {
            continue;
        };
        let ty = checker.get_type_at_location(annotation);
        let present = checker.get_non_nullable_type(ty);
        let present = host.native.storage_types.local(checker, present);
        let Some((class, _, _)) = classes.iter().find(|(_, own, _)| *own == present) else {
            continue;
        };
        let Some(_original) = class_site(source, *class)
            .and_then(|site| facts.original_sites.get(&site))
            .filter(|site| !site.behaviour)
        else {
            continue;
        };
        // Only the same complete ordinary class chain that the common class
        // view can represent is eligible. An erased or generic carrier may
        // have original class identity without a runtime member view.
        let Some(chain) = super::views::class_chain(checker, *class) else {
            continue;
        };
        // A value-only record is still governed by the existing copy ABI. A
        // class's original instance method is what creates a receiver identity requirement.
        if !chain.iter().any(|owner| {
            owner
                .as_class_declaration()
                .members()
                .nodes()
                .iter()
                .any(|&member| public_method(member))
        }) {
            continue;
        }
        if !incoming && !selected.contains(&parameter) {
            continue;
        }
        let boundary = boundaries.entry(*class).or_default();
        if incoming {
            boundary.incoming = true;
        } else {
            boundary.outgoing = true;
        }
    }
    if boundaries.is_empty() {
        return Ok(HashMap::default());
    }
    let constructions = Constructions::collect(checker, nodes);
    if !constructions.complete {
        return Ok(HashMap::default());
    }
    let mut contracts = HashMap::default();
    let mut remote_families = typeudon_hir::HashSet::default();
    for (base, ty, shape) in classes {
        let Some(boundary) = boundaries.get(base) else {
            continue;
        };
        let mut concrete = Vec::new();
        for (class, ty, child) in classes {
            if inheritance::takes_members_of(checker, *class, *base)
                && constructions
                    .sites(*class)
                    .iter()
                    .any(|site| checker.get_type_at_location(*site) == *ty)
            {
                concrete.push(*child);
            }
        }
        concrete.sort_unstable_by_key(|shape| shape.0);
        concrete.dedup();
        let role = if boundary.incoming && concrete.is_empty() {
            Role::Remote
        } else if boundary.outgoing && !boundary.incoming && !concrete.is_empty() {
            Role::Owner(concrete)
        } else {
            continue;
        };
        let Some(site) = class_site(source, *base).and_then(|site| facts.original_sites.get(&site))
        else {
            continue;
        };
        let Some(members) = transported_members(checker, *base, *ty, source, facts) else {
            continue;
        };
        if matches!(role, Role::Remote) {
            remote_families.insert(*ty);
        }
        contracts.insert(
            ViewId(shape.0),
            Contract {
                original: site.origin.clone(),
                base: *shape,
                role,
                members,
            },
        );
    }
    if !remote_families.is_empty() {
        let unproved = unproved_remote_uses(
            checker,
            nodes,
            &remote_families,
            source,
            facts,
            &host.native.storage_types,
        );
        // An unproved candidate is not a program-wide error. The existing export
        // planner omits a method whose signature cannot be carried; an unrelated
        // entry still compiles, and no incompatible owner-reference ABI is published.
        for (_, ty, shape) in classes {
            if unproved.contains(ty) {
                contracts.remove(&ViewId(shape.0));
            }
        }
    }
    Ok(contracts)
}

/// The ordinary class view names the exact public surface. An owner-reference
/// contract transports each of its members as one ordinary instance method,
/// never a property, a held function or an optional/rest method.
fn transported_members(
    checker: &mut Checker,
    class: P<Node>,
    ty: P<Type>,
    source: &str,
    facts: &Facts,
) -> Option<HashMap<String, typeudon_hir::BehaviourMemberOrigin>> {
    let properties = super::views::interface_properties(checker, class, ty);
    properties
        .into_iter()
        .map(|property| {
            let original = selected_member_origin(checker, property, source, facts)?;
            let [declaration] = property.declarations() else {
                return None;
            };
            (!declaration.parameters().iter().any(|parameter| {
                parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_some()
            }))
            .then_some((property.name().to_owned(), original))
        })
        .collect()
}

fn selected_behaviour_parameters(
    checker: &mut Checker,
    nodes: &[P<Node>],
    host: &super::host_registry::HostRegistry,
    checked: &super::CheckedSource,
) -> typeudon_hir::HashSet<P<Node>> {
    nodes
        .iter()
        .copied()
        .filter(|node| tsrs_ast::is_call_expression(*node))
        .filter_map(|call| {
            let callee = call.as_call_expression().expression();
            let member = super::registration::MemberAccess::checked(callee, checker)?;
            let receiver =
                member.receiver_type(checker, super::registration::in_optional_chain(callee));
            let signature = checker.get_resolved_signature_exported(call);
            let binding = host
                .native
                .behaviour_invocation(checker, checked, call, receiver, &member, signature)?;
            // Only the selected call's session-local storage types are
            // needed here. A projected method is not an owner identity.
            (!binding.retained
                && !binding.overloaded
                && (binding.held.interface || binding.layout.is_some()))
            .then_some(signature)
        })
        .flat_map(|signature| {
            signature
                .parameters()
                .iter()
                .filter_map(|p| p.value_declaration())
        })
        .collect()
}

/// A received allocation is opaque to the receiving program. Follow the shared
/// source sink census; only operations preserving that identity may consume it.
fn unproved_remote_uses(
    checker: &mut Checker,
    nodes: &[P<Node>],
    families: &typeudon_hir::HashSet<P<Type>>,
    source: &str,
    facts: &Facts,
    storage: &super::host_registry::StorageTypes,
) -> typeudon_hir::HashSet<P<Type>> {
    let mut unproved = typeudon_hir::HashSet::default();
    for &node in nodes {
        let Some(parent) = node.parent() else {
            continue;
        };
        let shorthand =
            tsrs_ast::is_shorthand_property_assignment(parent) && parent.name() == Some(node);
        let actual = if shorthand {
            let Some(symbol) = super::registration::use_symbol(checker, node) else {
                continue;
            };
            element_types::symbol_type(checker, symbol)
        } else {
            if !tsrs_ast::is_expression_node(node)
                || !tsrs_ast::is_in_expression_context(node)
                || (tsrs_ast::is_property_access_expression(parent) && parent.name() == Some(node))
                || tsrs_ast::is_declaration_name(node)
                || tsrs_ast::is_part_of_type_node(node)
                || tsrs_ast::is_write_access(node)
            {
                continue;
            }
            checker.get_type_at_location(node)
        };
        let family = checker.get_non_nullable_type(actual);
        if !families.contains(&family) || unproved.contains(&family) {
            continue;
        }
        if !remote_origin(checker, node, family, source, facts) {
            unproved.insert(family);
            continue;
        }
        let allowed = match value_flow::sink(node) {
            Sink::Through(parent) => same_family(checker, parent, family),
            Sink::Assigned { target, .. } => storage_type(checker, target, family, source, facts),
            Sink::Initializes(declaration) => declaration
                .name()
                .is_some_and(|name| storage_type(checker, name, family, source, facts)),
            Sink::Member(access) | Sink::Element(access) => {
                matches!(value_flow::sink(value_flow::unwrapped(access)), Sink::Callee(call)
                if selected_call(checker, call, source, facts))
            }
            Sink::Compared => node.parent().is_some_and(|parent| {
                let parts = parent.as_binary_expression();
                let other = if parts.left() == node {
                    parts.right()
                } else {
                    parts.left()
                };
                let actual = checker.get_type_at_location(other);
                checker.get_non_nullable_type(actual) == family
                    || actual.flags().intersects(
                        tsrs_checker::TypeFlags::Null | tsrs_checker::TypeFlags::Undefined,
                    )
            }),
            Sink::Argument(call) => argument_family(checker, call, node, family, storage),
            Sink::Returned(Some(function)) => {
                let signature = checker.get_signature_from_declaration_exported(function);
                let result = checker.get_return_type_of_signature_exported(signature);
                checker.get_non_nullable_type(result) == family
            }
            Sink::Unused => value_flow::unused_preserves_opaque_reference(node),
            Sink::Default(_)
            | Sink::Callee(_)
            | Sink::Thrown
            | Sink::Tag(_)
            | Sink::Returned(None)
            | Sink::ArrayElement(_)
            | Sink::Property { .. }
            | Sink::Spread(_)
            | Sink::ObjectSpread(_)
            | Sink::Iterated(_)
            | Sink::Awaited(_)
            | Sink::Yielded { .. }
            | Sink::Declares(_)
            | Sink::Unknown(_) => false,
        };
        if !allowed {
            unproved.insert(family);
        }
    }
    unproved
}
fn same_family(checker: &mut Checker, node: P<Node>, family: P<Type>) -> bool {
    let ty = checker.get_type_at_location(node);
    checker.get_non_nullable_type(ty) == family
}
fn remote_origin(
    checker: &mut Checker,
    node: P<Node>,
    family: P<Type>,
    source: &str,
    facts: &Facts,
) -> bool {
    use value_flow::Origin;
    let mut fits = |node| {
        let ty = checker.get_type_at_location(node);
        checker.get_non_nullable_type(ty) == family
            || ty
                .flags()
                .intersects(tsrs_checker::TypeFlags::Null | tsrs_checker::TypeFlags::Undefined)
    };
    match value_flow::origin(node) {
        Origin::Wraps(inner) => fits(inner),
        Origin::Either(left, right) => fits(left) && fits(right),
        Origin::Stored => fits(node.as_binary_expression().right()),
        Origin::Held => {
            if tsrs_ast::is_identifier(node) || tsrs_ast::is_property_access_expression(node) {
                storage_type(checker, node, family, source, facts)
            } else if tsrs_ast::is_call_expression(node) {
                let signature = checker.get_resolved_signature_exported(node);
                signature.declaration().is_some_and(|declaration| {
                    !super::in_original_module(declaration) && declaration.body().is_some()
                })
            } else {
                false
            }
        }
        Origin::Each | Origin::Literal | Origin::Primitive => false,
    }
}
fn storage_type(
    checker: &mut Checker,
    node: P<Node>,
    family: P<Type>,
    source: &str,
    facts: &Facts,
) -> bool {
    let name = if tsrs_ast::is_property_access_expression(node) {
        let parts = node.as_property_access_expression();
        let receiver = parts.expression();
        let super::this_binding::This::Instance { class, .. } =
            super::this_binding::this_at(receiver)
        else {
            return false;
        };
        if receiver.kind() != Kind::ThisKeyword
            || !class_site(source, class)
                .and_then(|site| facts.original_sites.get(&site))
                .is_some_and(|site| site.entry)
        {
            return false;
        }
        parts.name()
    } else {
        node
    };
    let Some(symbol) = super::registration::use_symbol(checker, name) else {
        return false;
    };
    let [declaration] = symbol.declarations() else {
        return false;
    };
    if !(tsrs_ast::is_variable_declaration(*declaration)
        || tsrs_ast::is_parameter_declaration(*declaration)
        || tsrs_ast::is_property_declaration(*declaration)
            && declaration
                .parent()
                .and_then(|class| class_site(source, class))
                .and_then(|site| facts.original_sites.get(&site))
                .is_some_and(|site| site.entry))
    {
        return false;
    }
    let ty = element_types::symbol_type(checker, symbol);
    checker.get_non_nullable_type(ty) == family
}
fn selected_call(checker: &mut Checker, call: P<Node>, source: &str, facts: &Facts) -> bool {
    let Some(declaration) = checker.get_resolved_signature_exported(call).declaration() else {
        return false;
    };
    let Some(name) = declaration.name() else {
        return false;
    };
    let Some(symbol) = checker.symbol_at(name) else {
        return false;
    };
    selected_member_origin(checker, symbol, source, facts).is_some()
}
fn argument_family(
    checker: &mut Checker,
    call: P<Node>,
    node: P<Node>,
    family: P<Type>,
    storage: &super::host_registry::StorageTypes,
) -> bool {
    if call.kind() != Kind::CallExpression {
        return false;
    }
    let Some(index) = call
        .as_call_expression()
        .arguments()
        .nodes()
        .iter()
        .position(|&part| part == node)
    else {
        return false;
    };
    let signature = checker.get_resolved_signature_exported(call);
    let Some(&parameter) = signature.parameters().get(index) else {
        return false;
    };
    let ty = checker.get_type_of_symbol_exported(parameter);
    let present = checker.get_non_nullable_type(ty);
    storage.local(checker, present) == family
}
