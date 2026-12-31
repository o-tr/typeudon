//! Source-only nominal identity and receiver provenance. Neither answer proves a handle's
//! ABI, storage representation or isolation from the current program's method bodies.
use super::{
    GeneratedNames, host_registry::HostRegistry, inheritance, registration::SymbolAt, this_binding,
};
use crate::{
    files::GlobalPosition as _,
    shared::{OriginalClassDeclaration, TypeIdPrefix},
    site::{Expr, Site},
};
use tsrs_ast::{Kind, Node};
use tsrs_checker::Checker;
use tsrs_core::P;
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Receiver {
    /// The lexical entry receiver, not just a value with its nominal class. Body dispatch
    /// must separately establish that the member executes for the current program.
    Current {
        nominal: Option<TypeIdPrefix>,
        /// The authenticated nominal target of a lexical current value.
        owner: Option<crate::hir::ExternalType>,
    },
    /// A present return from the actual local body, proven to return the
    /// running program rather than another instance of the same class.
    Returned { nominal: Option<TypeIdPrefix> },
    /// A read of storage with a single exact nominal instance type. This is not a proof
    /// of distinct allocation, presence or currently executing body.
    Held {
        nominal: Option<TypeIdPrefix>,
        /// The actual storage declaration's name site in this checker input.
        storage: super::SourceOffset,
        /// Absence in the declared domain, even if a read is currently narrowed.
        null_storage: bool,
        undefined_storage: bool,
        /// Source checker read domains; lowering must separately prove presence.
        null_read: bool,
        undefined_read: bool,
        /// Complete physical current-owner proof shared with body reads.
        current: bool,
    },
}

#[derive(Clone, Debug, Default)]
pub struct Facts {
    /// Exact current declaration sites of both ordinary classes and Behaviour providers.
    pub original_sites: HashMap<super::SourceOffset, OriginalSite>,
    pub declarations: Vec<OriginalClassDeclaration>,
    pub receivers: HashMap<Site<Expr>, Receiver>,
}

#[derive(Clone, Debug)]
pub struct OriginalSite {
    pub origin: typeudon_hir::BehaviourClassOrigin,
    pub behaviour: bool,
    pub entry: bool,
    pub members: Vec<typeudon_hir::BehaviourMemberOrigin>,
}

impl Facts {
    pub fn owner_value(&self, site: Site<Expr>) -> Option<crate::hir::ExternalType> {
        match self.receivers.get(&site)? {
            Receiver::Current { owner, .. } => *owner,
            Receiver::Held { .. } | Receiver::Returned { .. } => None,
        }
    }

    pub fn current_held(&self, site: Site<Expr>) -> bool {
        matches!(
            self.receivers.get(&site),
            Some(Receiver::Held { current: true, .. } | Receiver::Returned { .. })
        )
    }

    /// Transfer the actual authored lexical owner to the generated immutable
    /// closure storage and its forwarding read. No new owner is inferred from
    /// a generated name, class spelling, or nominal target alone.
    pub fn transport_capture(
        &mut self,
        source: Site<Expr>,
        creation: Site<Expr>,
        read: Site<Expr>,
        field: super::SourceOffset,
    ) -> Option<()> {
        let Receiver::Current {
            nominal,
            owner: Some(owner),
        } = self.receivers.get(&source)?.clone()
        else {
            return None;
        };
        self.receivers.insert(
            creation,
            Receiver::Current {
                nominal: nominal.clone(),
                owner: Some(owner),
            },
        );
        self.receivers.insert(
            read,
            Receiver::Held {
                nominal,
                storage: field,
                null_storage: false,
                undefined_storage: false,
                null_read: false,
                undefined_read: false,
                current: true,
            },
        );
        Some(())
    }

    /// The entry is a member of this nominal class precisely when the original checker
    /// proved that ancestry and its public type-id prefix is exported.
    pub fn entry_as(&self, entry: &TypeIdPrefix, target: &TypeIdPrefix) -> bool {
        self.declarations
            .iter()
            .any(|decl| &decl.prefix == entry && decl.published_as.contains(target))
    }
}

/// The lexical instance whose receiver actually evaluates this or super. A
/// storage alias is not a lexical receiver even when its type names that class.
pub fn lexical_instance(receiver: P<Node>) -> Option<P<Node>> {
    let receiver = tsrs_ast::skip_parentheses(receiver);
    if receiver.kind() != Kind::ThisKeyword && receiver.kind() != Kind::SuperKeyword {
        return None;
    }
    let this_binding::This::Instance { class, .. } = this_binding::this_at(receiver) else {
        return None;
    };
    Some(class)
}

/// A public instance method of a written behaviour class whose body is one
/// plain synchronous function. This is source shape only, not export or
/// return-layout authority.
pub fn public_instance_method(checker: &mut Checker, method: P<Node>) -> bool {
    method.kind() == Kind::MethodDeclaration
        && !method.modifier_flags().intersects(
            tsrs_ast::ModifierFlags::Private
                | tsrs_ast::ModifierFlags::Protected
                | tsrs_ast::ModifierFlags::Static
                | tsrs_ast::ModifierFlags::Async
                | tsrs_ast::ModifierFlags::Abstract
                | tsrs_ast::ModifierFlags::Ambient,
        )
        && method.decorators().is_empty()
        && method.type_parameters().is_empty()
        && method.question_token().is_none()
        && method.body().is_some()
        && !super::value_flow::is_generator(method)
        && method.parent().is_some_and(|class| {
            class.kind() == Kind::ClassDeclaration
                && class.type_parameters().is_empty()
                && body_class(checker, class)
        })
}

/// A local written class which inherits the authenticated injected behaviour
/// base. Reuse the declaration ancestry, never the authored class spelling.
pub(super) fn body_class(checker: &mut Checker, class: P<Node>) -> bool {
    inheritance::chain(checker, class).iter().any(|&base| {
        super::host_registry::is_behaviour_base(base)
            && base
                .name()
                .and_then(|name| checker.symbol_at(name))
                .is_some_and(|symbol| symbol.declarations() == [base])
    })
}

pub(super) fn top_level(node: P<Node>) -> bool {
    node.parent()
        .is_some_and(|parent| parent.kind() == Kind::SourceFile)
}

/// The root is selected by the existing compiler entry selection, not by a
/// nominal type's spelling. The same unique actual declaration can supply a
/// local owner even without a package's public type-id prefix.
pub fn selected_entry(
    checker: &mut Checker,
    nodes: &[P<Node>],
    host: &HostRegistry,
    generated: &GeneratedNames,
) -> Option<(P<tsrs_ast::Symbol>, P<Node>)> {
    let entry = generated.entry_behaviour.as_deref();
    if entry.is_none() && !generated.whole_program {
        return None;
    }
    // In-memory compilation uses the same unique authenticated class
    // selection as the frontend's entry selection. It has no file name.
    let mut selected = None;
    for &node in nodes {
        if !top_level(node)
            || node.kind() != Kind::ClassDeclaration
            || !node
                .name()
                .is_some_and(|name| entry.is_none_or(|entry| name.text() == entry))
            || !body_class(checker, node)
            || !host.host.written_behaviour(checker, node).decorated
        {
            continue;
        }
        let symbol = checker.symbol_at(node.name()?)?;
        if symbol.declarations() != [node] || selected.replace((symbol, node)).is_some() {
            return None;
        }
    }
    selected
}

/// The checked public behaviour method invoked by a lexical `this` call.
pub fn resolved_public_method_call(checker: &mut Checker, call: P<Node>) -> Option<P<Node>> {
    if call.kind() != Kind::CallExpression {
        return None;
    }
    let callee = tsrs_ast::skip_parentheses(call.expression()?);
    if callee.kind() != Kind::PropertyAccessExpression {
        return None;
    }
    let receiver = callee.as_property_access_expression().expression();
    let class = lexical_instance(receiver)?;
    let declaration = checker
        .get_resolved_signature_exported(call)
        .declaration()?;
    (declaration.parent() == Some(class) && public_instance_method(checker, declaration))
        .then_some(declaration)
}

#[derive(Clone, Copy)]
struct Binding<'a> {
    node: P<Node>,
    original: Option<&'a OriginalClassDeclaration>,
}

impl Binding<'_> {
    fn nominal(self) -> Option<TypeIdPrefix> {
        self.original.map(|origin| origin.prefix.clone())
    }

    fn native(self, host: &HostRegistry) -> bool {
        self.node
            .name()
            .is_some_and(|name| host.native.behaviour_classes.contains_key(name.text()))
    }
}

fn entry_target(facts: &Facts, entry: Binding<'_>, target: Binding<'_>) -> bool {
    entry.node == target.node
        || entry
            .original
            .zip(target.original)
            .is_some_and(|(entry, target)| facts.entry_as(&entry.prefix, &target.prefix))
}

/// The native registry uses the same unique checked original declaration binding
/// as the ordinary allocation and Behaviour provider facts.
#[derive(Default)]
pub struct RetainedHandleClasses {
    pub written: HashSet<P<Node>>,
    pub handles: HashSet<P<Node>>,
}

pub(super) fn retained_handle_classes(
    checker: &mut Checker,
    nodes: &[P<Node>],
    host: &HostRegistry,
    generated: &GeneratedNames,
) -> RetainedHandleClasses {
    let mut facts = RetainedHandleClasses::default();
    // Only actual retained written bases or a lexical current value kept by
    // a declaration/result need a native representation. Keep the old direct
    // argument-only erasure until a materialized value actually needs it.
    let written_handle = generated.original_classes.iter().any(|origin| {
        !origin.projected && generated.behaviour_handles.contains(&origin.linked_name)
    });
    let candidates: Vec<_> = if generated.entry_behaviour.is_some() || generated.whole_program {
        nodes
            .iter()
            .copied()
            .filter(|&node| {
                node.kind() == Kind::ThisKeyword
                    && (materialized_sink(checker, node) || captured_owner(checker, node))
                    && ready_current_value(node)
            })
            .collect()
    } else {
        Vec::new()
    };
    if !written_handle && candidates.is_empty() {
        return facts;
    }
    for (_, node, origin) in
        bind_original_classes(checker, nodes, &generated.original_classes, host)
    {
        if origin.projected
            || node.kind() != Kind::ClassDeclaration
            || !body_class(checker, node)
            || generated
                .behaviour_classes
                .get(&origin.linked_name)
                .and_then(|written| crate::behaviour_names::authenticated_class(written, origin))
                .is_none()
        {
            continue;
        }
        facts.written.insert(node);
        if generated.behaviour_handles.contains(&origin.linked_name) {
            facts.handles.insert(node);
        }
    }
    if !candidates.is_empty()
        && let Some((symbol, node)) = selected_entry(checker, nodes, host, generated)
        && candidates.iter().any(|&candidate| {
            lexical_instance(candidate)
                .is_some_and(|owner| inheritance::is_or_extends(checker, node, owner))
                && current_value_target(checker, candidate)
                    == Some(checker.get_declared_type_of_symbol_exported(symbol))
        })
    {
        facts.written.insert(node);
        facts.handles.insert(node);
    }
    facts
}

/// This value actually reaches ordinary storage or a result. A direct call
/// argument alone does not introduce a new first-class receiver domain.
fn captured_owner(checker: &mut Checker, node: P<Node>) -> bool {
    super::registration::closure_views::captured_owner_at(checker, node)
}

fn materialized_sink(checker: &mut Checker, mut node: P<Node>) -> bool {
    use super::value_flow::Sink;
    loop {
        match super::value_flow::sink(node) {
            Sink::Through(parent) => node = parent,
            // An erased own-type parameter is not ordinary storage simply
            // because its source assignment mentions this. Only a checked
            // retained local or field can demand the physical owner carrier.
            Sink::Assigned { target, .. } => {
                return storage_binding(checker, target)
                    .is_some_and(|declaration| !tsrs_ast::is_parameter_declaration(declaration));
            }
            Sink::Initializes(declaration) => {
                return storage_node(declaration)
                    && !tsrs_ast::is_parameter_declaration(declaration);
            }
            Sink::Returned(_) => return true,
            _ => return false,
        }
    }
}

fn current_value_target(checker: &mut Checker, node: P<Node>) -> Option<P<tsrs_checker::Type>> {
    let ty = checker
        .get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)
        .or_else(|| {
            (materialized_sink(checker, node) || captured_owner(checker, node))
                .then(|| checker.type_at(node))
        })?;
    let [present] = super::nullability::beside_nullish(ty)[..] else {
        return None;
    };
    Some(super::types::without_polymorphic_this(checker, present))
}

/// Authenticate storage independently of its declared instance type. No accessor or
/// arbitrary expression is a storage declaration merely because it has that type.
fn storage_node(node: P<Node>) -> bool {
    tsrs_ast::is_variable_declaration(node)
        || tsrs_ast::is_parameter_declaration(node)
        || tsrs_ast::is_property_declaration(node)
        || tsrs_ast::is_property_signature_declaration(node)
}

fn storage_declaration(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    if !tsrs_ast::is_expression_node(node)
        || tsrs_ast::is_part_of_type_node(node)
        || tsrs_ast::is_write_access(node)
    {
        return None;
    }
    storage_binding(checker, node)
}

/// The selected declaration is common to actual reads and write targets.
fn storage_binding(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    let symbol = if tsrs_ast::is_identifier(node) {
        super::registration::use_symbol(checker, node)?
    } else if tsrs_ast::is_property_access_expression(node) {
        super::called_body::declared_symbol(checker, node)?
    } else {
        return None;
    };
    let [declaration] = symbol.declarations() else {
        return None;
    };
    storage_node(*declaration).then_some(*declaration)
}

/// Bind original class homes once to the unique current declaration. This is
/// the same source identity for plain allocations and Behaviour providers.
pub(super) fn bind_original_classes<'a>(
    checker: &mut Checker,
    nodes: &[P<Node>],
    originals: &'a [OriginalClassDeclaration],
    host: &HostRegistry,
) -> Vec<(P<tsrs_ast::Symbol>, P<Node>, &'a OriginalClassDeclaration)> {
    let mut current = HashMap::default();
    for &node in nodes {
        if top_level(node)
            && tsrs_ast::is_class_or_interface_like(node)
            && let Some(name) = node.name()
        {
            current
                .entry(name.text().to_owned())
                .and_modify(|slot| *slot = None)
                .or_insert(Some(node));
        }
    }
    for handle in host.native.behaviour_handles.values() {
        if !handle.interface
            && !host
                .native
                .retained_handles
                .written
                .contains(&handle.declaration)
        {
            current
                .entry(handle.class.to_owned())
                .and_modify(|slot| *slot = None)
                .or_insert(Some(handle.declaration));
        }
    }
    let mut receipt_names = HashMap::default();
    let mut receipt_origins = HashMap::default();
    for declaration in originals {
        *receipt_names
            .entry(&declaration.linked_name)
            .or_insert(0usize) += 1;
        *receipt_origins
            .entry((&declaration.prefix.identity, &declaration.prefix.name))
            .or_insert(0usize) += 1;
    }
    let mut bindings = Vec::new();
    for declaration in originals {
        if receipt_names[&declaration.linked_name] != 1
            || receipt_origins[&(&declaration.prefix.identity, &declaration.prefix.name)] != 1
        {
            continue;
        }
        let Some(Some(node)) = current.get(declaration.linked_name.as_str()).copied() else {
            continue;
        };
        let Some(symbol) = node.name().and_then(|name| checker.symbol_at(name)) else {
            continue;
        };
        if symbol.declarations() != [node] {
            continue;
        }
        bindings.push((symbol, node, declaration));
    }
    bindings
}

pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    host: &HostRegistry,
    generated: &GeneratedNames,
) -> Facts {
    let mut facts = Facts::default();
    if generated.original_classes.is_empty() && host.native.retained_handles.handles.is_empty() {
        return facts;
    }
    let mut bindings = HashMap::default();
    let storage_nodes: HashSet<_> = nodes
        .iter()
        .copied()
        .filter(|&node| storage_node(node))
        .collect();
    for (symbol, node, declaration) in
        bind_original_classes(checker, nodes, &generated.original_classes, host)
    {
        let actual_behaviour = if declaration.projected {
            host.native.is_behaviour_handle(node)
                && generated
                    .behaviour_handles
                    .contains(&declaration.linked_name)
        } else {
            node.kind() == Kind::ClassDeclaration && body_class(checker, node)
        };
        if !declaration.projected
            && let Some(written) = generated.behaviour_classes.get(&declaration.linked_name)
            && let Some(origin) = crate::behaviour_names::authenticated_class(written, declaration)
            && let Some(start) = node.name().and_then(|name| name.global_pos())
            && (actual_behaviour || node.kind() == Kind::ClassDeclaration)
        {
            let site = super::SourceOffset(crate::site::checker_offset(tsrs_scanner::skip_trivia(
                source, start,
            )));
            facts.original_sites.insert(
                site,
                OriginalSite {
                    origin: origin.clone(),
                    members: written
                        .methods
                        .iter()
                        .filter_map(|method| method.origin.clone())
                        .collect(),
                    behaviour: actual_behaviour,
                    entry: actual_behaviour
                        && !declaration.projected
                        && generated.entry_behaviour.as_ref() == Some(&declaration.linked_name)
                        && host.host.written_behaviour(checker, node).decorated,
                },
            );
        }
        if !actual_behaviour {
            continue;
        }
        bindings.insert(
            symbol,
            Binding {
                node,
                original: Some(declaration),
            },
        );
        let mut fact = declaration.clone();
        if fact.projected
            || generated.entry_behaviour.as_ref() != Some(&fact.linked_name)
            || !host.host.written_behaviour(checker, node).decorated
        {
            fact.published_as.clear();
        }
        facts.declarations.push(fact);
    }
    let exported = facts
        .declarations
        .iter()
        .flat_map(|class| &class.published_as)
        .map(TypeIdPrefix::text)
        .collect::<HashSet<_>>();
    for site in facts.original_sites.values_mut() {
        site.entry |= site.behaviour && exported.contains(&site.origin.prefix);
    }
    let entry = selected_entry(checker, nodes, host, generated).and_then(|(symbol, node)| {
        if let Some(binding) = bindings.get(&symbol) {
            return Some(*binding);
        }
        if !host.native.retained_handles.handles.contains(&node) {
            return None;
        }
        let binding = Binding {
            node,
            original: None,
        };
        bindings.insert(symbol, binding);
        Some(binding)
    });
    if bindings.is_empty() {
        return facts;
    }
    let mut uses = None;
    for &node in nodes {
        let receiver = if node.kind() == Kind::ThisKeyword {
            entry.and_then(|entry| {
                let class = lexical_instance(node)?;
                inheritance::is_or_extends(checker, entry.node, class).then(|| Receiver::Current {
                    nominal: entry.nominal(),
                    owner: contextual_owner(checker, node, host, &bindings, &facts, entry),
                })
            })
        } else if node.kind() == Kind::CallExpression && !host.native.behaviour_classes.is_empty() {
            entry.and_then(|entry| {
                let read = checker.type_at(node);
                let [present] = super::nullability::beside_nullish(read)[..] else {
                    return None;
                };
                if super::nullability::may_be_null(read)
                    || super::nullability::may_be_undefined(read)
                {
                    return None;
                }
                let target = nominal_binding(checker, present, &bindings)?;
                if !entry_target(&facts, entry, target) || !target.native(host) {
                    return None;
                }
                let class = uses
                    .get_or_insert_with(|| super::unity_storage::UseSites::new(nodes))
                    .running_behaviour(checker, node)?;
                inheritance::is_or_extends(checker, entry.node, class).then(|| Receiver::Returned {
                    nominal: target.nominal(),
                })
            })
        } else {
            let storage =
                storage_declaration(checker, node).filter(|decl| storage_nodes.contains(decl));
            storage.and_then(|storage| {
                // Most source reads are not behaviour references. Resolve the
                // checked read's nominal instance before doing the declaring-place query.
                let read = checker.type_at(node);
                let [read_present] = super::nullability::beside_nullish(read)[..] else {
                    return None;
                };
                let target = nominal_binding(checker, read_present, &bindings)?;
                let declared = super::declared_types::declared_value(checker, node)?;
                let [ty] = super::nullability::beside_nullish(declared)[..] else {
                    return None;
                };
                if nominal_binding(checker, ty, &bindings)?.node != target.node {
                    return None;
                }
                let start = storage.name()?.global_pos()?;
                let null_read = super::nullability::may_be_null(read);
                let undefined_read = super::nullability::may_be_undefined(read);
                let current = !null_read
                    && !undefined_read
                    && entry.is_some_and(|entry| {
                        entry_target(&facts, entry, target)
                            && target.native(host)
                            && super::called_body::current_class(checker, node, |checker, node| {
                                uses.get_or_insert_with(|| {
                                    super::unity_storage::UseSites::new(nodes)
                                })
                                .running_behaviour(checker, node)
                            })
                            .is_some_and(|class| {
                                inheritance::is_or_extends(checker, entry.node, class)
                            })
                    });
                Some(Receiver::Held {
                    nominal: target.nominal(),
                    storage: super::SourceOffset(tsrs_scanner::skip_trivia(source, start)),
                    null_storage: super::nullability::may_be_null(declared),
                    undefined_storage: super::nullability::may_be_undefined(declared),
                    null_read,
                    undefined_read,
                    current,
                })
            })
        };
        if let Some(receiver) = receiver
            && let Some(site) = Site::<Expr>::of_tsrs_expr(source, node)
        {
            facts.receivers.insert(site, receiver);
        }
    }
    facts
}

fn nominal_binding<'a>(
    checker: &mut Checker,
    ty: P<tsrs_checker::Type>,
    bindings: &HashMap<P<tsrs_ast::Symbol>, Binding<'a>>,
) -> Option<Binding<'a>> {
    let ty = super::types::without_polymorphic_this(checker, ty);
    let symbol = ty.symbol()?;
    (ty == checker.get_declared_type_of_symbol_exported(symbol))
        .then(|| bindings.get(&symbol).copied())
        .flatten()
}

/// Construction/field initialization needs a separate readiness receipt.
fn ready_current_value(node: P<Node>) -> bool {
    matches!(this_binding::this_at(node), this_binding::This::Instance { member, .. }
        if tsrs_ast::is_function_like(member) && member.kind() != Kind::Constructor && member.body().is_some())
}

/// The source context supplies a nominal handle type, not a host cast. The
/// running program must export that same original class identity.
fn contextual_owner(
    checker: &mut Checker,
    node: P<Node>,
    host: &HostRegistry,
    bindings: &HashMap<P<tsrs_ast::Symbol>, Binding<'_>>,
    facts: &Facts,
    entry: Binding<'_>,
) -> Option<crate::hir::ExternalType> {
    if (!super::value_flow::is_held(node) && !captured_owner(checker, node))
        || !ready_current_value(node)
    {
        return None;
    }
    let present = current_value_target(checker, node)?;
    let target = nominal_binding(checker, present, bindings)?;
    if !entry_target(facts, entry, target) {
        return None;
    }
    let name = target.node.name()?;
    host.native
        .native_types
        .iter()
        .find_map(|(actual, kind)| match kind {
            crate::hir::NativeKind::External(owner)
                if *actual == present && owner.0.behaviour == Some(name.text()) =>
            {
                Some(*owner)
            }
            _ => None,
        })
}
