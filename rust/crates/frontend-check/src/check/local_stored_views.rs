//! Record fields with a stored string or Boolean discriminator. The draft names one
//! exact checked slot and its owned allocations; it is not permission to construct a view.
//! Records authenticate physical storage before Views publishes the reserved identity.
use super::held_literal::{held_literal, written_literal};
use super::source::LocalBindingUses;
use super::value_flow::{ObjectUse, Sink, object_use, sink};
use super::variants::{RecordStoreSite, StringTagDomains, TagLiteral, own_tag_initializer};
use super::*;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;
use crate::hir::ViewId;
use tsrs_ast::Symbol;

pub struct DraftSlot {
    pub holder: P<Type>,
    pub field: P<Symbol>,
    pub held: P<Type>,
}

pub struct Draft {
    pub id: ViewId,
    /// The record field that holds the union directly, absent for arrays and variables.
    pub slot: Option<DraftSlot>,
    pub present: P<Type>,
    pub tag: String,
    pub kind: ScalarKind,
    pub arms: Vec<P<Type>>,
    pub stores: Vec<(P<Node>, P<Type>)>,
    /// Exact element store sites and their checked members, including alias writes.
    pub array_inputs: Vec<(P<Node>, P<Type>)>,
}

fn referenced_alias(
    checker: &mut Checker,
    node: P<Node>,
    scope: P<Node>,
) -> Option<(P<Symbol>, P<Node>, P<Node>)> {
    if node.kind() != Kind::TypeReference {
        return None;
    }
    let name = node.as_type_reference_node().type_name();
    if name.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(name)?;
    let [declaration] = symbol.declarations() else {
        return None;
    };
    let private_module_type = declaration
        .parent()
        .is_some_and(|parent| parent.kind() == Kind::SourceFile)
        && !declaration
            .modifier_flags()
            .intersects(ModifierFlags::Export | ModifierFlags::Default);
    (declaration.kind() == Kind::TypeAliasDeclaration
        && declaration.type_parameters().is_empty()
        && (value_flow::enclosing_function(*declaration) == Some(scope) || private_module_type))
        .then_some((symbol, *declaration, name))
}

fn only_type_references(
    checker: &mut Checker,
    nodes: &[P<Node>],
    symbol: P<Symbol>,
    declaration: P<Node>,
    references: &[P<Node>],
) -> bool {
    let Some(original) = declaration.name() else {
        return false;
    };
    nodes
        .iter()
        .copied()
        .filter(|node| node.kind() == Kind::Identifier)
        .all(|name| {
            if name == original || references.contains(&name) {
                return true;
            }
            let Some(found) = checker.get_symbol_at_location_exported(name) else {
                return true;
            };
            let resolved = if found.flags().contains(SymbolFlags::Alias) {
                checker.get_aliased_symbol(found)
            } else {
                found
            };
            resolved != symbol && found != symbol
        })
}

/// First supported class of carriers: the types are scoped to one local callable and have a
/// single authored owner. This also covers the entire source use of the carrier type, not just
/// one favorable allocation of a public type. Values cannot cross a call or be handed to an
/// opaque alias by the local owner proof below.
fn draft_for(
    checker: &mut Checker,
    uses: &LocalBindingUses<'_>,
    source: &str,
    binding: P<Node>,
) -> Option<Draft> {
    let nodes = uses.source_nodes();
    if !const_identifier_declaration(binding) {
        return None;
    }
    let scope = value_flow::enclosing_function(binding)?;
    if scope.kind() != Kind::FunctionDeclaration {
        return None;
    }
    let holder_annotation = binding.type_node()?;
    let (holder_alias, holder_decl, holder_reference) =
        referenced_alias(checker, holder_annotation, scope)?;
    if !only_type_references(
        checker,
        nodes,
        holder_alias,
        holder_decl,
        &[holder_reference],
    ) {
        return None;
    }
    let body = holder_decl.type_node()?;
    if body.kind() != Kind::TypeLiteral {
        return None;
    }
    let holder = crate::check::element_types::type_at(checker, holder_annotation);
    let holder_fields = checker.get_properties_of_type_exported(holder).to_vec();
    let [field] = holder_fields.as_slice() else {
        return None;
    };
    let field = *field;
    let [written_field] = field.declarations() else {
        return None;
    };
    if written_field.kind() != Kind::PropertySignature
        || written_field.parent() != Some(body)
        || field.flags().contains(SymbolFlags::Optional)
        || written_field
            .modifier_flags()
            .contains(ModifierFlags::Readonly)
    {
        return None;
    }
    let held_node = written_field.type_node()?;
    if held_node.kind() != Kind::UnionType {
        return None;
    }
    let alternatives = held_node.iter_children();
    let [first, second] = alternatives.as_slice() else {
        return None;
    };
    let pending_reference =
        if nullability::is_null(crate::check::element_types::type_at(checker, *first)) {
            *second
        } else if nullability::is_null(crate::check::element_types::type_at(checker, *second)) {
            *first
        } else {
            return None;
        };
    let (pending_alias, pending_decl, pending_ref) =
        referenced_alias(checker, pending_reference, scope)?;
    if !only_type_references(checker, nodes, pending_alias, pending_decl, &[pending_ref]) {
        return None;
    }
    let pending = pending_decl.type_node()?;
    if pending.kind() != Kind::UnionType {
        return None;
    }
    let held = crate::check::element_types::symbol_type(checker, field);
    let field_present = checker.get_non_nullable_type(held);
    let pending_type = crate::check::element_types::type_at(checker, pending_reference);
    let present = checker.get_non_nullable_type(pending_type);
    // Removing null may create another checker union object. The exact declared arm
    // identities, not that transient pointer, tie the slot to its written owner.
    if present.flags() != TypeFlags::Union
        || field_present.flags() != TypeFlags::Union
        || present.types().len() != 2
        || !variants::same_arms(present.types(), field_present.types())
    {
        return None;
    }
    let mut arms = Vec::new();
    let mut aliases = Vec::new();
    for reference in pending.iter_children() {
        let (alias, declaration, name) = referenced_alias(checker, reference, scope)?;
        if declaration.type_node()?.kind() != Kind::TypeLiteral {
            return None;
        }
        aliases.push((alias, declaration, vec![name]));
        arms.push(crate::check::element_types::type_at(checker, reference));
    }
    if !variants::same_arms(&arms, present.types()) {
        return None;
    }
    let tags: Vec<_> = checker
        .get_properties_of_type_exported(arms[0])
        .iter()
        .map(|property| property.name().to_owned())
        .collect();
    let mut choice = None;
    let mut overlapping = Vec::new();
    for name in tags {
        if !arms.iter().all(|&arm| {
            checker.get_property_of_type_exported(arm, &name).is_some_and(|property| {
                matches!(property.declarations(), [decl] if decl.kind() == Kind::PropertySignature)
                    && !property.flags().contains(SymbolFlags::Optional)
            })
        }) {
            continue;
        }
        let Some(domains) = StringTagDomains::resolve(checker, &arms, name) else {
            continue;
        };
        if domains.overlaps() {
            overlapping.push(domains);
        } else if choice.replace(domains).is_some() {
            // No one authored discriminator owns the view.
            return None;
        }
    }
    // Keep the declared partition when one exists. An intersecting domain can
    // only be used here, where every store and snapshot is accounted for.
    let domains = match choice {
        Some(tag) => tag,
        None if overlapping.len() == 1 => overlapping.pop()?,
        None => return None,
    };
    let tag = domains.name.clone();
    let sites = qualify_local_holder_sites(checker, uses, binding, field, &tag).ok()?;
    if sites.snapshots.is_empty() {
        return None;
    }
    let mut stores = Vec::new();
    let mut covered = Vec::new();
    for (_, stored) in sites.stores {
        let Some(StoredLiteral {
            literal,
            tag: literal_tag,
            binding,
        }) = stored
        else {
            continue;
        };
        let TagLiteral::String(value) = literal_tag else {
            return None;
        };
        let arm = if let Some(binding) = binding {
            // An independent checked declaration identifies the allocation even
            // when the value belongs to both domains. Structural fit alone cannot.
            let annotation = binding.type_node()?;
            let (symbol, _, name) = referenced_alias(checker, annotation, scope)?;
            let (_, _, references) = aliases.iter_mut().find(|(alias, _, _)| *alias == symbol)?;
            references.push(name);
            let declared = crate::check::element_types::type_at(checker, annotation);
            if !arms.contains(&declared) {
                return None;
            }
            declared
        } else {
            domains.unique_owner(&value)?.0
        };
        let actual = crate::check::element_types::type_at(checker, literal);
        if !checker.is_type_assignable_to_exported(actual, arm)
            || !payload_has_exact_own_fields(checker, literal, arm)
        {
            return None;
        }
        stores.push((literal, arm));
        if !covered.contains(&arm) {
            covered.push(arm);
        }
    }
    if covered.len() != arms.len()
        || !aliases.iter().all(|(alias, declaration, references)| {
            only_type_references(checker, nodes, *alias, *declaration, references)
        })
    {
        return None;
    }
    Some(Draft {
        id: ViewId(tsrs_scanner::skip_trivia(source, pending.global_pos()?)),
        slot: Some(DraftSlot {
            holder,
            field,
            held,
        }),
        present,
        tag,
        kind: ScalarKind::String,
        arms,
        stores,
        array_inputs: Vec::new(),
    })
}

/// A contextual structural assignment must not erase an extra actual property when the
/// literal is built using the selected arm's physical fields.
fn payload_has_exact_own_fields(checker: &mut Checker, literal: P<Node>, arm: P<Type>) -> bool {
    let expected: HashSet<_> = checker
        .get_properties_of_type_exported(arm)
        .iter()
        .map(|symbol| symbol.name().to_owned())
        .collect();
    let mut written = HashSet::default();
    for &member in literal.as_object_literal_expression().properties().nodes() {
        let Some(name) = member.name() else {
            return false;
        };
        let Some(property) = checker.get_symbol_at_location_exported(name) else {
            return false;
        };
        if own_tag_initializer(checker, member, property.name()).is_none()
            || !written.insert(property.name().to_owned())
        {
            return false;
        }
    }
    written == expected
}

pub fn discover(
    checker: &mut Checker,
    uses: &LocalBindingUses<'_>,
    runtime_nodes: &[P<Node>],
    read: &[P<Node>],
    arrays: arrays::Targets,
    source: &str,
    decisions: &mut layout_decisions::LayoutDecisions,
) -> Vec<Draft> {
    let full_source = uses.source_nodes();
    let mut drafts = Vec::new();
    for node in runtime_nodes.iter().copied() {
        if let Some(draft) = draft_for(checker, uses, source, node) {
            drafts.push(draft);
            decisions.keep(node);
        }
    }
    let unique: HashSet<_> = drafts
        .iter()
        .enumerate()
        .filter_map(|(index, one)| {
            (!drafts.iter().enumerate().any(|(other_index, other)| {
                index != other_index
                    && (one.id == other.id
                        || one.present == other.present
                        || one.slot.as_ref().map(|s| s.holder)
                            == other.slot.as_ref().map(|s| s.holder)
                        || one.arms.iter().any(|arm| other.arms.contains(arm)))
            }))
            .then_some(index)
        })
        .collect();
    let mut kept: Vec<Draft> = drafts
        .into_iter()
        .enumerate()
        .filter_map(|(index, draft)| unique.contains(&index).then_some(draft))
        .collect();
    let grouped = grouped_union_drafts(checker, full_source, read, source, arrays, decisions);
    let fresh: Vec<Draft> = grouped
        .into_iter()
        .filter(|draft| {
            !kept.iter().any(|local| {
                variants::same_arms(&local.arms, &draft.arms)
                    || (local.slot.is_some()
                        && local.slot.as_ref().map(|s| s.holder)
                            == draft.slot.as_ref().map(|s| s.holder))
            })
        })
        .collect();
    kept.extend(fresh);
    kept
}

#[derive(Default)]
struct ArrayStores {
    allocations: Vec<(P<Node>, P<Type>)>,
    inputs: Vec<(P<Node>, P<Type>)>,
}

/// A shared singleton gives no allocation identity. Follow array writes all the
/// way through aliases, then ask the checked declaration of each actual source.
fn array_stores(
    checker: &mut Checker,
    nodes: &[P<Node>],
    arrays: arrays::Targets,
    arms: &[P<Type>],
    objects: &mut value_flow::HeldObjects,
) -> Option<ArrayStores> {
    let mut stores = ArrayStores::default();
    let mut seen = HashSet::default();
    let mut found = false;
    for &node in nodes {
        if node.kind() != Kind::ArrayLiteralExpression {
            continue;
        }
        let Some(context) = checker.get_contextual_type_exported(node, ContextFlags::None) else {
            continue;
        };
        if arrays.reference_readonly(context).is_none()
            || !arrays::array_item_type(checker, context).is_some_and(|item| {
                item.flags() == TypeFlags::Union && variants::same_arms(arms, item.types())
            })
        {
            continue;
        }
        found = true;
        let (_, inputs) = objects.connected_array_elements(checker, nodes, node, None)?;
        for (site, input) in inputs {
            let value_flow::Object::Literal(literal) = input else {
                return None;
            };

            let binding = literal.parent()?;
            if !const_identifier_declaration(binding) || binding.initializer()? != literal {
                return None;
            }
            let arm = crate::check::element_types::type_at(checker, binding.type_node()?);
            let actual = crate::check::element_types::type_at(checker, literal);
            if !arms.contains(&arm)
                || crate::check::element_types::type_at(checker, site) != arm
                || !checker.is_type_assignable_to_exported(actual, arm)
                || !payload_has_exact_own_fields(checker, literal, arm)
            {
                return None;
            }
            if seen.insert(literal) {
                stores.allocations.push((literal, arm));
            }
            stores.inputs.push((site, arm));
        }
    }
    found.then_some(stores)
}

/// Grouped string unions and overlapping Boolean unions held by declared record fields:
/// each such field is a slot of one view whose identity is reserved before records are interned.
// Why the view is reserved here and not named after the records exist (as `register_union_views`
// does for other unions): a record that holds the union is interned with the field already typed
// as the view, which is what lets a field carry the union at all. `shared_writes` and
// `unsafe_assertions` keep the stored tag inside its arm's domain.
fn grouped_union_drafts(
    checker: &mut Checker,
    nodes: &[P<Node>],
    read: &[P<Node>],
    source: &str,
    arrays: arrays::Targets,
    decisions: &mut layout_decisions::LayoutDecisions,
) -> Vec<Draft> {
    type Found = (ViewId, P<Type>, Vec<P<Type>>, String, ScalarKind);
    let mut found: Vec<Found> = Vec::new();
    let mut repeated = Vec::new();
    for node in read.iter().copied() {
        if node.kind() != Kind::UnionType {
            continue;
        }
        let ty = crate::check::element_types::type_at(checker, node);
        let present = checker.get_non_nullable_type(ty);
        if present.flags() != TypeFlags::Union
            || found
                .iter()
                .any(|(_, other, _, _, _)| variants::same_arms(other.types(), present.types()))
        {
            continue;
        }
        let arms = present.types().to_vec();
        if arms.iter().any(|arm| {
            !arm.flags().contains(TypeFlags::Object)
                || checker.get_properties_of_type_exported(*arm).is_empty()
        }) {
            continue;
        }
        let (tag, kind) = if let Some(grouped) = variants::grouped_tag(checker, &arms) {
            (grouped.name, ScalarKind::String)
        } else if let Some(tag) = variants::overlapping_boolean(checker, &arms) {
            (tag, ScalarKind::Boolean)
        } else if let Some(tag) = StringTagDomains::repeated_singletons(checker, &arms) {
            if let Some(offset) = node.global_pos() {
                repeated.push((
                    ViewId(tsrs_scanner::skip_trivia(source, offset)),
                    present,
                    arms,
                    tag,
                ));
                decisions.keep(node);
            }
            continue;
        } else {
            continue;
        };
        let Some(offset) = node.global_pos() else {
            continue;
        };
        found.push((
            ViewId(tsrs_scanner::skip_trivia(source, offset)),
            present,
            arms,
            tag,
            kind,
        ));
        decisions.keep(node);
    }
    let mut drafts = Vec::new();
    let mut elements = HashSet::default();
    for &node in read {
        if node.kind() != Kind::PropertySignature
            || node.parent().is_none_or(|owner| {
                !matches!(owner.kind(), Kind::TypeLiteral | Kind::InterfaceDeclaration)
            })
        {
            continue;
        }
        let Some(name) = node.name() else { continue };
        let Some(field) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        if field.flags().contains(SymbolFlags::Optional) {
            continue;
        }
        let held = crate::check::element_types::symbol_type(checker, field);
        if !repeated.is_empty()
            && arrays.reference_readonly(held).is_some()
            && let Some(element) = arrays::array_item_type(checker, held)
        {
            elements.insert(element);
            decisions.keep(node);
        }
        let present = checker.get_non_nullable_type(held);
        let Some((id, _, arms, tag, kind)) = found.iter().find(|(_, other, _, _, _)| {
            present.flags() == TypeFlags::Union
                && variants::same_arms(other.types(), present.types())
        }) else {
            continue;
        };
        if node.modifier_flags().contains(ModifierFlags::Readonly) != (*kind == ScalarKind::Boolean)
        {
            continue;
        }
        let holder =
            crate::check::element_types::type_at(checker, node.parent().expect("checked parent"));
        decisions.keep(node);
        drafts.push(Draft {
            id: *id,
            slot: Some(DraftSlot {
                holder,
                field,
                held,
            }),
            present,
            tag: tag.clone(),
            kind: *kind,
            arms: arms.clone(),
            stores: Vec::new(),
            array_inputs: Vec::new(),
        });
    }
    let mut objects = value_flow::HeldObjects::default();
    for (id, present, arms, tag) in repeated {
        if elements.contains(&present)
            && !drafts
                .iter()
                .any(|draft| variants::same_arms(&draft.arms, &arms))
            && let Some(stores) = array_stores(checker, nodes, arrays, &arms, &mut objects)
        {
            drafts.push(Draft {
                id,
                present,
                arms,
                tag: tag.name,
                slot: None,
                kind: ScalarKind::String,
                stores: stores.allocations,
                array_inputs: stores.inputs,
            });
        }
    }
    // Why a draft with no slot: a union held only by variables and parameters needs its view
    // reserved too, for the reads and tests that narrow it.
    for (id, present, arms, tag, kind) in &found {
        if *kind == ScalarKind::Boolean {
            continue;
        }
        if !drafts
            .iter()
            .any(|draft: &Draft| variants::same_arms(&draft.arms, arms))
        {
            drafts.push(Draft {
                id: *id,
                slot: None,
                present: *present,
                tag: tag.clone(),
                kind: *kind,
                arms: arms.clone(),
                stores: Vec::new(),
                array_inputs: Vec::new(),
            });
        }
    }
    drafts
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalHolderUseError {
    BadOwner,
    HolderEscapes,
    SnapshotEscapes,
    StoreResultEscapes,
    Captured,
    UnknownInvocation,
}

/// A store and, when it writes a tagged literal, the node that holds it.
#[derive(Debug)]
pub struct StoredLiteral {
    literal: P<Node>,
    tag: TagLiteral,
    binding: Option<P<Node>>,
}

pub type StoreSite = (P<Node>, Option<StoredLiteral>);

#[derive(Debug)]
pub struct LocalHolderSites {
    pub stores: Vec<StoreSite>,
    pub snapshots: Vec<(P<Node>, P<Node>)>,
}

fn const_identifier_declaration(node: P<Node>) -> bool {
    node.kind() == Kind::VariableDeclaration
        && node
            .name()
            .is_some_and(|name| name.kind() == Kind::Identifier)
        && node
            .parent()
            .is_some_and(|list| list.flags().contains(tsrs_ast::NodeFlags::Const))
}

fn dot_receiver(node: P<Node>) -> Option<P<Node>> {
    match sink(node) {
        Sink::Member(access) => Some(access),
        _ => None,
    }
}

fn scalar_source_read(checker: &mut Checker, node: P<Node>) -> bool {
    let access = node.as_property_access_expression();
    let Some(field) = checker.get_symbol_at_location_exported(access.name()) else {
        return false;
    };
    if field.declarations().is_empty()
        || field
            .declarations()
            .iter()
            .any(|decl| decl.kind() != Kind::PropertySignature)
        || RecordStoreSite::at(checker, node).is_some()
    {
        return false;
    }
    fn scalar(ty: P<Type>) -> bool {
        if ty.flags() == TypeFlags::Union {
            return ty.types().iter().copied().all(scalar);
        }
        ty.flags().intersects(
            TypeFlags::String
                | TypeFlags::StringLiteral
                | TypeFlags::Number
                | TypeFlags::NumberLiteral
                | TypeFlags::Boolean
                | TypeFlags::BooleanLiteral,
        )
    }
    scalar(crate::check::element_types::type_at(checker, node))
}

/// First source-only closure proof: a fresh local holder and fresh data-only payloads, no
/// object transfer beyond observed const snapshots and their immutable copies. It does not grant a layout or
/// pretend a snapshot's source binding and the holder's latest field are the same store.
pub fn qualify_local_holder_sites(
    checker: &mut Checker,
    uses: &LocalBindingUses<'_>,
    holder: P<Node>,
    field: P<tsrs_ast::Symbol>,
    tag: &str,
) -> std::result::Result<LocalHolderSites, LocalHolderUseError> {
    use LocalHolderUseError::*;
    let [declaration] = field.declarations() else {
        return Err(BadOwner);
    };
    let scope = value_flow::enclosing_function(holder).ok_or(BadOwner)?;
    if declaration.kind() != Kind::PropertySignature
        || scope.kind() != Kind::FunctionDeclaration
        || !const_identifier_declaration(holder)
    {
        return Err(BadOwner);
    }
    let holder_name = holder.name().ok_or(BadOwner)?;
    let holder_symbol = registration::use_symbol(checker, holder_name).ok_or(BadOwner)?;
    let holder_type = crate::check::element_types::symbol_type(checker, holder_symbol);
    if checker.get_property_of_type_exported(holder_type, field.name()) != Some(field) {
        return Err(BadOwner);
    }
    let (declared_binding, fresh) =
        for_in::fresh_const_literal(checker, holder_name).ok_or(BadOwner)?;
    if declared_binding != holder {
        return Err(BadOwner);
    }
    let [prop] = fresh.as_object_literal_expression().properties().nodes() else {
        return Err(BadOwner);
    };
    let declared = prop
        .name()
        .and_then(|name| checker.get_symbol_at_location_exported(name));
    if !declared.is_some_and(|symbol| {
        symbol.name() == field.name() && prop.kind() == Kind::PropertyAssignment
    }) || prop
        .initializer()
        .is_none_or(|value| value.kind() != Kind::NullKeyword)
    {
        return Err(BadOwner);
    }
    let mut sites = LocalHolderSites {
        stores: Vec::new(),
        snapshots: Vec::new(),
    };
    let by_declaration = uses.by_declaration(checker);
    let value_uses = |binding| {
        by_declaration
            .get(&binding)
            .into_iter()
            .flatten()
            .copied()
            .filter(|&node| !tsrs_ast::is_part_of_type_node(node))
    };
    for reference in value_uses(holder) {
        if value_flow::enclosing_function(reference) != Some(scope) {
            return Err(Captured);
        }
        let member = dot_receiver(reference).ok_or(HolderEscapes)?;
        let found = super::called_body::local_value_symbol(checker, member).ok_or(HolderEscapes)?;
        if found.declarations() != [*declaration] {
            return Err(HolderEscapes);
        }
        if let Some(RecordStoreSite::Named(write)) = RecordStoreSite::at(checker, member) {
            let assignment = write
                .parent()
                .filter(|node| node.kind() == Kind::BinaryExpression)
                .ok_or(HolderEscapes)?;
            let binary = assignment.as_binary_expression();
            if binary.left() != write || binary.operator_token().kind() != Kind::EqualsToken {
                return Err(HolderEscapes);
            }
            // The assignment result is the same value as the stored payload.
            // A consumed result may introduce an alias outside the tracked snapshots.
            if !super::source::discards_expression_result(assignment) {
                return Err(StoreResultEscapes);
            }
            let source = binary.right();
            let (binding, rhs) = if source.kind() == Kind::Identifier {
                let (binding, literal) =
                    super::held_literal::constant_at(checker, source).ok_or(HolderEscapes)?;
                if value_flow::enclosing_function(binding) != Some(scope)
                    || !value_uses(binding).eq([source])
                {
                    return Err(HolderEscapes);
                }
                (Some(binding), literal)
            } else {
                (None, source)
            };
            let stored = match rhs.kind() {
                Kind::NullKeyword if binding.is_none() => None,
                Kind::ObjectLiteralExpression
                    if for_in::has_only_plain_properties(rhs)
                        && rhs
                            .as_object_literal_expression()
                            .properties()
                            .nodes()
                            .iter()
                            .copied()
                            .all(|property| {
                                property
                                    .initializer()
                                    .and_then(|value| written_literal(checker, value))
                                    .is_some()
                            }) =>
                {
                    let initializer =
                        own_tag_initializer(checker, rhs, tag).ok_or(HolderEscapes)?;
                    Some(StoredLiteral {
                        literal: rhs,
                        tag: held_literal(checker, initializer).ok_or(HolderEscapes)?,
                        binding,
                    })
                }
                _ => return Err(HolderEscapes),
            };
            sites.stores.push((write, stored));
        } else if let Some(binding) = member.parent().filter(|parent| {
            const_identifier_declaration(*parent) && parent.initializer() == Some(member)
        }) {
            sites.snapshots.push((binding, member));
        } else if !matches!(object_use(member), ObjectUse::Dropped) {
            return Err(HolderEscapes);
        }
    }
    // Follow each immutable copy of a snapshot, never the holder's next value.
    let mut pending: Vec<_> = sites
        .snapshots
        .iter()
        .map(|&(snapshot, _)| snapshot)
        .collect();
    while let Some(snapshot) = pending.pop() {
        for reference in value_uses(snapshot) {
            if value_flow::enclosing_function(reference) != Some(scope) {
                return Err(Captured);
            }
            if let Sink::Initializes(alias) = sink(reference)
                && const_identifier_declaration(alias)
                && alias.initializer() == Some(reference)
                && alias.type_node().is_none()
                && super::initialized::initialized_before(snapshot, reference)
            {
                pending.push(alias);
                continue;
            }
            if !matches!(object_use(reference), ObjectUse::Dropped)
                && !dot_receiver(reference)
                    .is_some_and(|member| scalar_source_read(checker, member))
            {
                return Err(SnapshotEscapes);
            }
        }
    }
    // An invocation can perform an unproven effect (including a direct dynamic evaluation)
    // without naming this binding as an argument. The first local proof is synchronous and
    // inspects the whole owning scope, not only sites that mention the holder.
    if uses.source_nodes().iter().copied().any(|node| {
        value_flow::enclosing_function(node) == Some(scope)
            && matches!(
                node.kind(),
                Kind::CallExpression
                    | Kind::NewExpression
                    | Kind::TaggedTemplateExpression
                    | Kind::AwaitExpression
                    | Kind::YieldExpression
            )
    }) {
        return Err(UnknownInvocation);
    }
    Ok(sites)
}
