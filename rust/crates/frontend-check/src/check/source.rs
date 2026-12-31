//! Source inventory preserves safety validation before unused-body pruning.
use super::registration::SymbolAt;
use super::*;
use crate::files::GlobalPosition as _;

pub type SymbolReferences = HashMap<P<tsrs_ast::Symbol>, Vec<P<Node>>>;

/// The references of each checked symbol in source order, including declaration names and
/// local export specifiers. Consumers collect their own other nodes during the same traversal.
pub fn reference_inventory(
    checker: &mut Checker,
    nodes: &[P<Node>],
    mut other: impl FnMut(P<Node>),
) -> SymbolReferences {
    let mut references = SymbolReferences::default();
    for &node in nodes {
        let symbol = if node.kind() == Kind::Identifier {
            super::registration::use_symbol(checker, node)
        } else if node.kind() == Kind::ExportSpecifier {
            checker.get_export_specifier_local_target_symbol(node)
        } else {
            other(node);
            continue;
        };
        if let Some(symbol) = symbol {
            references.entry(symbol).or_default().push(node);
        }
    }
    references
}

/// The checked symbol and unique class declaration named by a bare identifier.
/// Callers own unwrapping and the class/use-site-specific admission conditions.
pub fn authored_class_identifier(
    checker: &mut Checker,
    name: P<Node>,
) -> Option<(P<tsrs_ast::Symbol>, P<Node>)> {
    if name.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.symbol_at(name)?;
    let [declaration] = symbol.declarations() else {
        return None;
    };
    (declaration.kind() == Kind::ClassDeclaration).then_some((symbol, *declaration))
}

/// Whether the source value is discarded as a whole expression statement. The
/// admitted wrappers retain the enclosing statement's use or explicitly drop
/// the operand with void. Other contexts do not establish a discarded value.
pub fn discards_expression_result(node: P<Node>) -> bool {
    let mut parent = node.parent();
    while let Some(wrapper) = parent
        && matches!(
            wrapper.kind(),
            Kind::ParenthesizedExpression
                | Kind::VoidExpression
                | Kind::AsExpression
                | Kind::TypeAssertionExpression
                | Kind::NonNullExpression
                | Kind::SatisfiesExpression
        )
    {
        parent = wrapper.parent();
    }
    parent.is_some_and(|parent| parent.kind() == Kind::ExpressionStatement)
}

/// Takes the nodes of the text appended after `limit` out of `nodes`, and returns those of them
/// that lie in one of the aliases `bindings` names, by the offset of the alias name: the aliases of
/// the instance being registered. The text holds those of every instance, whose records are not
/// this one's. Only record layout discovers these nodes; value aliases stay hidden.
/// Why no walk to the file from each node: `nodes` is in tree order, so the last child of `file`
/// before a node is the one that holds it.
fn take_appended(
    nodes: &mut Vec<P<Node>>,
    file: P<Node>,
    source: &str,
    limit: u32,
    bindings: &[u32],
) -> Vec<P<Node>> {
    let mut records = Vec::new();
    let mut bound = false;
    nodes.retain(|node| {
        if node.parent() == Some(file) {
            bound = node.kind() == Kind::TypeAliasDeclaration
                && node
                    .name()
                    .and_then(|name| name.global_pos())
                    .is_some_and(|start| {
                        bindings.contains(&tsrs_scanner::skip_trivia(source, start))
                    });
        }
        let appended = node.global_pos().is_some_and(|pos| pos >= limit);
        if appended && bound {
            records.push(*node);
        }
        !appended
    });
    records
}

/// The nodes of `nodes`, then `appended`, that lie in none of the `dropped` subtrees; and of those,
/// the ones of `nodes` that lie in no `generic` subtree either.
/// Why no walk to the file from each node: both lists are in tree order, so a node's parent is
/// decided before the node and the work per node does not grow with its depth.
pub(super) fn outside_removed(
    nodes: &[P<Node>],
    appended: &[P<Node>],
    dropped: impl Fn(P<Node>) -> bool,
    generic: &HashSet<P<Node>>,
) -> (Vec<P<Node>>, Vec<P<Node>>) {
    let mut records = Vec::with_capacity(nodes.len() + appended.len());
    let mut kept = Vec::with_capacity(nodes.len());
    let mut below_dropped = HashSet::default();
    let mut below_generic = HashSet::default();
    for (index, &node) in nodes.iter().chain(appended).enumerate() {
        let parent = node.parent();
        if dropped(node) || parent.is_some_and(|parent| below_dropped.contains(&parent)) {
            below_dropped.insert(node);
            continue;
        }
        records.push(node);
        if generic.contains(&node) || parent.is_some_and(|parent| below_generic.contains(&parent)) {
            below_generic.insert(node);
        } else if index < nodes.len() {
            kept.push(node);
        }
    }
    (records, kept)
}

/// The generic class and interface templates that stay in the text only for type checking a
/// generic function body. Their concrete copies are the declarations the lowering sees.
fn generic_templates(
    nodes: &[P<Node>],
    file: P<Node>,
    own: Option<&InstanceRequest>,
    source: &str,
) -> HashSet<P<Node>> {
    nodes
        .iter()
        .copied()
        .filter(|node| {
            node.parent() == Some(file)
                && matches!(
                    node.kind(),
                    Kind::ClassDeclaration | Kind::InterfaceDeclaration
                )
                && !node.type_parameters().is_empty()
                && !own.is_some_and(|request| {
                    let matches_kind = matches!(
                        (request.kind, node.kind()),
                        (super::InstanceKind::Class, Kind::ClassDeclaration)
                            | (super::InstanceKind::Interface, Kind::InterfaceDeclaration)
                    );
                    matches_kind
                        && node
                            .name()
                            .and_then(|name| name.global_pos())
                            .is_some_and(|at| {
                                SourceOffset(tsrs_scanner::skip_trivia(source, at))
                                    == request.declaration
                            })
                })
        })
        .collect()
}

/// The top-level declarations of `file` whose names are at `sites`.
fn named_at(
    file: P<Node>,
    source: &str,
    sites: &HashSet<crate::site::Site<crate::site::Ident>>,
) -> HashMap<P<Node>, crate::site::Site<crate::site::Ident>> {
    let mut named = HashMap::default();
    file.for_each_child(&mut |node| {
        if let Some(name) = node.name()
            && let Some(site) = crate::site::Site::of_tsrs_node(source, name)
            && sites.contains(&site)
        {
            named.insert(node, site);
        }
        false
    });
    named
}

/// The nodes of `file` that the registration of the whole text reached (`RecordSeed::unreached`).
pub fn nodes_without(
    file: P<Node>,
    source: &str,
    unreached: &HashSet<crate::site::Site<crate::site::Ident>>,
) -> Vec<P<Node>> {
    let mut nodes = Vec::new();
    collect_nodes(file, &mut nodes);
    let dropped = named_at(file, source, unreached);
    outside_removed(
        &nodes,
        &[],
        |node| dropped.contains_key(&node),
        &HashSet::default(),
    )
    .1
}

/// The generic method declarations of ordinary classes, except the one an instance registers.
fn generic_methods(
    nodes: &[P<Node>],
    source: &str,
    own: Option<&InstanceRequest>,
) -> HashSet<P<Node>> {
    nodes
        .iter()
        .copied()
        .filter(|node| {
            node.kind() == Kind::MethodDeclaration
                && !node.type_parameters().is_empty()
                && node
                    .parent()
                    .is_some_and(|class| class.kind() == Kind::ClassDeclaration)
                && !own.is_some_and(|request| {
                    request.kind == super::InstanceKind::Method
                        && node
                            .name()
                            .and_then(|name| name.global_pos())
                            .is_some_and(|at| {
                                SourceOffset(tsrs_scanner::skip_trivia(source, at))
                                    == request.declaration
                            })
                })
        })
        .collect()
}

/// The generic function declarations of the file's top level that have a body, but for the one of
/// `own`, which an instance's registration keeps: the declarations that the lowering copies.
fn generic_functions(
    nodes: &[P<Node>],
    file: P<Node>,
    source: &str,
    own: Option<SourceOffset>,
) -> HashSet<P<Node>> {
    nodes
        .iter()
        .copied()
        .filter(|node| {
            node.kind() == Kind::FunctionDeclaration
                && node.parent() == Some(file)
                && node.body().is_some()
                && !node.type_parameters().is_empty()
                && !node
                    .name()
                    .and_then(|name| name.global_pos())
                    .is_some_and(|at| {
                        own == Some(SourceOffset(tsrs_scanner::skip_trivia(source, at)))
                    })
        })
        .collect()
}

/// Whether a type parameter is in scope at `node`. A value typed by one can be given to another
/// instantiation with no upcast written, so none of the calls and accesses there is left out.
pub fn is_in_generic(node: P<Node>) -> bool {
    std::iter::successors(node.parent(), |node| node.parent()).any(|node| {
        (tsrs_ast::is_function_like(node) || node.kind() == Kind::ClassDeclaration)
            && !node.type_parameters().is_empty()
    })
}

/// One lexical-use inventory for the unpruned checked source. Consumers decide
/// which uses their own proof should consider. In particular, the stored-view
/// proof ignores type-only references, while a tag proof keeps the whole inventory.
pub type LocalBindingUseMap = HashMap<P<Node>, Vec<P<Node>>>;

#[derive(Default)]
pub struct LocalUses {
    variables: LocalBindingUseMap,
    parameters: LocalBindingUseMap,
    fields: LocalBindingUseMap,
    type_aliases: LocalBindingUseMap,
}

pub struct LocalBindingUses<'s> {
    source_nodes: &'s [P<Node>],
    by_declaration: std::cell::OnceCell<LocalUses>,
}

impl<'s> LocalBindingUses<'s> {
    pub fn new(source_nodes: &'s [P<Node>]) -> Self {
        Self {
            source_nodes,
            by_declaration: std::cell::OnceCell::new(),
        }
    }

    pub fn source_nodes(&self) -> &'s [P<Node>] {
        self.source_nodes
    }

    /// Identities and order are those of this checked source, never printed
    /// names or the runtime-pruned prefix. The first consumer builds the map.
    pub fn by_declaration(&self, checker: &mut Checker) -> &LocalBindingUseMap {
        &self.index(checker).variables
    }

    pub fn by_parameter(&self, checker: &mut Checker) -> &LocalBindingUseMap {
        &self.index(checker).parameters
    }

    pub fn by_field(&self, checker: &mut Checker) -> &LocalBindingUseMap {
        &self.index(checker).fields
    }

    /// The same actual symbol-use inventory for sole source type aliases.
    /// Consumers prove independently which type dependencies can move or change.
    pub fn type_aliases(&self, checker: &mut Checker) -> &LocalBindingUseMap {
        &self.index(checker).type_aliases
    }

    pub fn parameter_uses(&self, checker: &mut Checker, parameter: P<Node>) -> Option<&[P<Node>]> {
        self.by_parameter(checker)
            .get(&parameter)
            .map(Vec::as_slice)
    }

    fn index(&self, checker: &mut Checker) -> &LocalUses {
        self.by_declaration.get_or_init(|| {
            let mut uses = LocalUses::default();
            let slots = super::method_fields::assigned_slots();
            let mut unresolved_slots = HashMap::default();
            for &node in self.source_nodes {
                if !slots.is_empty() && tsrs_ast::is_access_expression(node) {
                    if let Some(symbol) = super::called_body::possible_symbol(checker, node) {
                        for &declaration in symbol.declarations() {
                            if super::method_fields::is_slot(declaration) {
                                uses.fields.entry(declaration).or_default().push(node);
                            }
                        }
                    } else if let Some(receiver) = node.expression() {
                        // An unresolved member may still select a checked slot.
                        // Cache the receiver's actual possible declaration set;
                        // the slot consumer will refuse the ambiguous access.
                        let ty = super::element_types::type_at(checker, receiver);
                        let maybe = unresolved_slots.entry(ty).or_insert_with(|| {
                            if ty.flags().intersects(
                                TypeFlags::Any
                                    | TypeFlags::Unknown
                                    | TypeFlags::TypeParameter
                                    | TypeFlags::NonPrimitive,
                            ) {
                                return slots.clone();
                            }
                            let mut candidates = super::declared_types::members(&ty)
                                .iter()
                                .flat_map(|&member| {
                                    checker.get_properties_of_type_exported(member).to_vec()
                                })
                                .flat_map(|symbol| symbol.declarations().to_vec())
                                .filter(|&declaration| super::method_fields::is_slot(declaration))
                                .collect::<Vec<_>>();
                            candidates.sort_by_key(|node| node.global_pos().unwrap_or(0));
                            candidates.dedup();
                            candidates
                        });
                        for &declaration in maybe.iter() {
                            uses.fields.entry(declaration).or_default().push(node);
                        }
                    }
                }
                if node.kind() != Kind::Identifier {
                    continue;
                }
                let Some(symbol) = registration::use_symbol(checker, node) else {
                    continue;
                };
                if let Some(declaration) = symbol.value_declaration() {
                    if declaration.kind() == Kind::PropertyDeclaration {
                        if declaration.name() != Some(node) {
                            uses.fields.entry(declaration).or_default().push(node);
                        }
                    } else if super::method_fields::is_slot(declaration) {
                        // Non-member references (including type-only ones)
                        // cannot manufacture a checked selected access.
                        if declaration.name() != Some(node)
                            && !node.parent().is_some_and(|access| {
                                access.kind() == Kind::PropertyAccessExpression
                                    && access.as_property_access_expression().name() == node
                            })
                        {
                            uses.fields.entry(declaration).or_default().push(node);
                        }
                    } else if declaration.name() != Some(node) {
                        if declaration.kind() == Kind::VariableDeclaration {
                            uses.variables.entry(declaration).or_default().push(node);
                        } else if declaration.kind() == Kind::Parameter {
                            uses.parameters.entry(declaration).or_default().push(node);
                        }
                    }
                }
                if symbol.flags().contains(SymbolFlags::TypeAlias)
                    && let Some(declaration) =
                        super::lexical_type_homes::source_type_only(symbol, |_| true)
                    && declaration.name() != Some(node)
                {
                    uses.type_aliases.entry(declaration).or_default().push(node);
                }
            }
            uses
        })
    }
}

/// A node list in tree order, in which a node is found without a search.
#[derive(Clone, Copy)]
pub struct Ordered<'a> {
    nodes: &'a [P<Node>],
    positions: &'a std::cell::OnceCell<HashMap<P<Node>, usize>>,
}

impl<'a> Ordered<'a> {
    /// Why the places are found at the first search and not here: an instance's registration
    /// takes this view of the whole program and most bodies never search it.
    fn new(
        nodes: &'a [P<Node>],
        positions: &'a std::cell::OnceCell<HashMap<P<Node>, usize>>,
    ) -> Self {
        Self { nodes, positions }
    }

    /// The nodes after `node` that start before `end`, which for the end of `node` are those in
    /// it; `None` when `node` is not in the list.
    pub fn within(self, node: P<Node>, end: u32) -> Option<impl Iterator<Item = P<Node>> + 'a> {
        let positions = self.positions.get_or_init(|| {
            self.nodes
                .iter()
                .enumerate()
                .map(|(position, &node)| (node, position))
                .collect()
        });
        let position = *positions.get(&node)?;
        Some(
            self.nodes[position + 1..]
                .iter()
                .copied()
                .take_while(move |node| node.global_pos().is_some_and(|pos| pos < end)),
        )
    }
}

pub struct SourceInventory<'s> {
    _member_reads: super::called_body::MemberReadScope,
    /// What the module's evaluation settled for the whole text.
    pub evaluated: std::sync::Arc<super::module_evaluation::Evaluated>,
    pub installed_private_fields: HashSet<P<Node>>,
    /// Literals passed to a narrowed function after the checker established
    /// that their own complete layout can be used by every member.
    pub structural_arguments: HashSet<P<Node>>,
    pub text: &'s str,
    pub nodes: Vec<P<Node>>,
    /// Every node of a reached declaration, including the bodies and signatures of generic
    /// functions the other registrations leave out: records are laid out for the concrete types
    /// callers see through them.
    pub record_nodes: Vec<P<Node>>,
    pub source_nodes: Vec<P<Node>>,
    /// Every node of the text, reached or not, for source type policy.
    pub written_nodes: std::rc::Rc<[P<Node>]>,
    /// The nodes of `nodes` whose facts this registration records: all of them, or for an instance
    /// the ones `merge_instance` reads facts of.
    pub registered_nodes: Vec<P<Node>>,
    /// The nodes of the type arguments that the copy plan appended for this instance.
    pub appended_records: Vec<P<Node>>,
    /// Whether this registration is one instance of a generic (see `judged`).
    generic_instance: bool,
    pub function_declarations: Vec<P<Node>>,
    pub class_declarations: Vec<P<Node>>,
    /// Every field declaration node, including generic template declarations left out of `fields`.
    pub all_fields: Vec<(P<Node>, u32)>,
    pub enum_declarations: Vec<P<Node>>,
    pub module_declarations: Vec<P<Node>>,
    pub declarations: Vec<P<Node>>,
    /// The generic functions that this registration leaves out and that it is not registering an
    /// instance of. A call of one is recorded, and `redirect_call` points it at the copy that
    /// answers it.
    pub left_out_functions: HashSet<P<Node>>,
    /// Whether this registration left out a generic function declaration whose instantiation can
    /// give an expression a function type no node of this registration spells.
    pub generic_functions_left_out: bool,
    pub fields: Vec<(P<Node>, u32)>,
    /// The getters and setters of `nodes`, which a call asks about once per field of each record it
    /// passes.
    pub accessors: Vec<P<Node>>,
    assigned: std::cell::OnceCell<HashSet<P<Node>>>,
    source_positions: std::cell::OnceCell<HashMap<P<Node>, usize>>,
    positions: std::cell::OnceCell<HashMap<P<Node>, usize>>,
    source_set: std::cell::OnceCell<HashSet<P<Node>>>,
    references: std::cell::OnceCell<SymbolReferences>,
    returns: std::cell::OnceCell<super::value_flow::ReturnInventory>,
}
impl<'s> SourceInventory<'s> {
    /// The actual unpruned lexical return census, used across representation proofs.
    pub fn return_inventory(&self) -> &super::value_flow::ReturnInventory {
        self.returns
            .get_or_init(|| super::value_flow::ReturnInventory::new(&self.written_nodes))
    }

    /// An instance contributes only facts inside its declaration (`merge_instance`).
    /// Unlike `registered_nodes`, this excludes calls outside the declaration.
    pub fn body_nodes(&self) -> std::borrow::Cow<'_, [P<Node>]> {
        if crate::site::active_instance_number().is_none() {
            return std::borrow::Cow::Borrowed(&self.source_nodes);
        }
        self.source_nodes
            .iter()
            .copied()
            .filter(|&node| in_active_instance(node, self.text))
            .collect()
    }

    /// Whether this registration contributes the facts of `node`: see [`Self::body_nodes`].
    pub fn contributes(&self, node: P<Node>) -> bool {
        crate::site::active_instance_number().is_none() || in_active_instance(node, self.text)
    }

    /// The nodes and source nodes that a registration judges. An instance reads its own only:
    /// the primary program judged everything else, and hands it the nodes that gave it function
    /// signatures (`function_tags::CarriedSignatures`).
    pub fn judged(&self) -> (&[P<Node>], &[P<Node>]) {
        if self.generic_instance {
            (&self.registered_nodes, &self.registered_nodes)
        } else {
            (&self.nodes, &self.source_nodes)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn collect(
        checker: &mut Checker,
        file: P<Node>,
        source: &'s str,
        checked: &mut CheckedSource,
        metadata_error: &mut Option<anyhow::Error>,
        instance: Option<&InstanceRequest>,
        structural_arguments: HashSet<P<Node>>,
        appended: Option<(usize, &[u32])>,
        libraries: HashSet<P<Node>>,
        host: &super::host_registry::HostRegistry,
    ) -> Self {
        let mut nodes = Vec::new();
        collect_nodes(file, &mut nodes);
        let appended_records = appended.map_or_else(Vec::new, |(limit, bindings)| {
            take_appended(&mut nodes, file, source, limit as u32, bindings)
        });
        // Why only a copy's own nodes: the program's registration judged the rest of the text. A
        // verdict there that differs in a copy reads another instantiation with this copy's
        // argument.
        let own = instance.map(|_| instance_nodes(checker, &nodes, source, instance));
        // The written inventory is already retained across registration. Share
        // that immutable source census with the current-owner proofs.
        let written_nodes: std::rc::Rc<[P<Node>]> = nodes.as_slice().into();
        let member_reads = super::called_body::MemberReadScope::enter(
            checker,
            written_nodes.clone(),
            &checked.generated.behaviour_handles,
        );
        // Source safety is independent of runtime reachability.
        *metadata_error = validate_source_types_except(
            checker,
            &nodes,
            own.as_deref().unwrap_or(&nodes),
            source,
            &checked.erased.behaviour_owners,
        )
        // Why here and not in the per-file checks: a write can be in any file, and this
        // text holds them all. Why not for an instance: its registration reads the generic's
        // parameter as this one argument at every call, so a call with another argument
        // looks like an upcast. The program's own registration judges each argument.
        .and_then(|()| match instance {
            None => {
                let (dead_deletes, _) = dead_accessor_delete::witnesses(checker, &nodes);
                shared_writes::validate(
                    checker,
                    &nodes,
                    libraries,
                    dead_deletes,
                    host,
                    source,
                    &checked.generated.deferred_reason_claims,
                )
            }
            Some(_) => Ok(()),
        })
        .and_then(|()| validate_tag_strings(checker, &nodes))
        .and_then(|()| {
            let mut uses = member_reads.uses();
            if !checked.generated.linked_project {
                return unity_storage::validate(checker, &nodes, &mut uses);
            }
            // Why only an instance's own nodes: a type parameter names no Unity object
            // until a declaration is copied for it. The rest was checked file by file,
            // and the linked text stubs some of it (a class reached only as a type loses
            // its constructor), so judging it again refuses valid programs.
            let copied: Vec<_> = nodes
                .iter()
                .copied()
                .filter(|node| instance.is_some() && in_active_instance(*node, source))
                .collect();
            unity_storage::validate(checker, &copied, &mut uses)
        })
        .err();
        // A slice can lack mentions. Reuse the primary decision by site: a declaration it
        // dropped can name a specialization that the copy plan correctly never requested.
        let unreached = match instance {
            None if checked.generated.whole_program => reached_declarations::unreached(
                checker,
                &nodes,
                file,
                source,
                &checked.generated.helper_declarations,
                &host.native.storage_types,
                checked
                    .generated
                    .entry_behaviour
                    .as_deref()
                    .map(|name| (name, &host.host)),
            ),
            Some(_) if let Some(seed) = &checked.object_facts.record_seed => {
                named_at(file, source, &seed.unreached)
            }
            _ => Default::default(),
        };
        checked
            .erased
            .unreached_declarations
            .extend(unreached.values().copied());
        // Every later reader of the inventory sees the reached program only, except source type
        // policy, which judges what is written.
        nodes = outside_removed(
            &nodes,
            &[],
            |node| unreached.contains_key(&node),
            &HashSet::default(),
        )
        .1;
        // Why the generic functions of the text are left out: each is lowered as a copy per
        // instance, whose facts come from the registration under that instance (`check_instances`),
        // and a registration that does not bind the function's type parameter cannot type its body.
        let generic = generic_functions(
            &nodes,
            file,
            source,
            instance
                .filter(|request| request.kind == super::InstanceKind::Function)
                .map(|request| request.declaration),
        );
        let templates = generic_templates(&nodes, file, instance, source);
        let methods = generic_methods(&nodes, source, instance);
        let generic_functions_left_out = !generic.is_empty() || instance.is_some();
        // `record_nodes` keeps the generic functions that `nodes` leaves out.
        let source_nodes = nodes;
        let (record_nodes, nodes) = outside_removed(
            &source_nodes,
            &appended_records,
            |node| templates.contains(&node) || methods.contains(&node),
            &generic,
        );
        let registered_nodes = if crate::site::active_instance_number().is_some() {
            instance_nodes(checker, &nodes, source, instance)
        } else {
            nodes.clone()
        };
        let mut function_declarations = Vec::new();
        let mut class_declarations = Vec::new();
        let mut enum_declarations = Vec::new();
        file.for_each_child(&mut |node| {
            if node.kind() == Kind::FunctionDeclaration
                && !unreached.contains_key(&node)
                && !generic.contains(&node)
            {
                function_declarations.push(node);
            }
            false
        });
        class_declarations.extend(
            nodes
                .iter()
                .copied()
                .filter(|node| node.kind() == Kind::ClassDeclaration && !templates.contains(node)),
        );
        // Why not only the file's own children: an enum in a function body is rewritten to its
        // constants like a top-level one, which needs the checker's record of its declaration.
        enum_declarations.extend(
            source_nodes
                .iter()
                .copied()
                .filter(|node| node.kind() == Kind::EnumDeclaration),
        );
        let module_declarations: Vec<_> = nodes
            .iter()
            .copied()
            .filter(|node| {
                node.kind() == Kind::VariableDeclaration
                    && super::module_evaluation::module_declaration(*node, file)
            })
            .collect();
        let declarations: Vec<_> = nodes
            .iter()
            .copied()
            .filter(|node| {
                node.kind() == Kind::MethodDeclaration
                    || (matches!(node.kind(), Kind::GetAccessor | Kind::SetAccessor)
                        && node
                            .parent()
                            .is_some_and(|parent| parent.kind() == Kind::ObjectLiteralExpression))
                    || (matches!(node.kind(), Kind::GetAccessor | Kind::SetAccessor)
                        && node
                            .parent()
                            .is_some_and(|parent| parent.kind() == Kind::ClassDeclaration))
            })
            .collect();
        let accessors: Vec<_> = nodes
            .iter()
            .copied()
            .filter(|node| matches!(node.kind(), Kind::GetAccessor | Kind::SetAccessor))
            .collect();
        let collect_fields = |candidates: &[P<Node>]| {
            candidates
                .iter()
                .copied()
                .filter(|node| {
                    node.kind() == Kind::PropertyDeclaration
                        || node.parent().is_some_and(|parent| {
                            tsrs_ast::is_parameter_property_declaration(*node, parent)
                        })
                })
                .filter_map(|node| {
                    let name = node.name()?;
                    let start = name.global_pos()?;
                    Some((node, tsrs_scanner::skip_trivia(source, start)))
                })
                .collect::<Vec<_>>()
        };
        let fields = collect_fields(&nodes);
        let all_fields = collect_fields(&source_nodes);
        Self {
            _member_reads: member_reads,
            installed_private_fields: Default::default(),
            evaluated: Default::default(),
            structural_arguments,
            text: source,
            registered_nodes,
            appended_records,
            generic_instance: instance.is_some(),
            nodes,
            record_nodes,
            source_nodes,
            written_nodes,
            function_declarations,
            class_declarations,
            all_fields,
            enum_declarations,
            module_declarations,
            declarations,
            left_out_functions: generic,
            generic_functions_left_out,
            fields,
            accessors,
            assigned: std::cell::OnceCell::new(),
            source_positions: std::cell::OnceCell::new(),
            positions: std::cell::OnceCell::new(),
            source_set: std::cell::OnceCell::new(),
            references: std::cell::OnceCell::new(),
            returns: std::cell::OnceCell::new(),
        }
    }

    /// `source_nodes` with the place of each. Why not a search of the list: each function and
    /// callback asks for the nodes that follow it.
    pub fn ordered_source(&self) -> Ordered<'_> {
        Ordered::new(&self.source_nodes, &self.source_positions)
    }

    /// `nodes` with the place of each. Why apart from `ordered_source`: a function this
    /// registration leaves out is not found here, which a caller takes as unknown.
    pub fn ordered_nodes(&self) -> Ordered<'_> {
        Ordered::new(&self.nodes, &self.positions)
    }

    /// `source_nodes` as a set. Why not a scan of the list: a call asks about every callee it
    /// resolves.
    pub fn source_set(&self) -> &HashSet<P<Node>> {
        self.source_set
            .get_or_init(|| self.source_nodes.iter().copied().collect())
    }

    /// Several captured bindings can ask about every entrance of the
    /// same owner. Index the source once within this checker registration.
    pub fn references(&self, checker: &mut Checker) -> &SymbolReferences {
        self.references
            .get_or_init(|| reference_inventory(checker, &self.source_nodes, |_| {}))
    }

    /// `assigned_symbols` of `nodes`, computed once. Why kept here: every call registered asks for
    /// it, and each answer walks every node.
    pub fn assigned(&self, checker: &mut Checker) -> &HashSet<P<Node>> {
        self.assigned
            .get_or_init(|| assigned_symbols(checker, &self.nodes))
    }
}

/// The nodes of `nodes` that belong to the active instance: its declaration (for a copied scope,
/// the outermost function or statement around it, whose local bindings the scope reads), and each
/// call of the instantiated function elsewhere, whose target and arguments only this registration
/// resolves.
/// Why nothing else: the primary registration recorded the facts of the rest of the text, and
/// `merge_instance` drops what an instance finds there, so registering it again costs the whole
/// source once per instantiation.
fn instance_nodes(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    instance: Option<&InstanceRequest>,
) -> Vec<P<Node>> {
    let function = instance.filter(|request| request.kind == super::InstanceKind::Function);
    let around = instance
        .is_none()
        .then(|| {
            nodes
                .iter()
                .copied()
                .find(|node| in_active_instance(*node, source))
        })
        .flatten()
        .map(outermost_owner);
    let within = |node: P<Node>, outer: P<Node>| {
        node.global_end() <= outer.global_end() && node.global_pos() >= outer.global_pos()
    };
    let mut call: Option<P<Node>> = None;
    let mut registered = Vec::new();
    for &node in nodes {
        if in_active_instance(node, source) || around.is_some_and(|outer| within(node, outer)) {
            registered.push(node);
            continue;
        }
        // `nodes` is in tree order, so the nodes of a call follow it.
        if let Some(outer) = call
            && within(node, outer)
        {
            registered.push(node);
            continue;
        }
        if let Some(request) = function
            && calls_declaration(checker, node, source, request)
        {
            call = Some(node);
            registered.push(node);
        }
    }
    registered
}

/// The outermost ancestor of `node` that is a member of a top-level class or a statement of the
/// file.
fn outermost_owner(node: P<Node>) -> P<Node> {
    let mut owner = node;
    let mut current = node;
    while let Some(parent) = current.parent() {
        match parent.kind() {
            Kind::SourceFile => {
                if current.kind() != Kind::ClassDeclaration {
                    owner = current;
                }
                break;
            }
            _ => {
                if parent.kind() == Kind::ClassDeclaration {
                    owner = current;
                }
                current = parent;
            }
        }
    }
    owner
}

/// Whether `node` lies in the declaration of the instance being registered.
pub(super) fn in_active_instance(node: P<Node>, source: &str) -> bool {
    node.global_pos()
        .zip(node.global_end())
        .is_some_and(|(start, end)| {
            !crate::site::outside_instance_body(tsrs_scanner::skip_trivia(source, start), end)
        })
}

/// Whether `node` calls the function `request` instantiates, by its checker symbol.
fn calls_declaration(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    request: &InstanceRequest,
) -> bool {
    let callee = match node.kind() {
        Kind::CallExpression => node.as_call_expression().expression(),
        Kind::TaggedTemplateExpression => node.as_tagged_template_expression().tag(),
        _ => return false,
    };
    callee.kind() == Kind::Identifier
        && checker
            .get_symbol_at_location_exported(callee)
            .is_some_and(|symbol| {
                symbol.declarations().iter().any(|declaration| {
                    declaration
                        .name()
                        .and_then(|name| name.global_pos())
                        .is_some_and(|start| {
                            tsrs_scanner::skip_trivia(source, start) == request.declaration.0
                        })
                })
            })
}
