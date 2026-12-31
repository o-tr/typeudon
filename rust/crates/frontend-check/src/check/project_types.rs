//! Build project shapes before registering declaration and expression uses.
use super::*;
use super::{
    host_registry::HostRegistry,
    registration::SymbolAt,
    source::{LocalBindingUses, SourceInventory},
};
use crate::files::GlobalPosition as _;

pub type ClassShape = (P<Node>, P<Type>, ShapeId);

pub struct ProjectTypes {
    pub source_shapes: Vec<ClassShape>,
    /// The project class each project class extends, by declaration, for the hierarchies the
    /// class table admits.
    pub class_bases: Vec<(P<Node>, P<Node>)>,
    pub layouts: Vec<(P<Node>, ShapeId)>,
    pub parents: HashMap<ShapeId, (P<Node>, ShapeId)>,
    pub admitted_hierarchy: hierarchy::AdmittedHierarchy,
    pub records: records::Records,
    pub views: views::Views,
    pub native_array_targets: native_arrays::Targets,
    pub typed_array_targets: typed_arrays::Targets,
    pub function_tags: function_tags::Tags,
}
struct ClassLayout {
    viewed_bases: Vec<P<Node>>,
    class_bases: Vec<(P<Node>, P<Node>)>,
}
/// Finds the declaration node of an instance kind at the authored offset.
fn declaration_node(
    input: &SourceInventory,
    source: &str,
    offset: SourceOffset,
    kind: super::InstanceKind,
) -> Option<P<Node>> {
    let kind_node = match kind {
        super::InstanceKind::Class => Kind::ClassDeclaration,
        super::InstanceKind::Interface => Kind::InterfaceDeclaration,
        super::InstanceKind::Method => Kind::MethodDeclaration,
        super::InstanceKind::Function => Kind::FunctionDeclaration,
    };
    input.source_nodes.iter().copied().find(|node| {
        node.kind() == kind_node
            && node
                .name()
                .and_then(|name| name.global_pos())
                .map(|pos| SourceOffset(tsrs_scanner::skip_trivia(source, pos)))
                == Some(offset)
    })
}

/// Finds the source use node that materializes a concrete instantiation type.
fn instance_use_node(
    input: &SourceInventory,
    source: &str,
    offset: SourceOffset,
    kind: super::InstanceUseKind,
) -> Option<P<Node>> {
    let kind_node = match kind {
        super::InstanceUseKind::TypeReference => Kind::TypeReference,
        super::InstanceUseKind::NewExpression => Kind::NewExpression,
        super::InstanceUseKind::Heritage => Kind::ExpressionWithTypeArguments,
    };
    let matches_offset = |node: &P<Node>| {
        node.global_pos()
            .map(|pos| tsrs_scanner::skip_trivia(source, pos))
            == Some(offset.0)
    };
    input
        .source_nodes
        .iter()
        .copied()
        .find(|node| node.kind() == kind_node && matches_offset(node))
        .or_else(|| {
            input.source_nodes.iter().copied().find(|node| {
                matches!(
                    node.kind(),
                    Kind::TypeReference | Kind::NewExpression | Kind::ExpressionWithTypeArguments
                ) && matches_offset(node)
            })
        })
}

type ViewBaseMap = HashMap<crate::hir::ViewId, Vec<(P<Node>, crate::hir::ViewId)>>;
/// The instantiated types that the `implements` clauses of each construction of a class name.
pub(super) type ImplementedTypes = HashMap<ShapeId, Vec<P<Type>>>;
type TypeBaseMap = HashMap<P<Type>, Vec<P<Type>>>;

/// The checked occurrence and enclosing copy determine the parent, even for a fixed argument.
type Heritage = HashMap<(P<Node>, u32), (P<Node>, ShapeId)>;

/// The concrete class and interface types an instantiation environment names.
struct InstanceTypes {
    layouts: Vec<(P<Node>, ShapeId)>,
    heritage: Heritage,
    class_entries: Vec<ClassShape>,
    interface_entries: Vec<(P<Node>, P<Type>, crate::hir::ViewId)>,
    interface_types: HashMap<u32, Vec<P<Type>>>,
    classes: Vec<(P<Type>, ShapeId)>,
    own_type: Option<(super::InstanceKind, P<Node>, P<Type>)>,
    own_shape: Option<ClassShape>,
}

/// The instances an environment names, by the template each is of.
type TemplateItems<'a> =
    HashMap<(SourceOffset, super::InstanceKind), Vec<&'a super::TemplateInstance>>;

fn environment_item_for_type<'a>(
    checker: &mut Checker,
    source: &str,
    items: &TemplateItems<'a>,
    ty: P<Type>,
) -> Option<&'a super::TemplateInstance> {
    if ty.flags() != tsrs_checker::TypeFlags::Object {
        return None;
    }
    let symbol = ty
        .target()
        .and_then(|target| target.symbol())
        .or_else(|| ty.symbol())?;
    let declarations = symbol.declarations();
    let [declaration] = declarations else {
        return None;
    };
    let kind = match declaration.kind() {
        Kind::ClassDeclaration => super::InstanceKind::Class,
        Kind::InterfaceDeclaration => super::InstanceKind::Interface,
        _ => return None,
    };
    let name = declaration.name()?;
    let name_start = name.global_pos()?;
    let declaration_offset = SourceOffset(tsrs_scanner::skip_trivia(source, name_start));
    // Spelling the arguments formats a type; most declared types are no template's.
    let instances = items.get(&(declaration_offset, kind))?;
    let arguments: Vec<String> = if ty
        .object_flags()
        .intersects(tsrs_checker::ObjectFlags::Reference)
    {
        crate::type_arguments(checker, ty)
            .iter()
            .map(|argument| super::canonical_type_key(&super::full_type_text(checker, *argument)))
            .collect()
    } else {
        Vec::new()
    };
    instances
        .iter()
        .copied()
        .find(|item| item.arguments == arguments)
}

/// The first entry of each template among those of an environment, which the other types that
/// spell the same arguments join.
struct KnownTemplates<V> {
    first: HashMap<P<Node>, (P<Type>, V, Option<String>)>,
    types: HashSet<P<Type>>,
}

impl<V: Copy> KnownTemplates<V> {
    fn new(entries: &[(P<Node>, P<Type>, V)]) -> Self {
        let mut known = Self {
            first: HashMap::default(),
            types: HashSet::default(),
        };
        for &(template, ty, value) in entries {
            known.add(template, ty, value);
        }
        known
    }

    fn add(&mut self, template: P<Node>, ty: P<Type>, value: V) {
        self.first.entry(template).or_insert((ty, value, None));
        self.types.insert(ty);
    }

    /// The value of the template of `declaration`, when `ty` is spelled as its first type.
    // Why the spelling of the first type is kept: every use of the template is compared with it.
    fn alike(&mut self, checker: &mut Checker, declaration: P<Node>, ty: &str) -> Option<V> {
        let (first, value, text) = self.first.get_mut(&declaration)?;
        let text = text.get_or_insert_with(|| super::full_type_text(checker, *first));
        (text == ty).then_some(*value)
    }
}

impl InstanceTypes {
    #[allow(clippy::too_many_arguments)]
    fn collect(
        checker: &mut Checker,
        input: &SourceInventory,
        source: &str,
        environment: &super::InstanceEnvironment,
        instance_request: Option<&super::InstanceRequest>,
        instance_arguments: &[P<Type>],
        read_nodes: &[P<Node>],
        decisions: &mut layout_decisions::LayoutDecisions,
    ) -> Self {
        let active_instance = crate::site::active_instance_number();
        let own_declaration = instance_request
            .filter(|request| {
                matches!(
                    request.kind,
                    super::InstanceKind::Class | super::InstanceKind::Interface
                )
            })
            .and_then(|request| {
                declaration_node(input, source, request.declaration, request.kind)
                    .map(|node| (request.kind, node))
            });
        let own_type = own_declaration.and_then(|(kind, node)| {
            if instance_arguments.len() != node.type_parameters().len() {
                return None;
            }
            let symbol = checker.get_symbol_at_location_exported(node.name()?)?;
            let target = checker.get_declared_type_of_symbol_exported(symbol);
            Some((
                kind,
                node,
                checker.create_type_reference(target, instance_arguments),
            ))
        });
        let mut layouts = Vec::new();
        let mut heritage = HashMap::default();
        let mut env_class_entries: Vec<ClassShape> = Vec::new();
        let mut env_interface_entries: Vec<(P<Node>, P<Type>, crate::hir::ViewId)> = Vec::new();
        let mut interface_instance_types: HashMap<u32, Vec<P<Type>>> = HashMap::default();
        let mut instance_classes: Vec<(P<Type>, ShapeId)> = Vec::new();
        for item in &environment.items {
            let Some(node) = declaration_node(input, source, item.declaration, item.kind) else {
                continue;
            };
            let id = crate::site::shift_offset(item.declaration.0, item.instance);
            if item.kind == InstanceKind::Class {
                layouts.push((node, ShapeId(id)));
            }
            let mut types = Vec::new();
            for use_ in &item.uses {
                if item.kind == InstanceKind::Class
                    && use_.kind == InstanceUseKind::Heritage
                    && let Some(enclosing) = use_.enclosing
                    && let Some(entry) = instance_use_node(input, source, use_.offset, use_.kind)
                {
                    heritage.insert((entry, enclosing), (node, ShapeId(id)));
                }
                if let Some(enclosing) = use_.enclosing
                    && active_instance != Some(enclosing)
                {
                    continue;
                }
                let Some(use_node) = instance_use_node(input, source, use_.offset, use_.kind)
                else {
                    continue;
                };
                let ty = match use_node.kind() {
                    Kind::TypeReference | Kind::ExpressionWithTypeArguments => {
                        checker.get_type_from_type_node_exported(use_node)
                    }
                    _ => crate::check::element_types::type_at(checker, use_node),
                };
                if ty.flags() == tsrs_checker::TypeFlags::Object
                    && ty
                        .object_flags()
                        .intersects(tsrs_checker::ObjectFlags::Reference)
                {
                    types.push(ty);
                }
            }
            if let Some((kind, own_node, own_ty)) = &own_type
                && *kind == item.kind
                && *own_node == node
                && active_instance == Some(item.instance)
            {
                types.push(*own_ty);
            }
            match item.kind {
                InstanceKind::Class => {
                    for ty in types {
                        let shape = ShapeId(id);
                        env_class_entries.push((node, ty, shape));
                        instance_classes.push((ty, shape));
                    }
                }
                InstanceKind::Interface => {
                    for ty in types {
                        interface_instance_types
                            .entry(item.instance)
                            .or_default()
                            .push(ty);
                        env_interface_entries.push((node, ty, crate::hir::ViewId(id)));
                    }
                }
                _ => {}
            }
        }
        let mut extra_class_types = Vec::new();
        Self::merge_extra_types(
            checker,
            input,
            source,
            environment,
            &mut env_class_entries,
            &mut env_interface_entries,
            &mut interface_instance_types,
            &mut extra_class_types,
            read_nodes,
            decisions,
        );
        instance_classes.extend(extra_class_types);
        let own_shape = own_type.and_then(|(kind, node, ty)| {
            let request = instance_request?;
            let shape = ShapeId(crate::site::shift_offset(
                request.declaration.0,
                active_instance?,
            ));
            (kind == InstanceKind::Class).then_some((node, ty, shape))
        });
        if let Some(entry) = own_shape
            && !env_class_entries.contains(&entry)
        {
            env_class_entries.push(entry);
            instance_classes.push((entry.1, entry.2));
        }
        Self {
            layouts,
            heritage,
            class_entries: env_class_entries,
            interface_entries: env_interface_entries,
            interface_types: interface_instance_types,
            classes: instance_classes,
            own_type,
            own_shape,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn merge_extra_types(
        checker: &mut Checker,
        input: &SourceInventory,
        source: &str,
        environment: &super::InstanceEnvironment,
        env_class_entries: &mut Vec<ClassShape>,
        env_interface_entries: &mut Vec<(P<Node>, P<Type>, crate::hir::ViewId)>,
        interface_instance_types: &mut HashMap<u32, Vec<P<Type>>>,
        extra_class_types: &mut Vec<(P<Type>, ShapeId)>,
        read_nodes: &[P<Node>],
        decisions: &mut layout_decisions::LayoutDecisions,
    ) {
        // Every type matched below is an instantiation of a template the environment lists.
        if environment.items.is_empty()
            && env_class_entries.is_empty()
            && env_interface_entries.is_empty()
        {
            return;
        }
        let mut classes = KnownTemplates::new(env_class_entries);
        let mut interfaces = KnownTemplates::new(env_interface_entries);
        let mut items = TemplateItems::default();
        for item in &environment.items {
            items
                .entry((item.declaration, item.kind))
                .or_default()
                .push(item);
        }
        let mut template_nodes = HashMap::default();
        let mut instantiated = HashSet::default();
        for node in read_nodes {
            let ty = match node.kind() {
                Kind::TypeReference => checker.get_type_from_type_node_exported(*node),
                Kind::ExpressionWithTypeArguments => {
                    crate::check::element_types::type_at(checker, *node)
                }
                _ if tsrs_ast::is_expression_node(*node) => {
                    crate::check::element_types::type_at(checker, *node)
                }
                _ => continue,
            };
            if ty.flags() != tsrs_checker::TypeFlags::Object {
                continue;
            }
            if ty
                .object_flags()
                .intersects(tsrs_checker::ObjectFlags::Reference)
                && instantiated.insert(ty)
            {
                decisions.keep(*node);
            }
            let symbol = ty
                .target()
                .and_then(|target| target.symbol())
                .or_else(|| ty.symbol());
            let Some(symbol) = symbol else {
                continue;
            };
            let declarations = symbol.declarations();
            let [declaration] = declarations else {
                continue;
            };
            let declaration = *declaration;
            // Why only a template's type is spelled: spelling formats the whole type, and most
            // declared types are no template's.
            let ty_text = (classes.first.contains_key(&declaration)
                || interfaces.first.contains_key(&declaration))
            .then(|| super::full_type_text(checker, ty));
            let mut mapped = false;
            if let Some(ty_text) = &ty_text {
                if let Some(shape) = classes.alike(checker, declaration, ty_text) {
                    mapped = true;
                    if !classes.types.contains(&ty) {
                        extra_class_types.push((ty, shape));
                        env_class_entries.push((declaration, ty, shape));
                        classes.add(declaration, ty, shape);
                    }
                }
                if !mapped && let Some(view) = interfaces.alike(checker, declaration, ty_text) {
                    mapped = true;
                    if !interfaces.types.contains(&ty) {
                        env_interface_entries.push((declaration, ty, view));
                        interfaces.add(declaration, ty, view);
                        interface_instance_types
                            .entry(view.0 >> crate::site::INSTANCE_SHIFT)
                            .or_default()
                            .push(ty);
                    }
                }
            }
            if !mapped && let Some(item) = environment_item_for_type(checker, source, &items, ty) {
                let Some(node) = *template_nodes
                    .entry((item.declaration, item.kind))
                    .or_insert_with(|| {
                        declaration_node(input, source, item.declaration, item.kind)
                    })
                else {
                    continue;
                };
                let id = crate::site::shift_offset(item.declaration.0, item.instance);
                match item.kind {
                    super::InstanceKind::Class => {
                        if !classes.types.contains(&ty) {
                            let shape = ShapeId(id);
                            extra_class_types.push((ty, shape));
                            env_class_entries.push((node, ty, shape));
                            classes.add(node, ty, shape);
                        }
                    }
                    super::InstanceKind::Interface if !interfaces.types.contains(&ty) => {
                        env_interface_entries.push((node, ty, crate::hir::ViewId(id)));
                        interfaces.add(node, ty, crate::hir::ViewId(id));
                        interface_instance_types
                            .entry(item.instance)
                            .or_default()
                            .push(ty);
                    }
                    _ => {}
                }
            }
        }
    }
}

/// The class copy's own checked storage can require a record layout
/// even if none of its instances writes a concrete record value.
fn class_instance_storage(
    checker: &mut Checker,
    own_type: Option<&(InstanceKind, P<Node>, P<Type>)>,
    fields: &[(P<Node>, u32)],
) -> Vec<P<Type>> {
    own_type
        .filter(|(kind, _, _)| *kind == InstanceKind::Class)
        .map(|(_, class, _)| {
            fields
                .iter()
                .map(|(field, _)| *field)
                .filter(|field| {
                    !field.modifier_flags().contains(ModifierFlags::Static)
                        && field.parent().is_some_and(|owner| {
                            owner == *class
                                || (owner.kind() == Kind::Constructor
                                    && owner.parent() == Some(*class))
                        })
                })
                .filter_map(|field| {
                    let symbol = checker.symbol_at(field.name()?)?;
                    Some(checker.get_type_of_symbol_exported(symbol))
                })
                .collect()
        })
        .unwrap_or_default()
}

fn collection_entries(host: &host_registry::HostRegistry) -> Vec<P<Node>> {
    host.library
        .maps
        .entries_declarations()
        .iter()
        .chain(host.library.sets.entries_declarations())
        .copied()
        .collect()
}

fn assign_function_collection_targets(
    tags: &mut function_tags::Tags,
    host: &host_registry::HostRegistry,
) {
    tags.map_targets = [
        host.core.map_target,
        host.core.readonly_map_target,
        host.core.weak_map_target,
    ];
    tags.keyed_targets = [
        host.core.map_target,
        host.core.readonly_map_target,
        host.core.set_target,
        host.core.readonly_set_target,
        host.core.weak_map_target,
    ];
}

fn class_origins(
    checker: &mut Checker,
    checked: &CheckedSource,
    classes: &[ClassShape],
) -> HashMap<P<Type>, usize> {
    classes
        .iter()
        .filter_map(|&(node, ty, _)| {
            let name = node.name()?;
            let (_, declaration) = source::authored_class_identifier(checker, name)?;
            if declaration != node || !nominal_behaviours::top_level(node) {
                return None;
            }
            let written = checked.generated.behaviour_classes.get(name.text())?;
            Some((ty, written.declaration_order?))
        })
        .collect()
}

impl ProjectTypes {
    /// The signatures of the function values, before the records are laid out.
    #[allow(clippy::too_many_arguments)]
    fn function_tags(
        checker: &mut Checker,
        input: &SourceInventory,
        host: &HostRegistry,
        checked: &mut CheckedSource,
        interface_views: &HashMap<P<Type>, crate::hir::ViewId>,
        local_uses: &LocalBindingUses<'_>,
        source_shapes: &[ClassShape],
        instance_request: Option<&super::InstanceRequest>,
        bound_types: &[P<Type>],
    ) -> Result<function_tags::Tags> {
        let source = input.text;
        // A method field's arrow is a method body, which no signature has to hold.
        let values = |nodes: &[P<Node>]| -> Vec<P<Node>> {
            let methods = &checked.project_calls.method_fields;
            nodes
                .iter()
                .copied()
                .filter(|node| {
                    // Nor is its written function type a value's.
                    !super::method_fields::is_arrow(source, methods, *node)
                        && !(node.kind() == Kind::FunctionType
                            && node.parent().is_some_and(|field| {
                                super::method_fields::is_field(source, methods, field)
                            }))
                })
                .collect()
        };
        let (own, own_source) = input.judged();
        let (value_nodes, value_source_nodes) = (values(own), values(own_source));
        let mut function_tags = function_tags::Tags::resolve(
            checker,
            &value_nodes,
            &value_source_nodes,
            &input.source_nodes,
            source,
            &host.library,
            checked.generated.regexp_prefix.is_some(),
            checked.generated.regexp_value_replace_fn.as_deref(),
            checked.generated.regexp_value_replace_all_fn.as_deref(),
            interface_views,
            input.generic_functions_left_out,
            instance_request.map(|request| request.kind),
            super::method_values::behaviour_base(&host.host.trusted),
            checked.object_facts.record_seed.as_ref(),
            bound_types,
        );
        assign_function_collection_targets(&mut function_tags, host);
        function_tags.check_uses(
            checker,
            local_uses,
            &host.library,
            input,
            checked,
            instance_request.is_none().then_some(source_shapes),
        )?;
        function_tags.demote(
            checker,
            own_source,
            source,
            &host.library,
            host.core.promise_symbol,
        )?;
        // Why the judged nodes: an instance demotes by those alone, and the program answers the rest.
        function_tags.check_typeof_values(checker, &value_nodes)?;
        Ok(function_tags)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn collect(
        program: &tsrs_compiler::Program,
        file: P<Node>,
        checker: &mut Checker,
        input: &SourceInventory,
        host: &HostRegistry,
        checked: &mut CheckedSource,
        metadata_error: &mut Option<anyhow::Error>,
        environment: &super::InstanceEnvironment,
        instance_request: Option<&super::InstanceRequest>,
        bound_types: &[P<Type>],
        held: &[held_iterators::Planned],
    ) -> Result<Self> {
        let nodes = &input.nodes;
        let remote_storage = host.native.remote_storage(checker, nodes)?;
        let source_nodes = &input.source_nodes;
        let class_declarations = &input.class_declarations;
        let fields = &input.fields;
        let trusted = &host.host.trusted;
        let udon_int = host.core.udon_int;
        let udon_float = host.core.udon_float;
        let udon_long = host.core.udon_long;
        let array_targets = host.core.array_targets;
        let source = input.text;
        // An Error subclass is an Error cell, so it has no record shape.
        let libraries: Vec<_> = program
            .get_source_files()
            .iter()
            .filter(|lib| program.is_source_file_default_library(lib.path()))
            .map(|lib| lib.as_node())
            .collect();
        let builtin_targets = builtins::authenticate(checker, &libraries, nodes, source, checked);
        // A copy asks about its own nodes and those that decided a layout or a view for the whole
        // text (`layout_decisions`).
        let mut decisions = layout_decisions::LayoutDecisions::default();
        let read = layout_decisions::ReadNodes::of(input, checked, instance_request.is_some());
        let mut instances = InstanceTypes::collect(
            checker,
            input,
            source,
            environment,
            instance_request,
            bound_types,
            &read.nodes,
            &mut decisions,
        );
        let (source_shapes, regexp_value_shape) =
            Self::class_shapes(checker, input, host, checked, &mut instances);
        let InstanceTypes {
            layouts,
            heritage,
            interface_entries: env_interface_entries,
            interface_types,
            classes: instance_classes,
            own_type,
            ..
        } = instances;
        Self::record_object_roles(checker, file, source_nodes, &source_shapes, checked);
        let (native_array_targets, typed_array_targets, array_like_view) =
            Self::array_targets(checker, &libraries, input, checked, host);
        // The class table carries only the hierarchies it admits; every other hierarchy is
        // refused with a diagnostic.
        let instance = instance_request.is_some();
        let hierarchy = hierarchy::admit(checker, checked, instance, input, host)?;
        let admitted_hierarchy = hierarchy::AdmittedHierarchy::of(&hierarchy);
        let class_layout = Self::record_class_layout(
            &layouts,
            checker,
            input,
            &source_shapes,
            host,
            checked,
            hierarchy,
            instance,
        )?;
        let (view_bases, env_type_bases, implemented) =
            Self::view_base_maps(input, source, environment, &interface_types);
        let mut classified = views::classify(
            checker,
            &read.nodes,
            nodes,
            &source_shapes,
            &class_layout.viewed_bases,
            source,
            checked,
            &env_interface_entries,
            &implemented,
            &view_bases,
            &env_type_bases,
            &mut decisions,
            read.carried.as_deref(),
        )?;
        let mut brands = vec![
            (host.core.udon_byte, ScalarKind::UdonByte),
            (udon_float, ScalarKind::Single),
            (host.core.udon_double, ScalarKind::Number),
            (udon_long, ScalarKind::UdonLong),
            (host.core.udon_uint, ScalarKind::UdonUInt),
            (host.core.udon_ulong, ScalarKind::UdonULong),
        ];
        let local_uses = LocalBindingUses::new(source_nodes);
        let function_tags = Self::function_tags(
            checker,
            input,
            host,
            checked,
            &classified.interface_views,
            &local_uses,
            &source_shapes,
            instance_request,
            bound_types,
        )?;
        // A closure signature's values are objects of a view, named before the records are laid
        // out so that a record that holds one is laid out with it.
        let function_views: Vec<_> = function_tags
            .view_declarations
            .iter()
            .map(|(written, start)| (crate::hir::ViewId(start.0), *written))
            .collect();
        for (ty, index) in &function_tags.views {
            let (_, start) = function_tags.view_declarations[*index];
            classified
                .interface_views
                .insert(*ty, crate::hir::ViewId(start.0));
        }
        // Named before the records too, for a record that holds the result of a `next()`.
        let held = held_iterators::register(checker, held, source, &mut classified.interface_views);
        brands.extend(
            function_tags
                .types
                .keys()
                .map(|ty| (Some(*ty), ScalarKind::Number)),
        );
        // Why also after a recorded refusal: a later pass refuses a record that lacks its view,
        // and that refusal would be reported in place of the recorded one.
        let local_views = local_stored_views::discover(
            checker,
            &local_uses,
            &read.nodes,
            &read.source_nodes,
            array_targets,
            source,
            &mut decisions,
        );
        let instance_storage = class_instance_storage(checker, own_type.as_ref(), fields);
        let class_origins = class_origins(checker, checked, &source_shapes);
        let mut records = match records::Records::collect(
            checker,
            &read.nodes,
            &read.record_nodes,
            source,
            udon_int,
            &brands,
            records::CollectionTargets {
                class_origins,
                structural_arguments: input.structural_arguments.clone(),
                instance_storage,
                type_arguments: bound_types.to_vec(),
                remote_storage,
                array: array_targets,
                map: host.core.map_target,
                readonly_map: host.core.readonly_map_target,
                set: host.core.set_target,
                readonly_set: host.core.readonly_set_target,
                weak_map: host.core.weak_map_target,
                collection_entries: collection_entries(host),
                builtin: builtin_targets,
                typed_array: typed_array_targets,
                native_array: native_array_targets,
                array_like: array_like_view,
                interface_views: classified.interface_views.clone(),
                regexp_match_arrays: host.library.regexp_match_arrays.clone(),
                regexp_groups_types: host.library.regexp_groups_types.clone(),
                regexp_string_iterators: host.library.regexp_string_iterators.clone(),
                regexp_declarations: host.library.regexp_declarations.clone(),
                regexp_value_shape,
                unwritten_unions: held_iterators::unions(&held),
                program: Some(records::ProgramNodes {
                    nodes: Rc::new(nodes.iter().copied().collect()),
                    record_nodes: Rc::new(input.record_nodes.iter().copied().collect()),
                }),
            },
            &source_shapes,
            &local_views,
            checked.object_facts.record_seed.as_ref(),
            &instance_classes,
            &env_interface_entries
                .iter()
                .map(|(_, ty, view)| (*ty, *view))
                .collect::<Vec<_>>(),
            &mut decisions,
        ) {
            Ok(records) => records,
            Err(error) => {
                metadata_error.get_or_insert(error);
                records::Records::default()
            }
        };
        checked.object_facts.declaration_order = std::mem::take(&mut records.declaration_order);
        records.native_types.clone_from(&host.native.native_types);
        records.inspector_serialize_field = trusted
            .iter()
            .filter(|(_, kind)| {
                matches!(
                    kind,
                    HostSymbol::SerializeField | HostSymbol::SubBehaviour | HostSymbol::Owner
                )
            })
            .map(|(declaration, _)| *declaration)
            .collect();
        variants::collect(
            checker,
            &local_uses,
            &read.source_nodes,
            &mut records,
            host,
            source,
            checked,
            &mut decisions,
        )?;
        literal_methods::collect(
            checker,
            nodes,
            &read.nodes,
            &mut decisions,
            &records,
            udon_int,
            source,
            checked,
        )?;
        // Before the views: a view reads which classes are kept to decide how a getter is answered.
        let parents = Self::class_parents(&class_layout.class_bases, &layouts, &heritage)?;
        checked
            .object_facts
            .class_extends
            .extend(parents.iter().map(|(&child, &(_, parent))| (child, parent)));
        let views = views::Views::collect(
            checker,
            views::ViewInputs {
                input,
                nodes: &read.nodes,
                decisions: &mut decisions,
                classes: &source_shapes,
                udon_int,
                array_targets,
                classified,
                function_views: &function_views,
                held: &held,
                stringify: &host.library.json_stringify_declarations,
            },
            &mut records,
            checked,
        )?;
        records.decisions = decisions.into();
        let kinds = (array_targets, udon_int, &source_shapes[..]);
        held_iterators::record(
            checker,
            &held,
            &records,
            &views.by_name,
            kinds,
            source,
            checked,
        );
        Self::record_data_classes(
            checker,
            class_declarations,
            &records,
            udon_int,
            source,
            checked,
        );
        Self::record_accessor_fields(&class_layout.class_bases, &layouts, source, checked);
        Self::record_class_member_facts(fields, &source_shapes, checked);
        Ok(Self {
            source_shapes,
            layouts,
            parents,
            class_bases: class_layout.class_bases,
            admitted_hierarchy,
            records,
            views,
            native_array_targets,
            typed_array_targets,
            function_tags,
        })
    }

    /// The native and typed array classes the source uses, and the proof of the `ArrayLike` view.
    fn array_targets(
        checker: &mut Checker,
        libraries: &[P<Node>],
        input: &SourceInventory,
        checked: &mut CheckedSource,
        host: &HostRegistry,
    ) -> (
        native_arrays::Targets,
        typed_arrays::Targets,
        array_like::View,
    ) {
        let (nodes, _) = input.judged();
        let source = input.text;
        let native_array_targets = native_arrays::authenticate(
            checker,
            &host.host.trusted,
            nodes,
            source,
            checked,
            &host.core,
        );
        let (typed_array_targets, typed_array_classes) =
            typed_arrays::authenticate_targets(checker, libraries);
        // The `ArrayLike` view is proven against the authenticated classes, over the whole
        // source as written: a caller in a discarded function spoils a parameter exactly as
        // a caller in a kept one does.
        let array_like_view = array_like::prove(
            checker,
            input,
            typed_array_targets,
            libraries,
            &host.library.array_lengths,
            checked
                .object_facts
                .record_seed
                .as_ref()
                .and_then(|seed| seed.array_like.as_deref()),
        );
        let typed_array_targets = typed_arrays::register(
            checker,
            typed_array_targets,
            &typed_array_classes,
            nodes,
            source,
            checked,
            host.core.array_targets,
            &array_like_view,
        );
        (native_array_targets, typed_array_targets, array_like_view)
    }

    /// The accessors each class reaches through its bases, by the shape of the class.
    fn record_accessor_fields(
        class_bases: &[(P<Node>, P<Node>)],
        layouts: &[(P<Node>, ShapeId)],
        source: &str,
        checked: &mut CheckedSource,
    ) {
        for (class, base) in class_bases {
            let ancestors = super::inheritance::above_in(class_bases, *base);
            let getter: fn(String) -> _ = crate::hir::MemberName::Property;
            let setter = crate::hir::MemberName::Setter;
            for (kind, member) in [(Kind::GetAccessor, getter), (Kind::SetAccessor, setter)] {
                for name in hierarchy::accessor_fields(*class, &ancestors, kind) {
                    let Some(start) = name.global_pos() else {
                        continue;
                    };
                    for shape in Self::declaration_shapes(layouts, *class) {
                        checked
                            .object_facts
                            .accessor_fields
                            .entry(shape)
                            .or_default()
                            .push((
                                member(name.text().to_string()),
                                SourceOffset(shape_member(
                                    shape,
                                    tsrs_scanner::skip_trivia(source, start),
                                )),
                            ));
                    }
                }
            }
        }
    }

    fn declaration_shapes(
        layouts: &[(P<Node>, ShapeId)],
        declaration: P<Node>,
    ) -> impl Iterator<Item = ShapeId> + '_ {
        layouts
            .iter()
            .filter_map(move |&(owner, shape)| (owner == declaration).then_some(shape))
    }

    fn source_class_bases(
        pairs: Vec<(P<Node>, P<Node>)>,
        layouts: &[(P<Node>, ShapeId)],
    ) -> Vec<(P<Node>, P<Node>)> {
        pairs
            .into_iter()
            .filter(|(class, base)| {
                layouts.iter().any(|(owner, _)| owner == class)
                    && (!base.type_parameters().is_empty()
                        || layouts.iter().any(|(owner, _)| owner == base))
            })
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn record_class_layout(
        layouts: &[(P<Node>, ShapeId)],
        checker: &mut Checker,
        input: &SourceInventory,
        source_shapes: &[ClassShape],
        host: &HostRegistry,
        checked: &mut CheckedSource,
        hierarchy: hierarchy::Hierarchy,
        instance: bool,
    ) -> Result<ClassLayout> {
        let source = input.text;
        Self::record_ordered_initializers(hierarchy.ordered_initializers, layouts, source, checked);
        let viewed = super::owner_references::prepared_views(
            checker,
            input,
            source_shapes,
            host,
            checked,
            hierarchy.viewed,
            !instance,
        )?;
        Self::record_static_extends(&hierarchy.pairs, source, checked);
        Ok(ClassLayout {
            viewed_bases: viewed,
            class_bases: Self::source_class_bases(hierarchy.pairs, layouts),
        })
    }

    fn record_ordered_initializers(
        initializers: Vec<(P<Node>, u32)>,
        layouts: &[(P<Node>, ShapeId)],
        source: &str,
        checked: &mut CheckedSource,
    ) {
        for (class, field) in initializers {
            for shape in Self::declaration_shapes(layouts, class) {
                let offset = tsrs_scanner::skip_trivia(source, field);
                checked
                    .object_facts
                    .ordered_initializers
                    .entry(shape)
                    .or_default()
                    .insert(SourceOffset(shape_member(shape, offset)));
            }
        }
    }

    fn class_parents(
        class_bases: &[(P<Node>, P<Node>)],
        layouts: &[(P<Node>, ShapeId)],
        heritage: &Heritage,
    ) -> Result<HashMap<ShapeId, (P<Node>, ShapeId)>> {
        let mut parents = HashMap::default();
        for &(class, base) in class_bases {
            for shape in Self::declaration_shapes(layouts, class) {
                let parent = if base.type_parameters().is_empty() {
                    Self::declaration_shapes(layouts, base).next()
                } else {
                    let instance = crate::site::InstancePosition::from_oxc(shape.0).instance;
                    super::inheritance::extends_clause(class)
                        .and_then(|entry| heritage.get(&(entry, instance)))
                        .filter(|(owner, _)| *owner == base)
                        .map(|(_, shape)| *shape)
                };
                let Some(parent) = parent else {
                    typeudon_hir::bail_unsupported!(
                        "generic heritage requires a checked concrete parent instance"
                    );
                };
                parents.insert(shape, (base, parent));
            }
        }
        Ok(parents)
    }

    fn merge_source_shapes(
        mut source_shapes: Vec<ClassShape>,
        env_class_entries: &[ClassShape],
    ) -> Vec<ClassShape> {
        for entry in env_class_entries {
            if !source_shapes
                .iter()
                .any(|(node, ty, shape)| *node == entry.0 && *ty == entry.1 && *shape == entry.2)
            {
                source_shapes.push(*entry);
            }
        }
        source_shapes
    }

    fn record_static_extends(
        pairs: &[(P<Node>, P<Node>)],
        source: &str,
        checked: &mut CheckedSource,
    ) {
        for (class, base) in pairs {
            if let (Some(class), Some(base)) = (class.name(), base.name())
                && let (Some(class), Some(base)) = (class.global_pos(), base.global_pos())
            {
                checked.object_facts.static_extends.insert(
                    ShapeId(crate::site::checker_offset(tsrs_scanner::skip_trivia(
                        source, class,
                    ))),
                    ShapeId(crate::site::checker_offset(tsrs_scanner::skip_trivia(
                        source, base,
                    ))),
                );
            }
        }
    }

    fn view_base_maps(
        input: &SourceInventory,
        source: &str,
        environment: &super::InstanceEnvironment,
        interface_types: &HashMap<u32, Vec<P<Type>>>,
    ) -> (ViewBaseMap, TypeBaseMap, ImplementedTypes) {
        let mut implemented = ImplementedTypes::default();
        let mut view_bases: ViewBaseMap = HashMap::default();
        let mut env_type_bases: TypeBaseMap = HashMap::default();
        for inner in environment
            .items
            .iter()
            .filter(|item| item.kind == InstanceKind::Interface)
        {
            let inner_view = crate::hir::ViewId(crate::site::shift_offset(
                inner.declaration.0,
                inner.instance,
            ));
            for use_ in &inner.uses {
                let Some(outer_number) = use_.enclosing else {
                    continue;
                };
                let Some(outer) = environment
                    .items
                    .iter()
                    .find(|item| item.instance == outer_number)
                else {
                    continue;
                };
                let Some(outer_node) =
                    declaration_node(input, source, outer.declaration, outer.kind)
                else {
                    continue;
                };
                // A class implements clause may be a type reference in the checker.
                // Only a use at the clause itself establishes a heritage edge.
                if !super::inheritance::clause_entries(outer_node)
                    .into_iter()
                    .any(|(_, reference)| {
                        reference
                            .global_pos()
                            .map(|pos| SourceOffset(tsrs_scanner::skip_trivia(source, pos)))
                            == Some(use_.offset)
                    })
                {
                    continue;
                };
                if outer.kind == InstanceKind::Class {
                    let shape = ShapeId(crate::site::shift_offset(
                        outer.declaration.0,
                        outer.instance,
                    ));
                    implemented.entry(shape).or_default().extend(
                        interface_types
                            .get(&inner.instance)
                            .into_iter()
                            .flatten()
                            .copied(),
                    );
                    continue;
                }
                let Some(inner_node) =
                    declaration_node(input, source, inner.declaration, inner.kind)
                else {
                    continue;
                };
                let outer_view = crate::hir::ViewId(crate::site::shift_offset(
                    outer.declaration.0,
                    outer.instance,
                ));
                view_bases
                    .entry(outer_view)
                    .or_default()
                    .push((inner_node, inner_view));
                if let (Some(outer_types), Some(inner_types)) = (
                    interface_types.get(&outer.instance),
                    interface_types.get(&inner.instance),
                ) {
                    for &outer_ty in outer_types {
                        env_type_bases
                            .entry(outer_ty)
                            .or_default()
                            .extend(inner_types.iter().copied());
                    }
                }
            }
        }
        (view_bases, env_type_bases, implemented)
    }

    /// Record the instance fields of each project class, with their names and
    /// symbol offsets, for the class table's views.
    fn record_class_member_facts(
        fields: &[(P<Node>, u32)],
        source_shapes: &[ClassShape],
        checked: &mut CheckedSource,
    ) {
        for &(field, identity) in fields {
            if field.modifier_flags().contains(ModifierFlags::Static) {
                continue;
            }
            let Some(name) = field.name().and_then(class_keys::member_name) else {
                continue;
            };
            let Some(owner) = std::iter::successors(field.parent(), |parent| parent.parent())
                .find(|node| node.kind() == Kind::ClassDeclaration)
            else {
                continue;
            };
            let Some((_, _, shape)) = source_shapes.iter().find(|(class, _, _)| *class == owner)
            else {
                continue;
            };
            let entry = checked.object_facts.class_fields.entry(*shape).or_default();
            if !entry.iter().any(|(known, _)| known == name) {
                entry.push((
                    name.to_owned(),
                    SourceOffset(crate::site::checker_offset(identity)),
                ));
            }
        }
    }

    fn class_shapes(
        checker: &mut Checker,
        input: &SourceInventory,
        host: &HostRegistry,
        checked: &CheckedSource,
        instances: &mut InstanceTypes,
    ) -> (Vec<ClassShape>, Option<ShapeId>) {
        let source_shapes = Self::source_shapes(
            checker,
            &input.class_declarations,
            input.text,
            checked,
            &host.native.retained_handles.handles,
            instances.own_shape,
        );
        let layouts = &mut instances.layouts;
        // A parent reached only through another template may have no reference
        // type in this checker. Its layout still participates in construction.
        for &(class, _, shape) in &source_shapes {
            if !layouts.contains(&(class, shape)) {
                layouts.push((class, shape));
            }
        }
        layouts.sort_by_key(|(_, shape)| crate::site::text_offset(shape.0));
        let source_shapes = Self::merge_source_shapes(source_shapes, &instances.class_entries);
        let regexp_value_shape = checked
            .generated
            .regexp_value_class
            .as_deref()
            .and_then(|name| {
                source_shapes.iter().find_map(|(class, _, shape)| {
                    class
                        .name()
                        .is_some_and(|class_name| class_name.text() == name)
                        .then_some(*shape)
                })
            });
        (source_shapes, regexp_value_shape)
    }

    /// The project classes that have a record shape, with their declared type and shape identity.
    fn source_shapes(
        checker: &mut Checker,
        class_declarations: &[P<Node>],
        source: &str,
        checked: &CheckedSource,
        retained_handles: &HashSet<P<Node>>,
        own_class: Option<ClassShape>,
    ) -> Vec<ClassShape> {
        let mut source_shapes = Vec::new();
        for class in class_declarations {
            // A retained behaviour declaration has a handle as its value
            // domain, not an ordinary record shape. Its body/class hierarchy
            // remains available through the separate checked class table.
            if retained_handles.contains(class) {
                continue;
            }
            if let Some((own_node, own_ty, own_shape)) = own_class
                && *class == own_node
            {
                source_shapes.push((own_node, own_ty, own_shape));
                continue;
            }
            if !records::is_data_class(*class)
                && class.type_parameters().is_empty()
                && let Some(name) = class.name()
                && name.kind() == Kind::Identifier
                && let Some(symbol) = checker.get_symbol_at_location_exported(name)
                && symbol.declarations() == [*class]
                && let Some(start) = name.global_pos()
                && !checked
                    .object_facts
                    .error_subclasses
                    .contains(&SourceOffset(tsrs_scanner::skip_trivia(source, start)))
            {
                source_shapes.push((
                    *class,
                    checker.get_declared_type_of_symbol_exported(symbol),
                    ShapeId(crate::site::checker_offset(tsrs_scanner::skip_trivia(
                        source, start,
                    ))),
                ));
            }
        }
        source_shapes
    }

    /// Records which shapes are named by signatures, variables and constructions of the source.
    fn record_object_roles(
        checker: &mut Checker,
        file: P<Node>,
        source_nodes: &[P<Node>],
        source_shapes: &[ClassShape],
        checked: &mut CheckedSource,
    ) {
        // Class roles are source facts, independent of whether an unreferenced
        // callable needs a runtime body. Preserve the exact object-carrier rule
        // without requiring unsupported discarded signatures to lower.
        file.for_each_child(&mut |declaration| {
            if declaration.kind() == Kind::FunctionDeclaration {
                let signature = checker.get_signature_from_declaration_exported(declaration);
                let mut types = vec![checker.get_return_type_of_signature_exported(signature)];
                types.extend(signature.parameters().iter().map(|parameter| {
                    crate::check::element_types::symbol_type(checker, *parameter)
                }));
                for ty in types {
                    if let Some((_, _, shape)) = source_shapes
                        .iter()
                        .find(|(_, expected, _)| *expected == ty)
                    {
                        checked.object_facts.source_object_shapes.insert(*shape);
                    }
                }
            }
            false
        });
        // The classes with a field initializer that reads `this.name` of a field declared at or
        // after the initializer's own field.
        let mut forward_readers = Vec::new();
        for node in source_nodes {
            if node.kind() != Kind::PropertyAccessExpression {
                continue;
            }
            let access = node.as_property_access_expression();
            if access.expression().kind() != Kind::ThisKeyword {
                continue;
            }
            let mut initialized = node.parent();
            while let Some(parent) = initialized
                && parent.kind() != Kind::PropertyDeclaration
                && !tsrs_ast::is_function_like(parent)
                && parent.kind() != Kind::ClassDeclaration
            {
                initialized = parent.parent();
            }
            let Some(owner) = initialized.filter(|owner| owner.kind() == Kind::PropertyDeclaration)
            else {
                continue;
            };
            if let Some(symbol) = checker.get_symbol_at_location_exported(access.name())
                && let [read] = symbol.declarations()
                && read.kind() == Kind::PropertyDeclaration
                && read.parent() == owner.parent()
                && read.pos() >= owner.pos()
                && let Some(class) = owner.parent()
            {
                forward_readers.push(class);
            }
        }
        for node in source_nodes {
            if matches!(
                node.kind(),
                Kind::VariableDeclaration | Kind::BindingElement
            ) && let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier)
                && let Some(symbol) = checker.get_symbol_at_location_exported(name)
                && let Some((_, _, shape)) = source_shapes.iter().find(|(_, expected, _)| {
                    *expected == crate::check::element_types::symbol_type(checker, symbol)
                })
            {
                checked.object_facts.source_object_shapes.insert(*shape);
            }
            if node.kind() == Kind::NewExpression
                && let Some(callee) = node
                    .expression()
                    .filter(|callee| callee.kind() == Kind::Identifier)
                && let Some(symbol) = checker.get_symbol_at_location_exported(callee)
                && let [class] = symbol.declarations()
                && let Some((_, _, shape)) = source_shapes.iter().find(|(owner, expected, _)| {
                    owner == class
                        && crate::check::element_types::type_at(checker, *node) == *expected
                })
            {
                // Role evidence does not grant a runtime constructor capability.
                // Live construction still goes through signature authentication.
                checked
                    .object_facts
                    .source_constructed_shapes
                    .insert(*shape);
                // Why not for a class that reads a later field in an initializer: the read is
                // `undefined`, which no Ready field of the declared type can hold, so the shape
                // would refuse a class whose discarded construction compiled before.
                if !forward_readers.contains(class) {
                    checked.object_facts.source_object_shapes.insert(*shape);
                }
            }
        }
    }

    /// Records the data classes whose declared type has a record layout.
    fn record_data_classes(
        checker: &mut Checker,
        class_declarations: &[P<Node>],
        records: &records::Records,
        udon_int: Option<P<Type>>,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        for class in class_declarations {
            if records::is_data_class(*class)
                && let Some(name) = class.name()
                && let Some(symbol) = checker.get_symbol_at_location_exported(name)
                && let Some(start) = name.global_pos()
            {
                let ty = checker.get_declared_type_of_symbol_exported(symbol);
                if records.shape(checker, ty, udon_int).is_some() {
                    checked
                        .object_facts
                        .record_classes
                        .insert(SourceOffset(tsrs_scanner::skip_trivia(source, start)));
                }
            }
        }
    }
}

impl ProjectTypes {
    /// Neither a polymorphic this type nor a super type identifies the lexical copy.
    pub fn lexical_receiver(
        &self,
        source: &str,
        expression: P<Node>,
    ) -> Option<(P<Node>, ShapeId)> {
        let super::this_binding::This::Instance { class, .. } =
            super::this_binding::this_at(expression)
        else {
            return None;
        };
        let start = class.name()?.global_pos()?;
        let shape = ShapeId(crate::site::checker_offset(tsrs_scanner::skip_trivia(
            source, start,
        )));
        self.layouts
            .contains(&(class, shape))
            .then_some((class, shape))
    }

    /// Inherited declarations belong to the copy of their owner on this receiver's path.
    pub fn member_shape(
        &self,
        mut class: P<Node>,
        mut shape: ShapeId,
        declaration: P<Node>,
    ) -> Option<ShapeId> {
        let owner = super::inheritance::member_declaring_owner(declaration)?;
        while owner != class {
            (class, shape) = *self.parents.get(&shape)?;
        }
        Some(shape)
    }

    /// Whether `member_owner` is `class` or a class that `class` extends, through project classes.
    pub fn declares_for(&self, class: P<Node>, member_owner: Option<P<Node>>) -> bool {
        super::inheritance::above_in(&self.class_bases, class)
            .iter()
            .any(|&class| Some(class) == member_owner)
    }
}
