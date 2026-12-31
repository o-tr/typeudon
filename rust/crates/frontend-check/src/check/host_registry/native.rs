//! Authentication of the native classes, their constructors and their members.
use super::*;

impl HostRegistry {
    /// The capability a `constructor` member of a native class of `kind` provides, if any.
    fn native_constructor_capability(
        core: &CoreDeclarations,
        native_types: &[(P<Type>, NativeKind)],
        host_enums: &[(P<Type>, HostEnum)],
        checker: &mut Checker,
        kind: NativeKind,
        member: P<Node>,
    ) -> Option<NativeConstructor> {
        match kind {
            NativeKind::Vector3 => Some(NativeConstructor::Vector3),
            NativeKind::Vector2 => Some(NativeConstructor::Vector2),
            NativeKind::List => Some(NativeConstructor::List),
            NativeKind::Dictionary => Some(NativeConstructor::Dictionary),
            NativeKind::External(class) => {
                external_constructor(checker, core, native_types, class, member)
            }
            NativeKind::Token => {
                let signature = checker.get_signature_from_declaration_exported(member);
                match signature.parameters() {
                    [parameter] => {
                        let ty = crate::check::element_types::symbol_type(checker, *parameter);
                        if let Some((_, domain)) =
                            host_enums.iter().find(|(declared, _)| *declared == ty)
                        {
                            let owner = kind.udon_type();
                            let signature =
                                typeudon_externs::signature(owner, "ctor", &[domain.udon], owner);
                            typeudon_externs::KnownExtern::of(&signature)?;
                            return Some(NativeConstructor::TokenEnum(domain.clone().intern()));
                        }
                        match ty.flags() {
                            // `boolean` is the union `true | false`, so its flags are not
                            // exactly `Boolean`.
                            flags if flags.contains(TypeFlags::Boolean) => {
                                Some(NativeConstructor::Token(ScalarKind::Boolean))
                            }
                            TypeFlags::Number => Some(NativeConstructor::Token(ScalarKind::Number)),
                            TypeFlags::String => Some(NativeConstructor::Token(ScalarKind::String)),
                            _ => super::types::native_kind(checker, ty, native_types)
                                .filter(|kind| {
                                    matches!(kind, NativeKind::Dictionary | NativeKind::List)
                                })
                                .map(NativeConstructor::TokenNative)
                                // The branded numeric types each select the SDK overload of
                                // their CLR type.
                                .or_else(|| {
                                    [
                                        (ScalarKind::UdonInt, core.udon_int),
                                        (ScalarKind::UdonLong, core.udon_long),
                                        (ScalarKind::Single, core.udon_float),
                                    ]
                                    .into_iter()
                                    .find_map(|(kind, expected)| {
                                        super::types::is_udon_int(ty, expected).then_some(kind)
                                    })
                                    .map(NativeConstructor::Token)
                                }),
                        }
                    }
                    [] => Some(NativeConstructor::TokenNull),
                    _ => None,
                }
            }
        }
    }

    /// The capability a method or property `member` of a native class of `kind` provides, if any.
    fn native_member_capability(
        core: &CoreDeclarations,
        native_types: &[(P<Type>, NativeKind)],
        host_enums: &[(P<Type>, HostEnum)],
        checker: &mut Checker,
        kind: NativeKind,
        member: P<Node>,
    ) -> Option<NativeMember> {
        match (
            kind,
            member.kind(),
            member
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
                .map(|name| name.text()),
        ) {
            (NativeKind::Vector3 | NativeKind::Vector2, Kind::PropertyDeclaration, Some(name))
                if member.modifier_flags().contains(ModifierFlags::Static) =>
            {
                crate::hir::VectorConstant::from_name(kind, name)
                    .map(|constant| NativeMember::VectorConstant(kind, constant))
            }
            (
                NativeKind::Vector3
                | NativeKind::Vector2
                | NativeKind::List
                | NativeKind::Dictionary
                | NativeKind::Token,
                declaration @ (Kind::MethodDeclaration | Kind::PropertyDeclaration),
                Some(name),
            ) => {
                let is_method = declaration == Kind::MethodDeclaration;
                let is_static = member.modifier_flags().contains(ModifierFlags::Static);
                typeudon_externs::declared_native_member(kind, is_method, is_static, name)
            }
            (NativeKind::External(receiver), ..) => {
                external_member(checker, core, native_types, host_enums, receiver, member)
            }
            _ => None,
        }
    }

    pub(super) fn authenticate_native(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        input: &SourceInventory,
        generated: &GeneratedNames,
    ) {
        self.native.native_types = Vec::new();
        self.native.native_classes = Vec::new();
        self.native.native_declarations = Vec::new();
        self.native.native_constructors = Vec::new();
        self.native.host_enums = Vec::new();
        self.native.behaviour_lookups = Vec::new();
        self.native.behaviour_interfaces = Vec::new();
        self.native.behaviour_handles.clear();

        self.native.behaviour_classes = Default::default();
        self.native_types_and_enums(checker);
        self.behaviour_lookups();
        self.behaviour_references(program, checker, input, generated);
        self.mathf_constants();
        self.behaviour_fields(checker);
        self.native_members(checker);
        self.behaviour_static_aliases();
    }
    pub(super) fn native_types_and_enums(&mut self, checker: &mut Checker) {
        for (declaration, host_symbol) in &self.host.trusted {
            if let HostSymbol::Enum(udon) = host_symbol
                && let Some(symbol) = declaration
                    .name()
                    .and_then(|name| checker.get_symbol_at_location_exported(name))
                && symbol.declarations() == [*declaration]
            {
                let mut values = Vec::new();
                declaration.for_each_child(&mut |member| {
                    if member.kind() == Kind::EnumMember
                        && let Some(tsrs_checker::LiteralValue::Number(value)) =
                            checker.get_constant_value(member)
                        && let Some(code) = typeudon_hir::literals::int32_value(
                            value.0,
                            typeudon_hir::literals::NegativeZero::Refused,
                        )
                    {
                        values.push(code);
                    }
                    false
                });
                self.native.host_enums.push((
                    checker.get_declared_type_of_symbol_exported(symbol),
                    HostEnum { udon, values },
                ));
            }
            if *host_symbol == HostSymbol::DataTokenMembers {
                self.native
                    .native_classes
                    .push((*declaration, NativeKind::Token));
                continue;
            }
            if *host_symbol == HostSymbol::DataToken {
                // Both declarations of the name are trusted; its type is the union of the arms.
                if declaration.kind() == Kind::TypeAliasDeclaration
                    && let Some(symbol) = declaration
                        .name()
                        .and_then(|name| checker.get_symbol_at_location_exported(name))
                    && symbol.declarations().iter().all(|node| {
                        self.host
                            .trusted
                            .iter()
                            .any(|(seed, kind)| seed == node && *kind == HostSymbol::DataToken)
                    })
                {
                    let union = checker.get_declared_type_of_symbol_exported(symbol);
                    for ty in std::iter::once(union).chain(union.types().iter().copied()) {
                        self.native.native_types.push((ty, NativeKind::Token));
                    }
                }
                continue;
            }
            let kind = match host_symbol {
                HostSymbol::Vector3 => NativeKind::Vector3,
                HostSymbol::Vector2 => NativeKind::Vector2,
                HostSymbol::DataList => NativeKind::List,
                HostSymbol::DataDictionary => NativeKind::Dictionary,
                HostSymbol::External(external) => NativeKind::External(*external),
                _ => continue,
            };
            let Some(symbol) = declaration
                .name()
                .and_then(|name| checker.get_symbol_at_location_exported(name))
            else {
                continue;
            };
            if symbol.declarations() != [*declaration] {
                continue;
            }
            self.native
                .native_types
                .push((checker.get_declared_type_of_symbol_exported(symbol), kind));
            self.native.native_classes.push((*declaration, kind));
        }
    }
    /// Prepare type homes before deciding which linked declarations survive.
    pub fn prepare_storage(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        nodes: &[P<Node>],
        generated: &GeneratedNames,
    ) {
        let mut storage = HashMap::default();
        if let Some(modules) = generated
            .behaviour_classes
            .values()
            .find_map(|c| c.modules.as_ref())
        {
            for (path, offset, linked) in &modules.storage {
                let Some(file) = program.get_source_file(path) else {
                    continue;
                };
                if let Some(&node) = file.statements().nodes().iter().find(|node| {
                    tsrs_ast::is_class_or_interface_like(**node)
                        && node
                            .name()
                            .and_then(|name| name.global_pos())
                            .is_some_and(|pos| {
                                tsrs_scanner::skip_trivia(file.text(), pos) == *offset
                            })
                }) && let Some(symbol) = node
                    .name()
                    .and_then(|n| checker.get_symbol_at_location_exported(n))
                    && symbol.declarations() == [node]
                {
                    storage.insert(linked.clone(), (node, symbol));
                }
            }
        }
        if !storage.is_empty() {
            // Ordinary interface views live on the linked declarations too.
            // Join through the exact interface home collected before renaming.
            for &node in nodes {
                if tsrs_ast::is_interface_declaration(node)
                    && node
                        .parent()
                        .is_some_and(|parent| parent.kind() == Kind::SourceFile)
                    && let Some(name) = node.name()
                    && let Some(&(original, source)) = storage.get(name.text())
                    && tsrs_ast::is_interface_declaration(original)
                    && let Some(symbol) = checker.get_symbol_at_location_exported(name)
                    && symbol.declarations() == [node]
                {
                    let imported = checker.get_declared_type_of_symbol_exported(source);
                    let linked = checker.get_declared_type_of_symbol_exported(symbol);
                    self.native.storage_types.bindings.insert(imported, linked);
                }
            }
            for (symbol, node, origin) in super::super::nominal_behaviours::bind_original_classes(
                checker,
                nodes,
                &generated.original_classes,
                self,
            ) {
                if let Some(&(original, source)) = storage.get(origin.linked_name.as_str())
                    && !origin.projected
                    && original.kind() == node.kind()
                {
                    let imported = checker.get_declared_type_of_symbol_exported(source);
                    let linked = checker.get_declared_type_of_symbol_exported(symbol);
                    self.native.storage_types.bindings.insert(imported, linked);
                }
            }
        }
        self.native.storage_types.originals = storage;
    }

    /// Every handle uses its checked declaration. A handle is an external Unity
    /// reference: two behaviours with the same shape are still two types.
    fn behaviour_references(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        input: &SourceInventory,
        generated: &GeneratedNames,
    ) {
        self.native.retained_handles = super::super::nominal_behaviours::retained_handle_classes(
            checker,
            &input.source_nodes,
            self,
            generated,
        );
        // Only authenticated top-level handles participate in the linked type graph.
        let mut declarations = Vec::new();
        for &declaration in &input.nodes {
            let projected = is_handle_declaration(declaration, &generated.behaviour_handles);
            if !projected && !self.native.retained_handles.written.contains(&declaration) {
                continue;
            }
            let Some(name) = declaration.name() else {
                continue;
            };
            let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
                continue;
            };
            if symbol.declarations() != [declaration] {
                continue;
            }
            if projected || self.native.retained_handles.handles.contains(&declaration) {
                declarations.push((declaration, symbol, name.text(), &[] as &[String]));
            }
        }
        if let Some(modules) = generated
            .behaviour_classes
            .values()
            .find_map(|c| c.modules.as_ref())
        {
            for (path, offset, linked, interfaces) in &modules.classes {
                let Some(file) = program.get_source_file(path) else {
                    continue;
                };
                let Some(&node) = file.statements().nodes().iter().find(|node| {
                    node.kind() == Kind::ClassDeclaration
                        && node
                            .name()
                            .and_then(|name| name.global_pos())
                            .is_some_and(|pos| {
                                tsrs_scanner::skip_trivia(file.text(), pos) == *offset
                            })
                }) else {
                    continue;
                };
                let Some(symbol) = node
                    .name()
                    .and_then(|name| checker.get_symbol_at_location_exported(name))
                else {
                    continue;
                };
                if symbol.declarations() == [node]
                    && is_handle_declaration(node, &generated.behaviour_handles)
                    && super::super::nominal_behaviours::body_class(checker, node)
                {
                    declarations.push((node, symbol, linked.as_str(), interfaces.as_slice()));
                }
            }
        }
        let storage = &self.native.storage_types.originals;
        let handles: Vec<_> = declarations
            .iter()
            .filter_map(|(node, _, name, _)| {
                Some((
                    *node,
                    *name,
                    behaviour_class_implementing(name, &[]).behaviour?,
                ))
            })
            .collect();
        for (declaration, symbol, name, interfaces) in declarations {
            let reached = crate::check::inheritance::declarations_above(checker, declaration);
            let interface = declaration.kind() == Kind::InterfaceDeclaration;
            let implements: Vec<_> = handles
                .iter()
                .filter(|(handle, linked, _)| {
                    *handle != declaration
                        && (reached.contains(handle)
                            || storage
                                .get(*linked)
                                .is_some_and(|(original, _)| reached.contains(original))
                            || interfaces.iter().any(|i| i == linked))
                })
                .map(|(_, _, id)| *id)
                .collect();
            let class = behaviour_class_implementing(name, &implements);
            self.native.behaviour_classes.insert(name.to_owned(), class);
            let ty = checker.get_declared_type_of_symbol_exported(symbol);
            // The signature of an imported method can return the original
            // serialized interface. Its symbol and the linked one describe
            // the same handle, even when the caller never writes its name.
            let original = storage
                .get(name)
                .filter(|(node, _)| node.kind() == declaration.kind())
                .map(|&(node, symbol)| {
                    (node, checker.get_declared_type_of_symbol_exported(symbol))
                });
            for (site, ty) in std::iter::once((declaration, ty)).chain(original) {
                self.native
                    .native_types
                    .push((ty, NativeKind::External(ExternalType(class))));
                if let Some(class) = class.behaviour {
                    self.native.behaviour_handles.insert(
                        ty,
                        BehaviourHandle {
                            declaration: site,
                            class,
                            interface,
                        },
                    );
                }
            }
            if interface && let Some(class) = class.behaviour {
                self.native.behaviour_interfaces.push(class);
            }
        }
    }
    fn mathf_constants(&mut self) {
        for (declaration, _) in self
            .host
            .trusted
            .iter()
            .filter(|(_, symbol)| *symbol == HostSymbol::Mathf)
        {
            declaration.for_each_child(&mut |member| {
                if member.kind() == Kind::PropertyDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                    && let Some(constant) = member
                        .name()
                        .filter(|name| name.kind() == Kind::Identifier)
                        .and_then(|name| crate::hir::MathfConstant::from_name(name.text()))
                {
                    self.native
                        .native_declarations
                        .push((member, NativeMember::MathfConstant(constant)));
                }
                false
            });
        }
    }
    /// The `GetComponent` overload of the host's `GameObject` whose type parameter is bounded by
    /// `TypeUdonBehaviour`: the one declaration through which a behaviour is looked up.
    fn behaviour_lookups(&mut self) {
        let lookups: Vec<_> = self
            .native
            .native_classes
            .iter()
            .filter(|(_, kind)| {
                matches!(kind, NativeKind::External(class) if std::ptr::eq(class.0, &GAME_OBJECT))
            })
            .flat_map(|(declaration, _)| {
                let mut found = Vec::new();
                declaration.for_each_child(&mut |member| {
                    if member.kind() == Kind::MethodDeclaration
                        && member.name().is_some_and(|name| name.text() == "GetComponent")
                        && member.type_parameters().iter().any(|parameter| {
                            parameter
                                .as_type_parameter_declaration()
                                .constraint()
                                .is_some_and(|constraint| {
                                    constraint.kind() == Kind::TypeReference
                                        && constraint.as_type_reference_node().type_name().text()
                                            == "TypeUdonBehaviour"
                                })
                        })
                    {
                        found.push(member);
                    }
                    false
                });
                found
            })
            .collect();
        self.native.behaviour_lookups = lookups;
    }
    fn behaviour_fields(&mut self, checker: &mut Checker) {
        let behaviour = self
            .host
            .trusted
            .iter()
            .find(|(_, symbol)| *symbol == HostSymbol::TypeUdonBehaviour)
            .map(|(declaration, _)| *declaration);
        if let Some(behaviour) = behaviour {
            behaviour.for_each_child(&mut |member| {
                if member.kind() == Kind::PropertyDeclaration
                    && let Some(symbol) = member
                        .name()
                        .and_then(|name| checker.get_symbol_at_location_exported(name))
                {
                    let ty = crate::check::element_types::symbol_type(checker, symbol);
                    if let Some(NativeKind::External(receiver)) =
                        super::types::native_kind(checker, ty, &self.native.native_types)
                    {
                        self.native.native_declarations.push((
                            member,
                            NativeMember::External(super::external(
                                receiver,
                                false,
                                ExternalAccess::Owner,
                            )),
                        ));
                    }
                }
                false
            });
        }
    }
    fn native_members(&mut self, checker: &mut Checker) {
        for (declaration, kind) in &self.native.native_classes {
            let kind = *kind;
            declaration.for_each_child(&mut |member| {
                if matches!(member.kind(), Kind::Constructor | Kind::ConstructSignature) {
                    let capability = Self::native_constructor_capability(
                        &self.core,
                        &self.native.native_types,
                        &self.native.host_enums,
                        checker,
                        kind,
                        member,
                    );
                    if let Some(capability) = capability {
                        self.native.native_constructors.push((
                            member,
                            *declaration,
                            kind,
                            capability,
                        ));
                    }
                }
                let capability = Self::native_member_capability(
                    &self.core,
                    &self.native.native_types,
                    &self.native.host_enums,
                    checker,
                    kind,
                    member,
                );
                if let Some(capability) = capability {
                    self.native.native_declarations.push((member, capability));
                }
                false
            });
        }
    }
    /// `TypeUdonBehaviour.VRCInstantiate(original)` is the same extern as
    /// `VRCInstantiate.Instantiate(original)`: the behaviour base only re-exports it, so the
    /// inherited static takes the member of the class it forwards to.
    fn behaviour_static_aliases(&mut self) {
        let Some(behaviour) = self
            .host
            .trusted
            .iter()
            .find(|(_, symbol)| *symbol == HostSymbol::TypeUdonBehaviour)
            .map(|(declaration, _)| *declaration)
        else {
            return;
        };
        let Some((instantiate, _)) = self.native.native_classes.iter().find(|(_, kind)| {
            matches!(kind, NativeKind::External(class) if std::ptr::eq(class.0, &INSTANTIATE))
        }) else {
            return;
        };
        let mut target = None;
        instantiate.for_each_child(&mut |member| {
            if member.kind() == Kind::MethodDeclaration
                && member
                    .name()
                    .is_some_and(|name| name.text() == "Instantiate")
            {
                target = self
                    .native
                    .native_declarations
                    .iter()
                    .find(|(seed, _)| *seed == member)
                    .map(|(_, capability)| *capability);
            }
            false
        });
        let Some(target) = target else {
            return;
        };
        behaviour.for_each_child(&mut |member| {
            if member.kind() == Kind::MethodDeclaration
                && member.modifier_flags().contains(ModifierFlags::Static)
                && member
                    .name()
                    .is_some_and(|name| name.text() == "VRCInstantiate")
            {
                self.native.native_declarations.push((member, target));
            }
            false
        });
    }
}

/// Only top-level declarations have a linked identity. A remote class
/// keeps its module and original token position in every checker arena.
pub(crate) fn is_handle_declaration(
    declaration: P<Node>,
    handles: &crate::check::HashSet<String>,
) -> bool {
    if !declaration
        .parent()
        .is_some_and(|parent| parent.kind() == Kind::SourceFile)
    {
        return false;
    }
    let Some(name) = declaration.name() else {
        return false;
    };
    let Some(file) = tsrs_ast::get_source_file_of_node(declaration) else {
        return false;
    };
    let interface = tsrs_ast::is_interface_declaration(declaration);
    if interface && !super::super::in_original_module(declaration) {
        return handles.contains(name.text());
    }
    if !interface && !tsrs_ast::is_class_declaration(declaration) {
        return false;
    }
    let Some(pos) = name.global_pos() else {
        return false;
    };
    let start = tsrs_scanner::skip_trivia(file.text(), pos);
    let matches = |path: &str, offset: u32, linked: &str| {
        path == file.file_name() && offset == start && handles.contains(linked)
    };
    super::super::MODULES.with_borrow(|modules| {
        modules.as_ref().is_some_and(|modules| {
            if interface {
                modules
                    .storage
                    .iter()
                    .any(|(path, offset, linked)| matches(path, *offset, linked))
            } else {
                modules
                    .classes
                    .iter()
                    .any(|(path, offset, linked, _)| matches(path, *offset, linked))
            }
        })
    })
}

type BehaviourClasses =
    std::collections::HashMap<(String, Vec<&'static str>), &'static ExternalClass>;

/// The external class of one projected behaviour that lists handle interfaces in `implements`. Why the list is
/// part of the key: the same linked name can be a different class in another program compiled by
/// the same process, and a class that implements an interface must not be taken for one that does
/// not.
fn behaviour_class_implementing(
    identity: &str,
    implements: &[&'static str],
) -> &'static ExternalClass {
    // A behaviour handle is a `UdonBehaviour`, a component and a Unity object.
    static BEHAVIOUR_BASES: &[&ExternalClass] = &[
        &tables::UDON_BEHAVIOUR,
        &tables::COMPONENT,
        &tables::UNITY_OBJECT,
    ];
    static CLASSES: std::sync::OnceLock<std::sync::Mutex<BehaviourClasses>> =
        std::sync::OnceLock::new();
    let mut classes = CLASSES
        .get_or_init(Default::default)
        .lock()
        .expect("the interner is never poisoned");
    classes
        .entry((identity.to_owned(), implements.to_vec()))
        .or_insert_with(|| {
            Box::leak(Box::new(ExternalClass {
                udon: "VRCUdonUdonBehaviour",
                clr: "VRC.Udon.UdonBehaviour",
                unity_object: true,
                struct_storage: None,
                component_array: false,
                bases: BEHAVIOUR_BASES,
                constant_components: None,
                field_members: false,
                behaviour: Some(Box::leak(identity.to_owned().into_boxed_str())),
                implements: Box::leak(implements.to_vec().into_boxed_slice()),
            }))
        })
}
