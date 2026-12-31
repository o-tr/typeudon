//! The interfaces a program holds behaviour handles of.
//!
//! Why the linker decides: an interface is a handle type only where the Inspector can assign it,
//! and TypeScript cannot tell that apart from a plain interface a helper object implements. A
//! serialized field or array of the interface type is the source; one interface type has one
//! representation, so every use of it in the program is then a handle.
use super::*;
use tsrs_ast::ModifierFlags;
use tsrs_checker::Checker;
use typeudon_frontend_registration::wrappers;

/// Whether every base of the interface is itself an interface the project declares. One that
/// extends a class (the host's base, or a behaviour class that is projected to an interface) is a
/// structural view of that class, not an interface its implementers export names for.
fn extends_only_interfaces(checker: &mut Checker, interface: P<Node>) -> bool {
    // A base that is no plain name (a qualified one) reaches no declaration, and an alias of
    // interfaces reaches several, so the bases are checked one by one instead of counted.
    let plain = interface
        .as_interface_declaration()
        .heritage_clauses()
        .into_iter()
        .flat_map(|clauses| clauses.nodes().to_vec())
        .flat_map(|clause| clause.as_heritage_clause().types().nodes().to_vec())
        .all(|base| {
            wrappers::skip_outer_expressions(
                match base.kind() {
                    Kind::TypeReference => base.as_type_reference_node().type_name(),
                    _ => base.as_expression_with_type_arguments().expression(),
                },
                wrappers::ANY,
            )
            .kind()
                == Kind::Identifier
        });
    let named = crate::generics::heritage::declarations(
        checker,
        interface,
        Some(Kind::ExtendsKeyword),
        crate::generics::heritage::Aliases::Interfaces,
    );
    plain
        && named
            .iter()
            .all(|declaration| declaration.kind() == Kind::InterfaceDeclaration)
}

/// The declarations of the interfaces that the type of a decorated property holds a handle of: `I`, `I | null` and
/// arrays of either. A generic reference is no handle source, since an interface handle admits no generic
/// interface.
fn named_interfaces(
    checker: &mut Checker,
    ty: P<Node>,
    arrays: bool,
    found: &mut HashSet<P<Node>>,
    aliases: &mut HashSet<P<Node>>,
) {
    match ty.kind() {
        Kind::ArrayType if !arrays => {}
        Kind::UnionType | Kind::ParenthesizedType | Kind::ArrayType => {
            ty.for_each_child(&mut |child| {
                named_interfaces(checker, child, arrays, found, aliases);
                false
            });
        }
        Kind::TypeReference if ty.as_type_reference_node().type_arguments().is_none() => {
            let name = ty.as_type_reference_node().type_name();
            if name.kind() != Kind::Identifier {
                return;
            }
            if let Some(symbol) = checker.symbol_at(name)
                && let [declaration] = canonical(checker, symbol).declarations()
            {
                match declaration.kind() {
                    Kind::InterfaceDeclaration
                        if extends_only_interfaces(checker, *declaration) =>
                    {
                        found.insert(*declaration);
                    }
                    // `type Port = I` stands for `I`; an alias already walked is not walked again,
                    // which ends a cycle of aliases without limiting the length of a chain.
                    Kind::TypeAliasDeclaration
                        if declaration.type_parameters().is_empty()
                            && aliases.insert(*declaration) =>
                    {
                        if let Some(body) = declaration.type_node() {
                            named_interfaces(checker, body, arrays, found, aliases);
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

/// The type arguments an alias reference binds its parameters to, each with the bindings of the
/// scope the argument was written in.
#[derive(Clone, Default)]
struct Bindings(std::rc::Rc<Vec<Binding>>);

/// A type parameter, the argument it is given, and the bindings that argument is read under.
type Binding = (P<Node>, P<Node>, Bindings);

impl Bindings {
    fn argument(&self, parameter: P<Node>) -> Option<(P<Node>, Bindings)> {
        self.0
            .iter()
            .find(|(declared, _, _)| *declared == parameter)
            .map(|(_, argument, scope)| (*argument, scope.clone()))
    }
}

/// Whether `named_classes` reads every type the node holds a class through: a union, an array, a
/// parenthesized type or a reference. Any other composite may name a class by a parameter in a
/// way the walk does not follow.
fn readable(ty: P<Node>) -> bool {
    if matches!(
        ty.kind(),
        Kind::ConditionalType
            | Kind::MappedType
            | Kind::IndexedAccessType
            | Kind::TypeOperator
            | Kind::IntersectionType
            | Kind::TupleType
            | Kind::TypeQuery
            | Kind::InferType
            | Kind::TemplateLiteralType
            | Kind::ImportType
            | Kind::TypeLiteral
            | Kind::FunctionType
            | Kind::ConstructorType
    ) {
        return false;
    }
    let mut all = true;
    ty.for_each_child(&mut |child| {
        all &= readable(child);
        false
    });
    all
}

/// The class declarations a property type names: `C`, `C | null`, arrays of either, and an alias
/// of those (`type Ref = C`); a non-generic alias already walked is not walked again.
///
/// Why a generic alias binds its parameters instead of walking every argument: in
/// `First<Base, Decoy>` only `Base` is held, and an unused argument would pull its subclasses
/// into the program.
fn named_classes(
    checker: &mut Checker,
    ty: P<Node>,
    found: &mut HashSet<P<Node>>,
    aliases: &mut HashSet<P<Node>>,
    scope: &Bindings,
    expanding: &mut Vec<P<Node>>,
) {
    match ty.kind() {
        Kind::UnionType | Kind::ParenthesizedType | Kind::ArrayType => {
            ty.for_each_child(&mut |child| {
                named_classes(checker, child, found, aliases, scope, expanding);
                false
            });
        }
        Kind::TypeReference
            if ty.as_type_reference_node().type_name().kind() == Kind::Identifier =>
        {
            let Some(symbol) = checker.symbol_at(ty.as_type_reference_node().type_name()) else {
                return;
            };
            let arguments: Vec<P<Node>> = ty
                .as_type_reference_node()
                .type_arguments()
                .map(|arguments| arguments.nodes().to_vec())
                .unwrap_or_default();
            let mut through_alias = false;
            for &declaration in canonical(checker, symbol).declarations() {
                match declaration.kind() {
                    Kind::ClassDeclaration => {
                        found.insert(declaration);
                    }
                    // A type parameter of an enclosing alias stands for the argument it was
                    // given there.
                    Kind::TypeParameter => {
                        if let Some((argument, outer)) = scope.argument(declaration) {
                            named_classes(checker, argument, found, aliases, &outer, expanding);
                        }
                    }
                    Kind::TypeAliasDeclaration => {
                        through_alias = true;
                        let parameters = declaration.type_parameters();
                        let Some(body) = declaration.type_node() else {
                            continue;
                        };
                        if parameters.is_empty() {
                            if aliases.insert(declaration) {
                                named_classes(
                                    checker,
                                    body,
                                    found,
                                    aliases,
                                    &Bindings::default(),
                                    expanding,
                                );
                            }
                            continue;
                        }
                        // The body of an alias already being expanded twice names no class the
                        // first expansions did not: what differs is the arguments, and they are
                        // walked as written below, so a growing recursive alias ends here.
                        let again = expanding
                            .iter()
                            .filter(|open| **open == declaration)
                            .count()
                            >= 2;
                        // An argument left to a default is not written at this reference, and a
                        // body this walk cannot read (a conditional type, say) may hold any
                        // argument, so the arguments are all walked as written: over-approximating
                        // is the side that can only refuse.
                        if again || arguments.len() != parameters.len() || !readable(body) {
                            for &argument in &arguments {
                                named_classes(checker, argument, found, aliases, scope, expanding);
                            }
                            for parameter in parameters.iter().skip(arguments.len()) {
                                if let Some(default) =
                                    parameter.as_type_parameter_declaration().default_type()
                                {
                                    named_classes(
                                        checker,
                                        default,
                                        found,
                                        aliases,
                                        &Bindings::default(),
                                        expanding,
                                    );
                                }
                            }
                        }
                        let bound = Bindings(std::rc::Rc::new(
                            parameters
                                .iter()
                                .copied()
                                .zip(arguments.iter().copied())
                                .map(|(parameter, argument)| (parameter, argument, scope.clone()))
                                .collect(),
                        ));
                        if !again {
                            expanding.push(declaration);
                            named_classes(checker, body, found, aliases, &bound, expanding);
                            expanding.pop();
                        }
                    }
                    _ => {}
                }
            }
            // `Array<C>` holds `C` as `C[]` does, and a class or interface generic over `C` is
            // no more specific: only an alias has a body that says which argument is held.
            if !through_alias {
                for argument in arguments {
                    named_classes(checker, argument, found, aliases, scope, expanding);
                }
            }
        }
        _ => {}
    }
}

/// Whether the property carries the host's `@SerializeField`, the one decorator the Inspector
/// assigns through; a bare `@UdonSynced` property is an ordinary value.
fn serialized(checker: &mut Checker, property: P<Node>, serializing: &[P<Node>]) -> bool {
    property.decorators().iter().any(|decorator| {
        decorator
            .expression()
            .filter(|expression| expression.kind() == Kind::Identifier)
            .and_then(|name| checker.symbol_at(name))
            .is_some_and(|symbol| {
                matches!(canonical(checker, symbol).declarations(), [only] if serializing.contains(only))
            })
    })
}

/// The interfaces a class exposes by name, with the classes of its base chain (itself included): those it or a base class `implements`, and every
/// interface those extend. By declaration identity, not structural assignability: a class that never
/// names an interface is no implementer of it.
fn exposed_interfaces(
    checker: &mut Checker,
    class: P<Node>,
) -> (HashSet<P<Node>>, HashSet<P<Node>>) {
    let mut classes = vec![class];
    let mut seen = HashSet::default();
    let mut found = HashSet::default();
    let mut pending = vec![];
    while let Some(owner) = classes.pop() {
        if !seen.insert(owner) {
            continue;
        }
        pending.extend(heritage_interfaces(checker, owner, Kind::ImplementsKeyword));
        classes.extend(
            crate::generics::heritage::declarations(
                checker,
                owner,
                Some(Kind::ExtendsKeyword),
                crate::generics::heritage::Aliases::Interfaces,
            )
            .into_iter()
            .filter(|declaration| declaration.kind() == Kind::ClassDeclaration),
        );
    }
    while let Some(interface) = pending.pop() {
        if found.insert(interface) {
            pending.extend(heritage_interfaces(
                checker,
                interface,
                Kind::ExtendsKeyword,
            ));
        }
    }
    (found, seen)
}

/// What one file contributes to `constructed_helpers`: the behaviours its decorated classes expose
/// interfaces of, and the classes its identifiers use as a value. Why per file: the lookups cost
/// more than anything else the handle analysis does, and every closure it asks about is a union of
/// whole files.
type FileHelpers = (HashSet<P<Node>>, HashSet<P<Node>>);

/// Whether the class is a behaviour class: decorated with `@UdonBehaviour`, or a sub-behaviour,
/// which extends `TypeUdonBehaviour` and carries no decorator.
pub(super) fn behaviour_class(
    checker: &mut Checker,
    class: P<Node>,
    host_base: Option<P<Node>>,
) -> bool {
    class.kind() == Kind::ClassDeclaration
        && (!class.decorators().is_empty()
            || crate::initialization::extends_host_behaviour(checker, class, host_base))
}

/// The interfaces a constructed helper class implements in the given files, and the classes that
/// are behaviours or bases of one.
fn constructed_helpers<S>(
    checker: &mut Checker,
    inventories: &[(load::File, S, Vec<P<Node>>)],
    per_file: &mut [Option<FileHelpers>],
    reached: &HashSet<PathBuf>,
    host_base: Option<P<Node>>,
) -> (HashSet<P<Node>>, HashSet<P<Node>>) {
    let mut behaviours: HashSet<P<Node>> = HashSet::default();
    let mut used_classes: HashSet<P<Node>> = HashSet::default();
    for (index, (file, _, inventory)) in inventories.iter().enumerate() {
        if !reached.contains(&file.path) {
            continue;
        }
        let (own_behaviours, own_used) = per_file[index].get_or_insert_with(|| {
            let mut behaviours: HashSet<P<Node>> = HashSet::default();
            let mut used_classes: HashSet<P<Node>> = HashSet::default();
            for &node in inventory {
                if behaviour_class(checker, node, host_base) {
                    behaviours.extend(exposed_interfaces(checker, node).1);
                }
                // Any use of the class name as a value may construct it (`new (C)()`,
                // `const K = C; new K()`), so only a name that appears in type positions or
                // in the class's own declaration leaves a class unconstructed.
                if node.kind() == Kind::Identifier
                    && node.parent().is_some_and(|parent| !type_position(parent))
                    && let Some(symbol) = checker.symbol_at(node)
                    && let [class] = canonical(checker, symbol).declarations()
                    && class.kind() == Kind::ClassDeclaration
                {
                    used_classes.insert(*class);
                }
            }
            (behaviours, used_classes)
        });
        behaviours.extend(own_behaviours.iter().copied());
        used_classes.extend(own_used.iter().copied());
    }
    // Only a constructed helper is a value of the interface; a class that merely declares
    // `implements` creates none, and a base class of a behaviour is part of that behaviour.
    let mut interfaces: HashSet<P<Node>> = HashSet::default();
    for class in used_classes
        .into_iter()
        .filter(|class| class.decorators().is_empty() && !behaviours.contains(class))
    {
        interfaces.extend(exposed_interfaces(checker, class).0);
    }
    (interfaces, behaviours)
}

/// Whether an identifier whose parent is `parent` only names a class in a type position, or in
/// the class's own declaration. A qualified name (`Helpers.Local` in `type T = Helpers.Local`)
/// is such a position through the type reference above it.
fn type_position(parent: P<Node>) -> bool {
    let mut parent = parent;
    while parent.kind() == Kind::QualifiedName {
        let Some(up) = parent.parent() else {
            return false;
        };
        parent = up;
    }
    matches!(
        parent.kind(),
        Kind::ClassDeclaration
            | Kind::TypeReference
            | Kind::ExpressionWithTypeArguments
            | Kind::TypeQuery
            | Kind::ImportSpecifier
            | Kind::ImportClause
            | Kind::ExportSpecifier
    )
}

/// The files an import path from `start` reaches, `start` included.
fn import_closure(graph: &load::Graph, start: &Path, reached: &mut HashSet<PathBuf>) {
    let mut pending = vec![start.to_path_buf()];
    while let Some(path) = pending.pop() {
        if !reached.insert(path.clone()) {
            continue;
        }
        if let Some(file) = graph.files.get(&path) {
            pending.extend(file.edges.iter().map(|edge| edge.target.clone()));
        }
    }
}

/// Whether the interface, with every interface it extends, declares nothing but methods: a
/// parameter of such a type can only be called back through, so it is a handle where a data
/// interface (a record) is still copied.
fn callbacks_only(checker: &mut Checker, interface: P<Node>) -> bool {
    if !extends_only_interfaces(checker, interface) {
        return false;
    }
    let mut seen = HashSet::default();
    let mut pending = vec![interface];
    let mut methods = false;
    let mut names: HashMap<String, usize> = HashMap::default();
    while let Some(current) = pending.pop() {
        if !seen.insert(current) {
            continue;
        }
        for member in current.as_interface_declaration().members().nodes() {
            // A member an interface wrapper cannot export a wrapper for (optional, generic, overloaded, or named
            // like a reserved label) lets no callback cross, so it leaves the interface a value.
            if member.kind() != Kind::MethodSignature
                || member.question_token().is_some()
                || !member.type_parameters().is_empty()
                || member.name().is_none_or(|name| {
                    name.kind() != Kind::Identifier
                        || name.text().starts_with('_')
                        // A member declared twice (an overload or a redeclaration) has no single
                        // layout to check here, so the interface stays a value.
                        || names.insert(name.text().to_owned(), 0).is_some()
                })
            {
                return false;
            }
            methods = true;
        }
        pending.extend(heritage_interfaces(checker, current, Kind::ExtendsKeyword));
    }
    methods
}

/// The interfaces a type names as a value or as the element of an array, through unions.
fn interfaces_of_type(
    checker: &mut Checker,
    ty: P<tsrs_checker::Type>,
    found: &mut HashSet<P<Node>>,
) {
    if ty.flags().intersects(tsrs_checker::TypeFlags::Union) {
        for member in ty.types().to_vec() {
            interfaces_of_type(checker, member, found);
        }
    } else if checker.is_array_type_exported(ty) {
        for argument in typeudon_frontend_registration::type_arguments(checker, ty).to_vec() {
            interfaces_of_type(checker, argument, found);
        }
    } else if let Some(symbol) = ty.symbol()
        && let [declaration] = canonical(checker, symbol).declarations()
        && declaration.kind() == Kind::InterfaceDeclaration
        && extends_only_interfaces(checker, *declaration)
    {
        found.insert(*declaration);
    }
}

/// The decorated classes of the entry's file and every class they extend.
fn lineage<S>(
    checker: &mut Checker,
    inventories: &[(load::File, S, Vec<P<Node>>)],
    entry: &Path,
    host_base: Option<P<Node>>,
) -> HashSet<P<Node>> {
    let mut lineage = HashSet::default();
    for (file, _, inventory) in inventories {
        if file.path != entry {
            continue;
        }
        for &node in inventory {
            if !behaviour_class(checker, node, host_base) {
                continue;
            }
            lineage.extend(crate::check::inheritance::chain(checker, node));
        }
    }
    lineage
}

/// Whether an interface member gets a wrapper (`interface_exports::flattened`): a call through a
/// handle can pass values only through such a member, and a call of any other is refused where it
/// is made. A reserved name (`_`, `#`) is never offered by an implementer either.
fn exported_member(member: P<Node>, members: &[P<Node>]) -> bool {
    let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier) else {
        return false;
    };
    member.kind() == Kind::MethodSignature
        && member.question_token().is_none()
        && member.type_parameters().is_empty()
        && !name.text().starts_with(['_', '#'])
        && member.parameters().iter().all(|parameter| {
            parameter
                .name()
                .is_some_and(|pattern| pattern.kind() == Kind::Identifier)
                && parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_none()
        })
        && members
            .iter()
            .filter(|other| {
                other
                    .name()
                    .is_some_and(|other| other.text() == name.text())
            })
            .count()
            == 1
}

/// Whether the parameter belongs to a public instance method of a decorated (behaviour) class,
/// the methods exported under an event.
fn exported_method_parameter(parameter: P<Node>, behaviours: &HashSet<P<Node>>) -> bool {
    parameter
        .parent()
        .is_some_and(|method| exported_method(method, behaviours))
}

/// Whether `method` is a public instance method of a decorated (behaviour) class that is exported
/// under an event, and so one a caller in another program can call.
fn exported_method(method: P<Node>, behaviours: &HashSet<P<Node>>) -> bool {
    // The methods exported as custom events: a plain synchronous public instance method
    // whose name no Unity event or reserved label can be mistaken for.
    if method.kind() != Kind::MethodDeclaration
        || method.modifier_flags().intersects(
            ModifierFlags::Private
                | ModifierFlags::Protected
                | ModifierFlags::Static
                | ModifierFlags::Async,
        )
        || method.as_method_declaration().asterisk_token().is_some()
        || !method.type_parameters().is_empty()
        || method.parameters().iter().any(|parameter| {
            let parameter = parameter.as_parameter_declaration();
            parameter.dot_dot_dot_token().is_some()
                || parameter.question_token().is_some()
                || parameter.initializer().is_some()
        })
        || method.name().is_none_or(|name| {
            name.kind() != Kind::Identifier
                || name.text().starts_with(['_', '#'])
                || crate::hir::Event::from_method(name.text()).is_some()
        })
    {
        return false;
    }
    // A behaviour exports the methods it inherits too, so the declaring class may be any class
    // of a behaviour's base chain.
    method.parent().is_some_and(|class| {
        behaviours.contains(&class)
            && class
                .as_class_declaration()
                .members()
                .nodes()
                .iter()
                .filter(|member| {
                    member.kind() == Kind::MethodDeclaration
                        && member
                            .name()
                            .zip(method.name())
                            .is_some_and(|(left, right)| left.text() == right.text())
                })
                .count()
                == 1
    })
}

/// The interfaces a serialized field of the entry's own code holds handles of. The loader reads
/// every file that declares a behaviour (an implementer of a handle interface is not imported by
/// its caller), so a field of a behaviour the entry never reaches is no source: that behaviour is
/// compiled as an entry of its own, where its fields decide. Why not every loaded file: a field
/// of an unrelated behaviour would make an interface a handle in this program, and a helper class
/// of this program that implements the same interface would then be refused for it. A loaded
/// behaviour that implements a handle interface is reached, with the files it imports, so that
/// the parameters of its exported methods are handles of the program. Why the fields of a behaviour
/// outside the entry's lineage do not make `Handles::held` by themselves, whether the entry imports
/// its file or only reaches it: the program holds that behaviour only as a projection without
/// fields, so a value of the field's interface reaches this program only through a call, whose
/// signature (of the behaviour's public method or of a handle interface) then names the interface.
pub(super) fn of_program<S>(
    checker: &mut Checker,
    serializing: &[P<Node>],
    host_base: Option<P<Node>>,
    lookups: &[P<Node>],
    inventories: &[(load::File, S, Vec<P<Node>>)],
    graph: &load::Graph,
    entry: &Path,
) -> Result<HashSet<P<Node>>> {
    let mut reached = HashSet::default();
    import_closure(graph, entry, &mut reached);
    let lineage = lineage(checker, inventories, entry, host_base);
    let mut per_file = vec![None; inventories.len()];
    let mut found;
    let mut held;
    loop {
        let (helper_interfaces, behaviours) =
            constructed_helpers(checker, inventories, &mut per_file, &reached, host_base);
        // The helpers each declaring file's own program builds: the callee of a parameter is
        // compiled alone, so only what its files reach decides how it reads the parameter.
        let mut callee_helpers: HashMap<PathBuf, HashSet<P<Node>>> = HashMap::default();
        found = HashSet::default();
        let mut aliases = HashSet::default();
        let mut sourced = HashSet::default();
        let mut own_sourced = HashSet::default();
        let mut helper_parameters = HashSet::default();
        for (file, _, inventory) in inventories {
            if !reached.contains(&file.path) {
                continue;
            }
            for &node in inventory {
                if node.kind() == Kind::PropertyDeclaration
                    && serialized(checker, node, serializing)
                    && let Some(ty) = node.type_node()
                {
                    named_interfaces(checker, ty, true, &mut sourced, &mut aliases);
                    if node.parent().is_some_and(|class| lineage.contains(&class)) {
                        named_interfaces(
                            checker,
                            ty,
                            true,
                            &mut own_sourced,
                            &mut HashSet::default(),
                        );
                    }
                }
                // A parameter of an exported method is a handle too: the callee keeps it
                // and calls back through it later, which a copy of an implementer cannot do.
                if node.kind() == Kind::Parameter
                    && exported_method_parameter(node, &behaviours)
                    && let Some(ty) = node.type_node()
                {
                    let mut named = HashSet::default();
                    named_interfaces(checker, ty, false, &mut named, &mut HashSet::default());
                    let callee_helpers = callee_helpers
                        .entry(file.path.clone())
                        .or_insert_with(|| {
                            let mut closure = HashSet::default();
                            import_closure(graph, &file.path, &mut closure);
                            constructed_helpers(
                                checker,
                                inventories,
                                &mut per_file,
                                &closure,
                                host_base,
                            )
                            .0
                        })
                        .clone();
                    for interface in named {
                        if callbacks_only(checker, interface) {
                            if callee_helpers.contains(&interface) {
                                helper_parameters.insert(interface);
                            }
                            if !helper_interfaces.contains(&interface) {
                                found.insert(interface);
                            }
                        }
                    }
                }
            }
        }
        held = found.clone();
        held.extend(own_sourced.iter().copied());
        found.extend(sourced);
        // Every implementer of `J` exports the segments of the interfaces `J` extends, so a handle of
        // `J` may be used as one of them and each is a handle type too.
        for set in [&mut held, &mut found] {
            let mut pending: Vec<P<Node>> = set.iter().copied().collect();
            while let Some(interface) = pending.pop() {
                for base in heritage_interfaces(checker, interface, Kind::ExtendsKeyword) {
                    if set.insert(base) {
                        pending.push(base);
                    }
                }
            }
        }
        // A class is a handle target of its subclasses only where a serialized field is typed by
        // it: a base that is merely extended, or taken as a parameter, says nothing about which
        // behaviour the Inspector assigns.
        let reached_classes =
            reached_classes_of(checker, inventories, &reached, serializing, lookups);
        let mut closure = HashSet::default();
        import_closure(graph, entry, &mut closure);
        // The behaviour classes the entry's code names: a handle of one is a value of each
        // interface it implements.
        let named_behaviours =
            named_behaviours_of(checker, inventories, &closure, &behaviours, &lineage);
        // Only a behaviour the entry holds a handle of by class can hand over anything its public
        // methods name: a class one of those fields, lookups or their bases names. An implementer reached
        // only through a handle interface is called through that interface's members alone, which the
        // interface walk below covers, so an unrelated public method of it hands the entry nothing.
        let mut direct: HashSet<P<Node>> = HashSet::default();
        for &class in &reached_classes {
            direct.extend(exposed_interfaces(checker, class).1);
        }
        direct.extend(reached_classes.iter().copied());
        // A class the entry names as a parameter, result or local is a handle target as well.
        for &class in &named_behaviours {
            direct.extend(exposed_interfaces(checker, class).1);
        }
        // A field of a reached behaviour holds handles that a call through a handle interface of
        // the program can hand over, as a result or an argument: an interface named in the
        // signature of a method of a handle interface is then a handle type here as well.
        hand_over_closure(checker, &behaviours, &lineage, &direct, &found, &mut held);
        // Why refused: the callee is compiled as an entry of its own, where no serialized field
        // makes the interface a handle and its helper makes it a value, while here the field makes
        // it a handle, so the two behaviours would lay the parameter out differently.
        typeudon_hir::ensure_supported!(
            helper_parameters.is_disjoint(&found),
            "an interface that holds the type of a serialized field has behaviour handles for values, but a helper class implements it and a behaviour method takes it as a parameter: one interface type has one representation, and the callee would read it as a value"
        );
        let implementers = implementer_files(
            checker,
            inventories,
            &reached,
            host_base,
            &found,
            &reached_classes,
        );
        if implementers.is_empty() {
            return Ok(held);
        }
        for path in implementers {
            import_closure(graph, &path, &mut reached);
        }
    }
}

/// The classes a serialized field or a component lookup of the reached files names.
fn reached_classes_of<S>(
    checker: &mut Checker,
    inventories: &[(load::File, S, Vec<P<Node>>)],
    reached: &HashSet<PathBuf>,
    serializing: &[P<Node>],
    lookups: &[P<Node>],
) -> HashSet<P<Node>> {
    let mut reached_classes: HashSet<P<Node>> = HashSet::default();
    for (file, _, inventory) in inventories {
        if !reached.contains(&file.path) {
            continue;
        }
        for &node in inventory {
            if node.kind() == Kind::PropertyDeclaration
                && serialized(checker, node, serializing)
                && let Some(ty) = node.type_node()
            {
                named_classes(
                    checker,
                    ty,
                    &mut reached_classes,
                    &mut HashSet::default(),
                    &Bindings::default(),
                    &mut Vec::new(),
                );
            }
            // A component lookup `GetComponent<C>()` can return a subclass of `C` as well.
            // Only a call that resolves to the host's lookup declaration is one: any other
            // generic call (`identity<Base>(x)`) hands out no component.
            if node.kind() == Kind::CallExpression
                && let Some(arguments) = node.as_call_expression().type_arguments()
                && checker
                    .get_resolved_signature_exported(node)
                    .declaration()
                    .is_some_and(|declaration| lookups.contains(&declaration))
            {
                for argument in arguments.nodes() {
                    named_classes(
                        checker,
                        *argument,
                        &mut reached_classes,
                        &mut HashSet::default(),
                        &Bindings::default(),
                        &mut Vec::new(),
                    );
                }
            }
        }
    }
    reached_classes
}

/// The behaviour classes the code of the closure names, outside the entry's own lineage.
fn named_behaviours_of<S>(
    checker: &mut Checker,
    inventories: &[(load::File, S, Vec<P<Node>>)],
    closure: &HashSet<PathBuf>,
    behaviours: &HashSet<P<Node>>,
    lineage: &HashSet<P<Node>>,
) -> HashSet<P<Node>> {
    let mut named_behaviours = HashSet::default();
    for (file, _, inventory) in inventories {
        if !closure.contains(&file.path) {
            continue;
        }
        for &node in inventory {
            if node.kind() == Kind::Identifier
                && node
                    .parent()
                    .is_some_and(|parent| parent.name() != Some(node))
                && let Some(symbol) = checker.symbol_at(node)
                && let [class] = canonical(checker, symbol).declarations()
                && behaviours.contains(class)
                && !lineage.contains(class)
            {
                named_behaviours.insert(*class);
            }
        }
    }
    named_behaviours
}

/// Closes `held` over the interfaces a call through a held interface can hand over, and answers
/// every interface named on the way.
fn hand_over_closure(
    checker: &mut Checker,
    behaviours: &HashSet<P<Node>>,
    lineage: &HashSet<P<Node>>,
    direct: &HashSet<P<Node>>,
    found: &HashSet<P<Node>>,
    held: &mut HashSet<P<Node>>,
) {
    let mut pending: Vec<P<Node>> = held.iter().copied().collect();
    for &class in behaviours
        .iter()
        .filter(|class| !lineage.contains(class) && direct.contains(class))
    {
        for &member in class.as_class_declaration().members().nodes() {
            if !exported_method(member, behaviours) {
                continue;
            }
            let mut named = HashSet::default();
            for ty in member
                .parameters()
                .iter()
                .filter_map(|parameter| parameter.type_node())
            {
                named_interfaces(checker, ty, true, &mut named, &mut HashSet::default());
            }
            // The result as the checker sees it, written or inferred (`return this.target;`).
            let signature = checker.get_signature_from_declaration_exported(member);
            let result = checker.get_return_type_of_signature_exported(signature);
            interfaces_of_type(checker, result, &mut named);
            for named in named {
                if found.contains(&named) && held.insert(named) {
                    pending.push(named);
                }
            }
        }
    }
    while let Some(interface) = pending.pop() {
        for base in heritage_interfaces(checker, interface, Kind::ExtendsKeyword) {
            if held.insert(base) {
                pending.push(base);
            }
        }
        let members = interface
            .as_interface_declaration()
            .members()
            .nodes()
            .to_vec();
        for &member in &members {
            if !exported_member(member, &members) {
                continue;
            }
            let types = member
                .parameters()
                .iter()
                .filter_map(|parameter| parameter.type_node())
                .chain(member.type_node())
                .collect::<Vec<_>>();
            for ty in types {
                let mut named = HashSet::default();
                named_interfaces(checker, ty, true, &mut named, &mut HashSet::default());
                for named in named {
                    if found.contains(&named) && held.insert(named) {
                        pending.push(named);
                    }
                }
            }
        }
    }
}

/// The files outside the reached ones that declare a behaviour the entry's handles can reach.
fn implementer_files<S>(
    checker: &mut Checker,
    inventories: &[(load::File, S, Vec<P<Node>>)],
    reached: &HashSet<PathBuf>,
    host_base: Option<P<Node>>,
    found: &HashSet<P<Node>>,
    reached_classes: &HashSet<P<Node>>,
) -> Vec<PathBuf> {
    let mut implementers = Vec::new();
    for (file, _, inventory) in inventories {
        if reached.contains(&file.path) {
            continue;
        }
        for &node in inventory {
            // A program exists for a class that extends the host's base, decorated or not:
            // the call graph's behaviour check keeps a class that merely carries a decorator out.
            if node.kind() != Kind::ClassDeclaration
                || !crate::initialization::extends_host_behaviour(checker, node, host_base)
            {
                continue;
            }
            let (exposed, chain) = exposed_interfaces(checker, node);
            // A class below one the entry reaches is a possible target of a handle typed by
            // the base, so its calls belong to the program as well.
            if exposed.iter().any(|interface| found.contains(interface))
                || chain.iter().any(|base| reached_classes.contains(base))
            {
                implementers.push(file.path.clone());
                break;
            }
        }
    }
    implementers
}

/// The interface declarations named by the `token` clauses of a class or interface, through the
/// aliases that stand for them.
pub(super) fn heritage_interfaces(
    checker: &mut tsrs_checker::Checker,
    node: P<Node>,
    token: Kind,
) -> Vec<P<Node>> {
    crate::generics::heritage::declarations(
        checker,
        node,
        Some(token),
        crate::generics::heritage::Aliases::Interfaces,
    )
    .into_iter()
    .filter(|declaration| declaration.kind() == Kind::InterfaceDeclaration)
    .collect()
}
