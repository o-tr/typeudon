//! Stored references to Unity objects must admit `null`: an object can be destroyed from outside
//! the program, and a destroyed object reads as `null`. Fields and module variables outlive an
//! event, so they are checked; locals, parameters and returns are not.
use super::constructions::Constructions;
use super::function_timing::{Runs, capture, suspends};
use super::registration::SymbolAt;
use super::*;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;

mod owner_results;

/// How deep a stored type is followed. A recursive generic such as `N<T> { next: N<T[]> | null }`
/// makes a new type at every level, so no set of seen types ends it.
const DEPTH: usize = 32;

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum OwnerValue {
    Storage(P<Node>, bool),
    Result(P<Node>),
}

#[derive(Default)]
struct OwnerProofs {
    memo: HashMap<OwnerValue, Option<P<Node>>>,
    results: Option<owner_results::OwnerResults>,
}

/// Where the program uses each name, for the exemption. Why built once for the whole check and
/// only when a field asks: a scan of the program per field is quadratic in its classes.
pub struct UseSites {
    /// Every node of the program.
    nodes: std::rc::Rc<[P<Node>]>,
    /// The identifiers that name each symbol, an import's alias counted as what it names.
    identifiers: Option<HashMap<P<tsrs_ast::Symbol>, Vec<P<Node>>>>,
    /// The property and string element accesses, by the member name they spell.
    members: Option<HashMap<String, Vec<P<Node>>>>,
    constructions: Option<std::rc::Rc<Constructions>>,
    owner_proofs: Option<Box<OwnerProofs>>,
}

impl UseSites {
    pub fn new(nodes: &[P<Node>]) -> Self {
        Self::from_shared(nodes.into())
    }

    pub(super) fn from_shared(nodes: std::rc::Rc<[P<Node>]>) -> Self {
        Self {
            nodes,
            identifiers: None,
            members: None,
            constructions: None,
            owner_proofs: None,
        }
    }

    fn owner_proofs(&mut self) -> &mut OwnerProofs {
        self.owner_proofs.get_or_insert_with(Default::default)
    }

    fn constructions(&mut self, checker: &mut Checker) -> std::rc::Rc<Constructions> {
        let nodes = self.nodes.clone();
        self.constructions
            .get_or_insert_with(|| std::rc::Rc::new(Constructions::collect(checker, &nodes)))
            .clone()
    }

    fn identifiers(&mut self, checker: &mut Checker, symbol: P<tsrs_ast::Symbol>) -> Vec<P<Node>> {
        let nodes = self.nodes.clone();
        let identifiers = self.identifiers.get_or_insert_with(|| {
            let mut identifiers = HashMap::<_, Vec<_>>::default();
            for node in nodes.iter() {
                if node.kind() != Kind::Identifier {
                    continue;
                }
                let Some(mut symbol) = checker.symbol_at(*node) else {
                    continue;
                };
                // An import may rename what it names.
                if symbol.flags().intersects(SymbolFlags::Alias) {
                    symbol = checker.get_aliased_symbol(symbol);
                }
                identifiers.entry(symbol).or_default().push(*node);
            }
            identifiers
        });
        identifiers.get(&symbol).cloned().unwrap_or_default()
    }

    /// The accesses that name the member `name` of what may be an instance of `class`: an object
    /// typed as the class, as one derived from it or as any type an instance can be seen through,
    /// such as an interface or a union.
    fn accesses(
        &mut self,
        checker: &mut Checker,
        name: &str,
        class: P<tsrs_ast::Symbol>,
    ) -> Vec<P<Node>> {
        let nodes = self.nodes.clone();
        let members = self.members.get_or_insert_with(|| {
            let mut members = HashMap::<_, Vec<_>>::default();
            for node in nodes.iter() {
                if let Some((member, _)) = member_access(*node) {
                    members.entry(member).or_default().push(*node);
                }
            }
            members
        });
        let instance = checker.get_declared_type_of_symbol_exported(class);
        let mut accesses = members.get(name).cloned().unwrap_or_default();
        accesses.retain(|node| {
            member_access(*node).is_some_and(|(_, object)| {
                let receiver = element_types::type_at(checker, object);
                receiver.symbol() == Some(class)
                    || checker.is_type_assignable_to_exported(instance, receiver)
                    || checker.is_type_assignable_to_exported(receiver, instance)
            })
        });
        accesses
    }

    /// The actual running behaviour held by this checked field read, if the
    /// existing complete constructor/initializer and all-write proof owns it.
    /// The member's type alone does not say what instance it holds.
    pub(super) fn running_behaviour(
        &mut self,
        checker: &mut Checker,
        receiver: P<Node>,
    ) -> Option<P<Node>> {
        if receiver.kind() == Kind::CallExpression {
            return self.running_result(checker, receiver);
        }
        let parameter_read = receiver.kind() == Kind::Identifier;
        let symbol = if parameter_read {
            super::registration::use_symbol(checker, receiver)?
        } else {
            super::registration::MemberAccess::checked(receiver, checker)?.symbol(checker)?
        };
        let [declaration] = symbol.declarations() else {
            return None;
        };
        let declaration = *declaration;
        if parameter_read && declaration.kind() != Kind::Parameter {
            return None;
        }
        if !parameter_read
            && declaration.kind() != Kind::PropertyDeclaration
            && !declaration.parent().is_some_and(|parent| {
                tsrs_ast::is_parameter_property_declaration(declaration, parent)
            })
        {
            return None;
        }
        let key = OwnerValue::Storage(declaration, parameter_read);
        if let Some(known) = self.owner_proofs().memo.get(&key) {
            return *known;
        }
        let ty = element_types::symbol_type(checker, symbol);
        let result = ty.symbol().and_then(|symbol| {
            let [class] = symbol.declarations() else {
                return None;
            };
            let class = *class;
            (class.kind() == Kind::ClassDeclaration
                && super::nominal_behaviours::body_class(checker, class)
                && if parameter_read {
                    declaration
                        .parent()
                        .and_then(|constructor| constructor.parent())
                        .is_some_and(|owner| {
                            is_owner_parameter(checker, receiver, owner, symbol, self)
                        })
                } else {
                    holds_only_the_running_behaviour(checker, declaration, ty, self)
                })
            .then_some(class)
        });
        self.owner_proofs().memo.insert(key, result);
        result
    }
}

/// Refuses a field or module variable whose declared type stores a Unity object without `null`: directly, as the
/// element of an array or collection, or in a member of a record it holds. `fields` is the file whose
/// declarations are checked and `uses` the whole program's use sites, which the exemption reads.
pub fn validate(checker: &mut Checker, fields: &[P<Node>], uses: &mut UseSites) -> Result<()> {
    for node in fields {
        let parent = node.parent();
        let field = match node.kind() {
            // An abstract field stores nothing: what implements it is checked.
            Kind::PropertyDeclaration => {
                !node.modifier_flags().contains(ModifierFlags::Abstract)
                    && parent.is_some_and(|parent| {
                        matches!(
                            parent.kind(),
                            Kind::ClassDeclaration | Kind::ClassExpression
                        )
                    })
            }
            Kind::Parameter => parent
                .is_some_and(|parent| tsrs_ast::is_parameter_property_declaration(*node, parent)),
            _ => false,
        };
        let variable = is_module_variable(*node);
        let Some(name) = node
            .name()
            .filter(|name| field || variable && name.kind() == Kind::Identifier)
        else {
            continue;
        };
        let Some(symbol) = checker.symbol_at(name) else {
            continue;
        };
        let ty = element_types::symbol_type(checker, symbol);
        let Some(found) = stored_without_null(checker, ty, &mut HashSet::default(), 0) else {
            continue;
        };
        if field && holds_only_the_running_behaviour(checker, *node, ty, uses) {
            continue;
        }
        let declared = checker.type_to_string_exported(ty);
        let object = checker.type_to_string_exported(found);
        let place = if field {
            "a field"
        } else {
            "a module variable"
        };
        typeudon_hir::bail_unsupported!(
            "{place} of type `{declared}` stores `{object}` without `null`, which is unsupported: a Unity object can be destroyed from outside, and then reads as `null`. Write `{object} | null` (an array: `({object} | null)[]`) and test it where it is used: `this.field?.member`, or read it into a `const` and return early on `null`"
        );
    }
    Ok(())
}

/// Records `node` when it reads a Unity object that the checker types without `null`: a variable,
/// a property, an element or the value of an `await`. Why: the checker keeps that type across an
/// `await`, while the object can be destroyed, so the analysis of what runs after a suspension
/// (`stale_narrowings`) needs to know which reads rely on it.
pub fn record_read(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
) {
    let declaration_lookup = match node.kind() {
        Kind::Identifier => Some(checker.symbol_at(node)),
        Kind::PropertyAccessExpression => Some(super::called_body::declared_symbol(checker, node)),
        Kind::ElementAccessExpression | Kind::AwaitExpression => None,
        _ => return,
    };
    // Why the declaration first: asking for the type at a read walks the flow of the function,
    // which only a place declared to hold a Unity object pays for. A class named as a value has
    // the class's symbol, not a variable's.
    if let Some(symbol) = declaration_lookup {
        let Some(symbol) = symbol.filter(|symbol| {
            symbol.declarations().iter().any(|declaration| {
                matches!(
                    declaration.kind(),
                    Kind::VariableDeclaration
                        | Kind::BindingElement
                        | Kind::Parameter
                        | Kind::PropertyDeclaration
                        | Kind::PropertySignature
                        | Kind::ShorthandPropertyAssignment
                        | Kind::GetAccessor
                )
            })
        }) else {
            return;
        };
        let declared = element_types::symbol_type(checker, symbol);
        let holds = if declared.flags().intersects(TypeFlags::Union) {
            let members = declared.types().to_vec();
            members
                .into_iter()
                .any(|member| is_unity_object(checker, member))
        } else {
            is_unity_object(checker, declared)
        };
        // Why not a getter declared without `null`: what it answers is made when it is read.
        // One that admits `null` is narrowed by the checker as a field is, across an `await` too.
        if holds
            && !nullability::may_be_absent(declared)
            && symbol
                .declarations()
                .iter()
                .any(|declaration| declaration.kind() == Kind::GetAccessor)
        {
            return;
        }
        // `any` here is the compiler's own `let _optional = void 0` of a lowered `?.`, which
        // takes the type of what it is assigned.
        if !holds && !declared.flags().intersects(TypeFlags::Any) {
            // An array or record that holds Unity objects without `null`: its elements need a
            // test where a function captured it.
            if is_captured(checker, node, checked)
                && stored_without_null(checker, declared, &mut HashSet::default(), 0).is_some()
                && let Ok(start) = super::views::offset(node, source)
                && let Some(end) = node.global_end()
            {
                checked
                    .captured_unity_reads
                    .insert(InstanceSpan::authored(start, end));
            }
            return;
        }
    }
    let ty = checker.type_at(node);
    let present = if ty.flags().intersects(TypeFlags::Union) {
        let members = ty.types().to_vec();
        members
            .into_iter()
            .all(|member| is_unity_object(checker, member))
    } else {
        is_unity_object(checker, ty)
    };
    if present
        && let Ok(start) = super::views::offset(node, source)
        && let Some(end) = node.global_end()
    {
        checked
            .unity_reads
            .insert(InstanceSpan::authored(start, end));
        if is_captured(checker, node, checked) {
            checked
                .captured_unity_reads
                .insert(InstanceSpan::authored(start, end));
        }
    }
}

/// Whether `node` reads through a variable declared outside a function that may run later than
/// the code around it: a test made out there does not hold when it does.
fn is_captured(checker: &mut Checker, node: P<Node>, checked: &mut CheckedSource) -> bool {
    match capture(checker, node, checked) {
        Some((Runs::Later, _)) => true,
        // Why the declaring function too: a local function is lowered apart from its callers, so
        // a wait between the test and a call of it is not seen in its body.
        Some((_, home)) => home.is_some_and(suspends),
        None => false,
    }
}

/// Whether `node` declares a variable of a module or namespace, by name or in a pattern.
fn is_module_variable(node: P<Node>) -> bool {
    if !matches!(
        node.kind(),
        Kind::VariableDeclaration | Kind::BindingElement
    ) {
        return false;
    }
    let mut current = node;
    while let Some(parent) = current.parent() {
        match parent.kind() {
            Kind::VariableStatement => {
                return !parent.modifier_flags().contains(ModifierFlags::Ambient)
                    && parent.parent().is_some_and(|scope| {
                        matches!(scope.kind(), Kind::SourceFile | Kind::ModuleBlock)
                    });
            }
            Kind::VariableDeclarationList
            | Kind::VariableDeclaration
            | Kind::BindingElement
            | Kind::ObjectBindingPattern
            | Kind::ArrayBindingPattern => current = parent,
            _ => return false,
        }
    }
    false
}

/// The first Unity object type that `ty` stores without `null` beside it.
fn stored_without_null(
    checker: &mut Checker,
    ty: P<Type>,
    seen: &mut HashSet<P<Type>>,
    depth: usize,
) -> Option<P<Type>> {
    if depth > DEPTH || !seen.insert(ty) {
        return None;
    }
    if ty.flags().intersects(TypeFlags::Union) {
        let members = ty.types().to_vec();
        let nullable = members.iter().copied().any(nullability::is_null);
        return members.into_iter().find_map(|member| {
            if is_unity_object(checker, member) {
                (!nullable).then_some(member)
            } else {
                stored_without_null(checker, member, seen, depth + 1)
            }
        });
    }
    if is_unity_object(checker, ty) {
        return Some(ty);
    }
    if !ty.flags().intersects(TypeFlags::Object) {
        return None;
    }
    if ty.object_flags().intersects(ObjectFlags::Reference) {
        let arguments = crate::type_arguments(checker, ty).to_vec();
        if let Some(found) = arguments
            .into_iter()
            .find_map(|argument| stored_without_null(checker, argument, seen, depth + 1))
        {
            return Some(found);
        }
    }
    if !is_project_record(ty) {
        return None;
    }
    let indexed = checker.get_index_infos_of_type_exported(ty).to_vec();
    if let Some(found) = indexed
        .into_iter()
        .find_map(|info| stored_without_null(checker, info.value_type(), seen, depth + 1))
    {
        return Some(found);
    }
    let properties = checker.get_properties_of_type_exported(ty).to_vec();
    properties.into_iter().find_map(|property| {
        if property.flags().intersects(SymbolFlags::Method) {
            return None;
        }
        let held = checker.get_type_of_symbol_exported(property);
        stored_without_null(checker, held, seen, depth + 1)
    })
}

/// An interface, type literal or object literal the project wrote. A class is left out: its own
/// declarations are checked.
fn is_project_record(ty: P<Type>) -> bool {
    ty.symbol().is_some_and(|symbol| {
        !symbol.flags().intersects(SymbolFlags::Class)
            && !symbol.declarations().is_empty()
            && symbol.declarations().iter().all(|declaration| {
                matches!(
                    declaration.kind(),
                    Kind::InterfaceDeclaration
                        | Kind::TypeLiteral
                        | Kind::ObjectLiteralExpression
                        | Kind::MappedType
                ) && !is_host_or_library(*declaration)
            })
    })
}

pub fn is_host_or_library(declaration: P<Node>) -> bool {
    is_host_declaration(declaration)
        || tsrs_ast::get_source_file_of_node(declaration)
            .is_some_and(|file| file.is_declaration_file.get())
}

pub(super) use super::host_registry::is_host_declaration;

/// Whether `ty` is a class the host declares as a Unity object, or a class derived from one, as
/// every behaviour is.
fn is_unity_object(checker: &mut Checker, ty: P<Type>) -> bool {
    let Some(symbol) = ty.symbol() else {
        return false;
    };
    // An interface that extends a Unity object, as the projection of a behaviour class is, names
    // one too.
    if !symbol
        .flags()
        .intersects(SymbolFlags::Class | SymbolFlags::Interface)
    {
        return false;
    }
    crate::check::inheritance::with_bases(checker, ty)
        .into_iter()
        .filter_map(|above| above.symbol())
        .any(|symbol| {
            symbol.declarations().iter().any(|declaration| {
                declaration.kind() == Kind::ClassDeclaration
                    && is_host_declaration(*declaration)
                    && declaration
                        .name()
                        .is_some_and(|name| host_registry::is_unity_object_class(name.text()))
            })
        })
}

/// Whether the field `node` declares is only ever the behaviour whose code is running, which is
/// alive while it runs: every value it is given is `this` inside the class of its type, or a
/// constructor parameter that only ever receives that.
fn holds_only_the_running_behaviour(
    checker: &mut Checker,
    node: P<Node>,
    ty: P<Type>,
    uses: &mut UseSites,
) -> bool {
    let Some(behaviour) = ty.symbol().filter(|_| is_unity_object(checker, ty)) else {
        return false;
    };
    // A parameter property names two symbols; a member access resolves to the class's.
    let Some(owner) = (if node.kind() == Kind::Parameter {
        node.parent().and_then(|constructor| constructor.parent())
    } else {
        node.parent()
    }) else {
        return false;
    };
    let Some(name) = node.name() else {
        return false;
    };
    if node.modifier_flags().contains(ModifierFlags::Static) {
        return false;
    }
    // A host object is never the running behaviour, so a class nothing constructs does not exempt
    // one. A field of a type parameter is judged on a copy of its class for the type arguments,
    // which the program's `new` expressions do not name, so what constructs it is unknown.
    if behaviour
        .declarations()
        .iter()
        .any(|declaration| is_host_declaration(*declaration))
        || depends_on_type_parameter(checker, node, owner)
    {
        return false;
    }
    let mut filled = match node.kind() {
        Kind::PropertyDeclaration => match node.initializer() {
            Some(value) if is_this_of(checker, value, behaviour) => true,
            Some(_) => return false,
            None => false,
        },
        _ => {
            let index = node.parent().and_then(|constructor| {
                constructor
                    .parameters()
                    .iter()
                    .position(|parameter| *parameter == node)
            });
            let constructed = index
                .is_some_and(|index| constructed_with_this(checker, owner, index, behaviour, uses));
            match constructed {
                true => true,
                false => return false,
            }
        }
    };
    let Some(class) = owner.name().and_then(|name| checker.symbol_at(name)) else {
        return false;
    };
    for access in &uses.accesses(checker, name.text(), class) {
        let Some(write) = value_flow::write_of(*access) else {
            continue;
        };
        // Why not a write that reads: `&&=` leaves an empty field empty.
        let Some(value) = write.value.filter(|_| !write.reads) else {
            return false;
        };
        if !is_this_of(checker, value, behaviour)
            && !is_owner_parameter(checker, value, owner, behaviour, uses)
        {
            return false;
        }
        filled = true;
    }
    filled
}

/// Whether what `field` holds may depend on a type argument of `owner`: its written type names a
/// type parameter, or it has no written type in a generic class.
fn depends_on_type_parameter(checker: &mut Checker, field: P<Node>, owner: P<Node>) -> bool {
    if owner.type_parameters().is_empty() {
        return false;
    }
    let Some(written) = field.type_node() else {
        return true;
    };
    let mut nodes = Vec::new();
    collect_nodes(written, &mut nodes);
    nodes.into_iter().any(|node| {
        node.kind() == Kind::Identifier
            && checker
                .symbol_at(node)
                .is_some_and(|symbol| symbol.flags().intersects(SymbolFlags::TypeParameter))
    })
}

/// The member name a property or string element access spells and the object it reads.
fn member_access(node: P<Node>) -> Option<(String, P<Node>)> {
    match node.kind() {
        Kind::PropertyAccessExpression => {
            let access = node.as_property_access_expression();
            Some((access.name().text().to_owned(), access.expression()))
        }
        Kind::ElementAccessExpression => {
            let access = node.as_element_access_expression();
            let key = access.argument_expression();
            (key.kind() == Kind::StringLiteral)
                .then(|| (key.text().to_owned(), access.expression()))
        }
        _ => None,
    }
}

/// Whether `value` reads a parameter of `owner`'s constructor that only ever receives the running
/// behaviour, and is not assigned again.
fn is_owner_parameter(
    checker: &mut Checker,
    value: P<Node>,
    owner: P<Node>,
    behaviour: P<tsrs_ast::Symbol>,
    uses: &mut UseSites,
) -> bool {
    if value.kind() != Kind::Identifier {
        return false;
    }
    let Some(symbol) = checker.symbol_at(value) else {
        return false;
    };
    let declarations = symbol.declarations();
    let [parameter] = declarations else {
        return false;
    };
    let parameter = *parameter;
    let Some(constructor) = parameter.parent().filter(|constructor| {
        parameter.kind() == Kind::Parameter
            && constructor.kind() == Kind::Constructor
            && constructor.parent() == Some(owner)
    }) else {
        return false;
    };
    let Some(index) = constructor
        .parameters()
        .iter()
        .position(|candidate| *candidate == parameter)
    else {
        return false;
    };
    let reassigned = uses.identifiers(checker, symbol).iter().any(|node| {
        node.text() == value.text()
            && value_flow::written_by(*node).is_some()
            && checker.symbol_at(*node) == Some(symbol)
    });
    !reassigned && constructed_with_this(checker, owner, index, behaviour, uses)
}

/// Whether `value` is `this` in an instance of the class `behaviour`.
fn is_this_of(checker: &mut Checker, value: P<Node>, behaviour: P<tsrs_ast::Symbol>) -> bool {
    super::nominal_behaviours::lexical_instance(value)
        .and_then(|class| class.name())
        .and_then(|name| checker.symbol_at(name))
        == Some(behaviour)
}

/// Whether every use of the class `owner` is a `new` that passes `this` at `index` or a type, so
/// that nothing else can construct it (a class nothing constructs holds nothing).
fn constructed_with_this(
    checker: &mut Checker,
    owner: P<Node>,
    index: usize,
    behaviour: P<tsrs_ast::Symbol>,
    uses: &mut UseSites,
) -> bool {
    let constructions = uses.constructions(checker);
    if !constructions.complete || constructions.is_extended(owner) {
        return false;
    }
    constructions.sites(owner).iter().all(|site| {
        site.arguments()
            .get(index)
            .is_some_and(|value| is_this_of(checker, *value, behaviour))
    })
}
