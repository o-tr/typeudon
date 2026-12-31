//! The interfaces a behaviour class exports a name set for.
//!
//! Why the layout is read from the interface declarations alone: a caller sees only the interface,
//! so every implementer has to export the names the interface alone determines. For ordinary methods
//! the fingerprint takes the types from the implementing method, so a method
//! that does not fit the interface's declared types changes the fingerprint instead of the names.
use super::*;
use crate::{InterfaceExport, InterfaceMember};
use tsrs_checker::{Checker, Type, TypeFlags};

/// The declarations that interface export descriptors are read from.
pub(super) struct Declarations<'a> {
    /// The class declaration of every class the program holds.
    pub classes: &'a HashMap<P<Symbol>, P<Node>>,
    /// The file and written name of every interface declared in the project.
    pub interfaces: &'a HashMap<P<Symbol>, (PathBuf, String, P<Node>)>,
}

/// A member as its declaration states it; two declarations of one member must agree on this.
#[derive(PartialEq)]
struct Signature {
    /// The name, whether the parameter may be left out, and the declared type.
    parameters: Vec<(String, bool, P<Type>)>,
    result: Option<P<Type>>,
}

/// The symbols of the interfaces and classes that `node` names after `token`, each once in turn.
fn heritage(checker: &mut Checker, node: P<Node>, token: Kind) -> Vec<P<Symbol>> {
    let mut symbols: Vec<P<Symbol>> = Vec::new();
    for declaration in crate::generics::heritage::declarations(
        checker,
        node,
        Some(token),
        crate::generics::heritage::Aliases::Interfaces,
    ) {
        let Some(name) = declaration.name() else {
            continue;
        };
        if let Some(symbol) = checker.symbol_at(name) {
            let symbol = canonical(checker, symbol);
            if symbols.last() != Some(&symbol) {
                symbols.push(symbol);
            }
        }
    }
    symbols
}

/// The declarations of a behaviour and of the classes of the program above it, nearest first. A
/// type-only class has the same bases as one that is part of the runtime program.
fn class_chain(
    checker: &mut Checker,
    declarations: &Declarations<'_>,
    class: P<Symbol>,
) -> Vec<P<Node>> {
    let Some(&node) = declarations.classes.get(&class) else {
        return Vec::new();
    };
    crate::check::inheritance::chain(checker, node)
        .into_iter()
        .take_while(|class| {
            class
                .name()
                .and_then(|name| checker.symbol_at(name))
                .is_some_and(|symbol| declarations.classes.contains_key(&symbol))
        })
        .collect()
}

/// The interfaces of `class`'s `implements` clauses and of those of the classes it extends, with
/// every interface they extend, each once.
fn closure(
    checker: &mut Checker,
    declarations: &Declarations<'_>,
    class: P<Symbol>,
) -> Vec<P<Symbol>> {
    let mut pending = Vec::new();
    for node in class_chain(checker, declarations, class) {
        pending.extend(heritage(checker, node, Kind::ImplementsKeyword));
    }
    let mut found = Vec::new();
    while let Some(interface) = pending.pop() {
        if found.contains(&interface) {
            continue;
        }
        found.push(interface);
        if let Some((_, _, node)) = declarations.interfaces.get(&interface) {
            pending.extend(heritage(checker, *node, Kind::ExtendsKeyword));
        }
    }
    found
}

/// The admitted methods of `interface` and of the interfaces it extends, by name. `None` when a
/// member is declared twice with different signatures, or an extended interface is not one the
/// project declares or is generic, so nothing can be exported for it.
fn flattened(
    checker: &mut Checker,
    declarations: &Declarations<'_>,
    interface: P<Symbol>,
    seen: &mut Vec<P<Symbol>>,
    members: &mut Vec<(String, Signature)>,
    blocked: &mut Vec<String>,
) -> Option<()> {
    if seen.contains(&interface) {
        return Some(());
    }
    seen.push(interface);
    let (_, _, node) = declarations.interfaces.get(&interface)?;
    if !node.type_parameters().is_empty() || interface.declarations().len() != 1 {
        return None;
    }
    let mut own: Vec<String> = Vec::new();
    for member in node.as_interface_declaration().members().nodes() {
        let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier) else {
            continue;
        };
        let name = name.text().to_owned();
        let overloaded = own.contains(&name);
        own.push(name.clone());
        let plain = member.kind() == Kind::MethodSignature
            && member.question_token().is_none()
            && member.type_parameters().is_empty()
            && member.parameters().iter().all(|parameter| {
                parameter
                    .name()
                    .is_some_and(|pattern| pattern.kind() == Kind::Identifier)
                    && parameter
                        .as_parameter_declaration()
                        .dot_dot_dot_token()
                        .is_none()
            });
        if overloaded || !plain {
            blocked.push(name);
            continue;
        }
        let parameters = member
            .parameters()
            .iter()
            .map(|parameter| {
                let name = parameter.name().map(|name| name.text().to_owned());
                let ty = parameter
                    .type_node()
                    .map(|ty| checker.get_type_from_type_node_exported(ty));
                (
                    name.unwrap_or_default(),
                    parameter.question_token().is_some(),
                    ty,
                )
            })
            .collect::<Vec<_>>();
        if parameters.iter().any(|(.., ty)| ty.is_none()) {
            blocked.push(name);
            continue;
        }
        let signature = Signature {
            parameters: parameters
                .into_iter()
                .filter_map(|(name, optional, ty)| Some((name, optional, ty?)))
                .collect(),
            result: member
                .type_node()
                .map(|ty| checker.get_type_from_type_node_exported(ty)),
        };
        match members.iter().find(|(known, _)| *known == name) {
            Some((_, known)) if *known != signature => return None,
            Some(_) => {}
            None => members.push((name, signature)),
        }
    }
    for base in heritage(checker, *node, Kind::ExtendsKeyword) {
        flattened(checker, declarations, base, seen, members, blocked)?;
    }
    Some(())
}

/// The interfaces that `interface` extends, directly or not.
pub(super) fn ancestors(
    checker: &mut Checker,
    declarations: &Declarations<'_>,
    interface: P<Symbol>,
) -> Vec<P<Symbol>> {
    let mut seen = vec![interface];
    let mut next = 0;
    while next < seen.len() {
        if let Some((_, _, node)) = declarations.interfaces.get(&seen[next]) {
            for base in heritage(checker, *node, Kind::ExtendsKeyword) {
                if !seen.contains(&base) {
                    seen.push(base);
                }
            }
        }
        next += 1;
    }
    seen.split_off(1)
}

#[derive(Clone, Copy)]
struct Callable {
    arity: usize,
    defaulted: bool,
}

/// The arity of each method of `class`'s chain that a wrapper can call, by name: a public
/// synchronous instance method whose parameters are plain identifiers, with no
/// rest. A name whose declaration cannot be called maps to `None`, and a name no project class of
/// the chain declares is absent, since it comes from the host's base or a declaration the program
/// does not hold and no wrapper is written for it. Why this mirrors `catalog::interface_wrappers`:
/// the linker decides before any class is lowered, and a class that leaves the segment out makes
/// every call through a handle of the interface throw.
fn callable_methods(
    checker: &mut Checker,
    declarations: &Declarations<'_>,
    class: P<Symbol>,
) -> HashMap<String, Option<Callable>> {
    use tsrs_ast::ModifierFlags;
    let mut methods: HashMap<String, Option<Callable>> = HashMap::default();
    for (depth, node) in class_chain(checker, declarations, class)
        .into_iter()
        .enumerate()
    {
        // The first class of the chain that declares a name decides it. The implementation of an
        // overloaded method is the declaration with a body; the signatures before it are not what
        // a wrapper calls.
        let mut declared_here: HashMap<String, Vec<&P<Node>>> = HashMap::default();
        for member in node.members().iter() {
            // A computed name has no text, and no wrapper calls a member by one.
            if let Some(name) = member
                .name()
                .filter(|name| name.kind() != Kind::ComputedPropertyName)
            {
                declared_here
                    .entry(name.text().to_owned())
                    .or_default()
                    .push(member);
            }
        }
        for (name, declared) in declared_here {
            if let Some(nearer) = methods.get_mut(&name) {
                // An override shares the root class layout. Its default and
                // exposed parameters cannot be proved by the nearer body alone.
                if nearer.as_ref().is_some_and(|method| method.defaulted) {
                    *nearer = None;
                }
                continue;
            }
            let direct = depth == 0 && declared.len() == 1;
            let declared = declared
                .iter()
                .find(|declared| declared.body().is_some())
                .or(declared.first())
                .expect("a name is recorded with a declaration");
            let method = declared.kind() == Kind::MethodDeclaration;
            let defaulted = method
                && declared
                    .parameters()
                    .iter()
                    .any(|p| p.as_parameter_declaration().initializer().is_some());
            // Only a direct, unambiguous implementation with the same Number
            // domain may use a wrapper without the class export's presence bits.
            let compatible = !defaulted
                || (direct
                    && declared.type_parameters().is_empty()
                    && declared.type_node().is_some_and(|ty| {
                        checker.get_type_from_type_node_exported(ty).flags() == TypeFlags::Void
                    })
                    && declared.parameters().iter().all(|p| {
                        p.question_token().is_none()
                            && p.type_node().is_some_and(|ty| {
                                checker.get_type_from_type_node_exported(ty).flags()
                                    == TypeFlags::Number
                            })
                    }));
            let callable = method
                && !declared.modifier_flags().intersects(
                    ModifierFlags::Private
                        | ModifierFlags::Protected
                        | ModifierFlags::Static
                        | ModifierFlags::Async,
                )
                && !name.starts_with(['_', '#'])
                // `Start` is the entry the host calls, which no wrapper stands behind; another
                // event's name is left to the catalog, which sees the signature.
                && name != "Start"
                && declared.parameters().iter().all(|parameter| {
                    let identifier = parameter
                        .name()
                        .is_some_and(|name| name.kind() == Kind::Identifier);
                    let parameter = parameter.as_parameter_declaration();
                    identifier
                        && parameter.dot_dot_dot_token().is_none()
                }) && compatible;
            methods.insert(
                name,
                callable.then(|| Callable {
                    arity: declared.parameters().len(),
                    defaulted,
                }),
            );
        }
    }
    methods
}

/// The members of `interface` a wrapper is written for, `None` when it cannot be exported.
fn admitted(
    checker: &mut Checker,
    declarations: &Declarations<'_>,
    interface: P<Symbol>,
) -> Option<Vec<InterfaceMember>> {
    let (mut seen, mut members, mut blocked) = (Vec::new(), Vec::new(), Vec::new());
    flattened(
        checker,
        declarations,
        interface,
        &mut seen,
        &mut members,
        &mut blocked,
    )?;
    let members: Vec<_> = members
        .into_iter()
        .filter(|(name, _)| !blocked.contains(name))
        .map(|(name, signature)| InterfaceMember {
            required_numbers_void: signature
                .result
                .is_some_and(|ty| ty.flags() == TypeFlags::Void)
                && signature
                    .parameters
                    .iter()
                    .all(|(_, optional, ty)| !*optional && ty.flags() == TypeFlags::Number),
            name,
            parameters: signature
                .parameters
                .into_iter()
                .map(|(name, ..)| name)
                .collect(),
        })
        .collect();
    (!members.is_empty()).then_some(members)
}

/// What the three consumers of interface exports (the refusal of an unoffered interface, the
/// projection's implemented set and the ABI emission) decide, computed once per class and
/// interface instead of once per consumer. A source generation owns one value of this type.
pub(super) struct Eligibility<'a> {
    pub declarations: Declarations<'a>,
    closures: HashMap<P<Symbol>, Vec<P<Symbol>>>,
    admitted: HashMap<P<Symbol>, Option<Vec<InterfaceMember>>>,
    callable: HashMap<P<Symbol>, HashMap<String, Option<Callable>>>,
    exports: HashMap<P<Symbol>, Vec<(P<Symbol>, InterfaceExport)>>,
}

impl<'a> Eligibility<'a> {
    pub(super) fn new(declarations: Declarations<'a>) -> Self {
        Self {
            declarations,
            closures: HashMap::default(),
            admitted: HashMap::default(),
            callable: HashMap::default(),
            exports: HashMap::default(),
        }
    }

    /// The interfaces of `class`'s `implements` clauses and of those of the classes it extends,
    /// with every interface they extend, each once.
    pub(super) fn closure(&mut self, checker: &mut Checker, class: P<Symbol>) -> Vec<P<Symbol>> {
        self.closures
            .entry(class)
            .or_insert_with(|| closure(checker, &self.declarations, class))
            .clone()
    }

    fn admitted(
        &mut self,
        checker: &mut Checker,
        interface: P<Symbol>,
    ) -> Option<Vec<InterfaceMember>> {
        self.admitted
            .entry(interface)
            .or_insert_with(|| admitted(checker, &self.declarations, interface))
            .clone()
    }

    /// Whether a wrapper can call `member` on `class`.
    fn offer(
        &mut self,
        checker: &mut Checker,
        class: P<Symbol>,
        member: &InterfaceMember,
    ) -> Option<Callable> {
        self.callable
            .entry(class)
            .or_insert_with(|| callable_methods(checker, &self.declarations, class))
            .get(&member.name)
            .copied()
            .flatten()
            .filter(|method| {
                method.arity == member.parameters.len()
                    && (!method.defaulted || member.required_numbers_void)
            })
    }

    /// The interfaces of `class`'s closure that could be exported but for a method of the class
    /// that no wrapper can call. Why a caller of a handle of one of them is refused instead: the
    /// class leaves the segment out, so the call would throw where Node's succeeds.
    pub(super) fn unoffered(
        &mut self,
        checker: &mut Checker,
        class: P<Symbol>,
    ) -> Vec<(P<Symbol>, String)> {
        let mut unoffered = Vec::new();
        for interface in self.closure(checker, class) {
            let Some(members) = self.admitted(checker, interface) else {
                continue;
            };
            if let Some(member) =
                members
                    .iter()
                    .find(|member| match self.offer(checker, class, member) {
                        None => true,
                        // A default relies on the required slots of this exact interface.
                        // An unnamed or ambiguous segment supplies no such contract.
                        Some(method) => {
                            method.defaulted
                                && !self
                                    .selected_exports(checker, class)
                                    .iter()
                                    .any(|(symbol, _)| *symbol == interface)
                        }
                    })
            {
                unoffered.push((interface, member.name.clone()));
            }
        }
        unoffered
    }

    /// What `class` exports for each interface of its closure. An interface that cannot be
    /// exported is left out, as are ambiguous declarations with the same qualified identity.
    /// Nothing here is an error, because a program that implements an interface
    /// only as a type must keep compiling.
    pub(super) fn of_class(
        &mut self,
        checker: &mut Checker,
        class: P<Symbol>,
    ) -> Vec<InterfaceExport> {
        self.selected_exports(checker, class)
            .iter()
            .map(|(_, export)| export.clone())
            .collect()
    }

    fn selected_exports(
        &mut self,
        checker: &mut Checker,
        class: P<Symbol>,
    ) -> &[(P<Symbol>, InterfaceExport)] {
        if !self.exports.contains_key(&class) {
            let exports = self.compute_exports(checker, class);
            self.exports.insert(class, exports);
        }
        &self.exports[&class]
    }

    fn compute_exports(
        &mut self,
        checker: &mut Checker,
        class: P<Symbol>,
    ) -> Vec<(P<Symbol>, InterfaceExport)> {
        // Resolve all identities in the closure before deciding which interfaces export.
        // An ineligible declaration can still claim the same identity as an eligible
        // one; filtering admission first could give it the other declaration's segment.
        let mut issued = Vec::new();
        let mut counts = HashMap::default();
        for interface in self.closure(checker, class) {
            let Some((path, name, _)) = self.declarations.interfaces.get(&interface) else {
                continue;
            };
            // An interface whose file has no usable identity is left out like any other that
            // cannot be exported: a class that implements it only as a type compiled before.
            let Ok(Some(module)) = super::super::identity(path) else {
                continue;
            };
            let identity = crate::qualified_type_identity(&module, name);
            *counts.entry(identity.clone()).or_insert(0usize) += 1;
            issued.push((interface, identity));
        }
        let mut exports = Vec::new();
        for (interface, identity) in issued {
            if counts[&identity] != 1 {
                continue;
            }
            let Some(mut members) = self.admitted(checker, interface) else {
                continue;
            };
            if members
                .iter()
                .any(|member| self.offer(checker, class, member).is_none())
            {
                continue;
            }
            members.sort_by(|a, b| a.name.encode_utf16().cmp(b.name.encode_utf16()));
            exports.push((interface, InterfaceExport { identity, members }));
        }
        exports.sort_by(|(_, a), (_, b)| a.identity.encode_utf16().cmp(b.identity.encode_utf16()));
        exports
    }
}
