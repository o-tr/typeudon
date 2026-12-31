use super::*;
use crate::files::GlobalPosition as _;

impl Registration<'_> {
    /// What the name `node` refers to, for the analysis of the code a held behaviour's calls can
    /// run before its first event.
    pub(super) fn register_bindings(&mut self, node: P<Node>, project: &ProjectNodes) {
        if !self.checked.generated.record_behaviour_bindings
            || !matches!(node.kind(), Kind::Identifier | Kind::PrivateIdentifier)
        {
            return;
        }
        let source = self.input.text;
        let Some(start) = node.global_pos() else {
            return;
        };
        let Some(symbol) = self.checker.symbol_at(node) else {
            return;
        };
        let mut bound = Vec::new();
        for declaration in symbol.declarations() {
            self.bound_by(declaration, node, project, &mut bound);
        }
        self.checked.erased.bindings.insert(
            SourceOffset(tsrs_scanner::skip_trivia(source, start)),
            bound,
        );
    }

    fn bound_by(
        &mut self,
        declaration: &P<Node>,
        at: P<Node>,
        project: &ProjectNodes,
        into: &mut Vec<Bound>,
    ) {
        let source = self.input.text;
        if !project.contains(declaration) {
            into.push(Bound::Data);
            return;
        }
        match declaration.kind() {
            Kind::MethodDeclaration
            | Kind::GetAccessor
            | Kind::SetAccessor
            | Kind::FunctionDeclaration => into.push(
                declaration
                    .name()
                    .and_then(|name| name.global_pos())
                    .map_or(Bound::Dynamic, |name| {
                        Bound::Code(SourceOffset(tsrs_scanner::skip_trivia(source, name)))
                    }),
            ),
            Kind::MethodSignature => {
                if !self.bound_by_implementers(declaration, at, project, into) {
                    into.push(Bound::Dynamic);
                }
            }
            Kind::PropertyDeclaration
            | Kind::Parameter
            | Kind::VariableDeclaration
            | Kind::ClassDeclaration
            | Kind::EnumDeclaration
            | Kind::EnumMember => into.push(Bound::Data),
            // Why a binding element is not data: `const { Fire } = helper` reads, and so
            // runs, the accessor `Fire`, and the checker binds its one identifier to the
            // element.
            _ => into.push(Bound::Dynamic),
        }
    }

    /// The code a call of a method of a plain interface can run: the member of that name in each
    /// class the interface's type admits. Why the classes and not every method of that name: a
    /// value of the interface type is an object assignable to it, and a class whose instances are
    /// not assignable is not one. Why a class with type parameters is taken without asking: its
    /// declared type holds the parameters themselves, which an instantiation is assignable to
    /// where the declared type may not be. `false` for an interface the walk below cannot name
    /// (a generic one, one the library declares), and the name then reaches every method of its
    /// name.
    fn bound_by_implementers(
        &mut self,
        member: &P<Node>,
        at: P<Node>,
        project: &ProjectNodes,
        into: &mut Vec<Bound>,
    ) -> bool {
        let source = self.input.text;
        // A type alias of an object type, as `Adapter` is written, names its members as
        // an interface does.
        let Some(interface) = member.parent().and_then(|parent| match parent.kind() {
            Kind::InterfaceDeclaration => Some(parent),
            Kind::TypeLiteral => parent
                .parent()
                .filter(|alias| alias.kind() == Kind::TypeAliasDeclaration),
            _ => None,
        }) else {
            return false;
        };
        let (Some(name), Some(interface_name)) = (member.name(), interface.name()) else {
            return false;
        };
        if !interface.type_parameters().is_empty() || name.kind() != Kind::Identifier {
            return false;
        }
        let Some(interface_symbol) = self.checker.symbol_at(interface_name) else {
            return false;
        };
        let interface_type = self
            .checker
            .get_declared_type_of_symbol_exported(interface_symbol);
        // Why the receiver must itself fit the interface: a class that fits the receiver then fits
        // the interface. `Pick<Registry, "Fire">` keeps the member's declaration and does not, and
        // a class can fit it without fitting `Registry`.
        let Some(receiver) = at
            .parent()
            .filter(|parent| {
                parent.kind() == Kind::PropertyAccessExpression
                    && parent.as_property_access_expression().name() == at
            })
            .map(|parent| parent.as_property_access_expression().expression())
        else {
            return false;
        };
        let receiver_type = self.checker.type_at(receiver);
        if !self
            .checker
            .is_type_assignable_to_exported(receiver_type, interface_type)
        {
            return false;
        }
        for &class in &project.classes {
            let Some(class_name) = class.name() else {
                // An anonymous class expression has no symbol to ask for its type.
                self.push_members(class, name.text(), source, into);
                continue;
            };
            let Some(class_symbol) = self.checker.symbol_at(class_name) else {
                return false;
            };
            // Why the class itself too: a class object whose static method fits the interface is
            // a value of it.
            let constructor = crate::check::element_types::symbol_type(self.checker, class_symbol);
            if self
                .checker
                .is_type_assignable_to_exported(constructor, interface_type)
                && let Some(property) = self
                    .checker
                    .get_property_of_type_exported(constructor, name.text())
            {
                for declaration in property.declarations() {
                    self.bound_by_member(declaration, at, project, into);
                }
            }
            let instance = self
                .checker
                .get_declared_type_of_symbol_exported(class_symbol);
            if class.type_parameters().is_empty()
                && !self
                    .checker
                    .is_type_assignable_to_exported(instance, interface_type)
            {
                continue;
            }
            match self
                .checker
                .get_property_of_type_exported(instance, name.text())
            {
                Some(property) => {
                    for declaration in property.declarations() {
                        self.bound_by_member(declaration, at, project, into);
                    }
                }
                None => return false,
            }
        }
        // A function declared in a namespace or a module is a value of the interface as well.
        for function in project.functions.get(name.text()).into_iter().flatten() {
            self.bound_by(function, at, project, into);
        }
        // Why `Data` when no class qualifies: an empty set of bindings reads as a name the checker
        // did not bind, which reaches every method of the name.
        if into.is_empty() {
            into.push(Bound::Data);
        }
        true
    }

    /// What a class's own member of the interface's name runs. Why a signature is `Dynamic` and
    /// not resolved again: a class and an interface of one name share a type, so the lookup can
    /// return the interface's own signature, and resolving that starts this scan over.
    fn bound_by_member(
        &mut self,
        declaration: &P<Node>,
        at: P<Node>,
        project: &ProjectNodes,
        into: &mut Vec<Bound>,
    ) {
        if declaration.kind() == Kind::MethodSignature {
            into.push(Bound::Dynamic);
        } else {
            self.bound_by(declaration, at, project, into);
        }
    }

    fn push_members(&self, class: P<Node>, name: &str, source: &str, into: &mut Vec<Bound>) {
        for member in class.members() {
            if member.name().is_some_and(|member| member.text() == name)
                && let Some(start) = member.name().and_then(|member| member.global_pos())
            {
                into.push(Bound::Code(SourceOffset(tsrs_scanner::skip_trivia(
                    source, start,
                ))));
            }
        }
    }
}

/// The project's nodes, with the lists `bound_by_implementers` would otherwise rebuild from the
/// whole set on every call of an interface method. Why sorted by offset: the same source gives
/// the same facts.
#[derive(Default)]
pub(super) struct ProjectNodes {
    set: HashSet<P<Node>>,
    classes: Vec<P<Node>>,
    functions: HashMap<String, Vec<P<Node>>>,
}

impl ProjectNodes {
    pub(super) fn new(set: HashSet<P<Node>>) -> Self {
        let mut classes: Vec<P<Node>> = set
            .iter()
            .copied()
            .filter(|node| matches!(node.kind(), Kind::ClassDeclaration | Kind::ClassExpression))
            .collect();
        classes.sort_by_key(|node| node.global_pos());
        let mut functions: HashMap<String, Vec<P<Node>>> = HashMap::default();
        for node in set
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::FunctionDeclaration)
        {
            if let Some(name) = node.name() {
                functions
                    .entry(name.text().to_owned())
                    .or_default()
                    .push(node);
            }
        }
        for list in functions.values_mut() {
            list.sort_by_key(|node| node.global_pos());
        }
        Self {
            set,
            classes,
            functions,
        }
    }
}

impl std::ops::Deref for ProjectNodes {
    type Target = HashSet<P<Node>>;
    fn deref(&self) -> &HashSet<P<Node>> {
        &self.set
    }
}
