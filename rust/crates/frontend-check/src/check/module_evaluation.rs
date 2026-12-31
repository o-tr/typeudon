//! Source evaluation dependencies survive enum and class erasure.
use super::CheckedSource;
use crate::files::GlobalPosition as _;
use crate::site::{InstancePosition, InstanceSpan};
use anyhow::Result;
use tsrs_ast::{Kind, ModifierFlags, Node, Symbol, SymbolFlags};
use tsrs_checker::Checker;
use typeudon_hir::{HashMap, HashSet};
mod dependencies;
mod dispatch;
use super::called_body::{TO_JSON, TO_STRING, is_to_json_name};
use super::code_free::ProjectCode;
use super::member_writes::{MemberWrite, member_write};
use super::value_flow::Accessed;
use dispatch::Dispatch;
use tsrs_core::P;

#[derive(Default)]
pub struct Evaluation {
    /// The name of the file a refusal's node is in: a call is followed into other modules.
    refused_in: Option<String>,
    bindings: HashSet<P<Symbol>>,
    classes: HashSet<P<Symbol>>,
    callables: HashSet<P<Node>>,
    ready: HashSet<P<Symbol>>,
    inner_ready: HashSet<P<Symbol>>,
    /// Referenced private fields installed before a static initializer can call project code.
    installed_private_fields: HashSet<P<Node>>,
    summaries: HashMap<Task, Dependencies>,
    validated: HashSet<Task>,
    /// The functions the module's evaluation has made a value of so far. A call through a
    /// function value can run one of these and no other.
    created: HashSet<P<Node>>,
    dispatch: Dispatch,
    code: ProjectCode,
    /// The `toString` and `toJSON` methods that turning a value into text runs, by the expression
    /// that does.
    text_calls: HashMap<P<Node>, Vec<P<Node>>>,
    /// The `JSON.stringify` calls that can run a `toJSON` held as a function value.
    text_values: HashSet<P<Node>>,
    /// The functions of each flattened namespace.
    namespace_functions: Vec<Vec<P<Symbol>>>,
    /// The index in `namespace_functions` of each member's statement.
    namespace_statements: HashMap<P<Node>, usize>,
}

/// What the evaluation of the whole text settled. The registration of a generic copy reads it here
/// and does not evaluate the module again: the order of the initializers and the bodies they run
/// are those of the text, whatever the copy binds. What a copy adds is its `Conversions`.
#[derive(Clone, Debug, Default)]
pub struct Evaluated {
    /// The module bindings, by the name of the declaration that gives each its value.
    initialized: HashSet<InstancePosition>,
    /// The private static fields installed before project code can reach them, by their names.
    installed_private_fields: HashSet<InstancePosition>,
}

/// The authored start of the name of `declaration`.
fn name_position(declaration: P<Node>, source: &str) -> Option<InstancePosition> {
    let start = declaration.name()?.global_pos()?;
    Some(InstancePosition::authored(tsrs_scanner::skip_trivia(
        source, start,
    )))
}

impl Evaluated {
    fn initializes(&self, symbol: P<Symbol>, source: &str) -> bool {
        symbol
            .value_declaration()
            .and_then(|declaration| name_position(declaration, source))
            .is_some_and(|name| self.initialized.contains(&name))
    }

    /// Those of `nodes` that are fields installed before project code can reach them.
    pub fn installed_private_fields(&self, nodes: &[P<Node>], source: &str) -> HashSet<P<Node>> {
        if self.installed_private_fields.is_empty() {
            return HashSet::default();
        }
        nodes
            .iter()
            .copied()
            .filter(|&node| {
                node.kind() == Kind::PropertyDeclaration
                    && name_position(node, source)
                        .is_some_and(|name| self.installed_private_fields.contains(&name))
            })
            .collect()
    }
}

/// The project methods that turning a value into text runs, as one registration resolved them.
/// Kept by position, so that those of every generic copy can be put into one evaluation.
#[derive(Clone, Debug, Default)]
pub struct Conversions {
    methods: HashMap<(InstanceSpan, Kind), HashSet<InstancePosition>>,
    /// The `JSON.stringify` calls that can run a `toJSON` held as a function value.
    values: HashSet<(InstanceSpan, Kind)>,
}

/// Where `node` is written. The kind is part of it: an expression and a node around it can share
/// their span.
fn place(node: P<Node>, source: &str) -> Option<(InstanceSpan, Kind)> {
    let start = tsrs_scanner::skip_trivia(source, node.global_pos()?);
    Some((
        InstanceSpan::authored(start, node.global_end()?),
        node.kind(),
    ))
}

impl Conversions {
    pub fn is_empty(&self) -> bool {
        self.methods.is_empty() && self.values.is_empty()
    }

    pub fn extend(&mut self, other: &Self) {
        for (place, methods) in &other.methods {
            self.methods.entry(*place).or_default().extend(methods);
        }
        self.values.extend(&other.values);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Task {
    Call(P<Node>),
    Construct(P<Node>),
}

#[derive(Clone, Default)]
struct Dependencies {
    reads: Vec<(P<Node>, P<Symbol>, bool)>,
    calls: Vec<Task>,
    unsupported: Option<P<Node>>,
    creates: Vec<P<Node>>,
    /// Whether it calls a function that the source does not name.
    indirect: bool,
}

fn canonical(checker: &mut Checker, symbol: P<Symbol>) -> P<Symbol> {
    if symbol.flags().contains(SymbolFlags::Alias) {
        checker.get_aliased_symbol(symbol)
    } else {
        symbol
    }
}

/// Whether `node` is a declaration of the module itself.
pub fn module_declaration(node: P<Node>, file: P<Node>) -> bool {
    node.parent() == Some(file)
        || (node.kind() == Kind::VariableDeclaration
            // A variable statement of the file, not a binding of one of its loops or blocks.
            && node
                .parent()
                .filter(|list| list.kind() == Kind::VariableDeclarationList)
                .and_then(|n| n.parent())
                .is_some_and(|statement| {
                    statement.kind() == Kind::VariableStatement && statement.parent() == Some(file)
                }))
}

/// Whether a declaration is owned by its source module rather than a lexical scope inside it.
/// A name bound by a pattern has the scope of the declaration that binds the pattern.
pub fn module_owned_declaration(declaration: P<Node>) -> bool {
    let root = tsrs_ast::get_root_declaration(declaration);
    tsrs_ast::get_source_file_of_node(root)
        .is_some_and(|file| module_declaration(root, file.as_node()))
}

/// Whether `node` declares a `toJSON` property that is no method, or writes to one.
fn holds_to_json_value(checker: &mut Checker, node: P<Node>) -> bool {
    let name = match node.kind() {
        Kind::PropertyAssignment
        | Kind::ShorthandPropertyAssignment
        | Kind::PropertyDeclaration
        | Kind::Parameter => node.name(),
        Kind::PropertyAccessExpression if super::value_flow::accessed(node).1 => node.name(),
        Kind::ElementAccessExpression => {
            return match member_write(checker, node) {
                Some(MemberWrite::Keyed(Accessed::Members(names))) => {
                    names.iter().any(|name| is_to_json_name(name))
                }
                Some(MemberWrite::Keyed(Accessed::Any)) => true,
                Some(
                    MemberWrite::Keyed(Accessed::Element(_))
                    | MemberWrite::Name(_)
                    | MemberWrite::Assign { .. }
                    | MemberWrite::Unnamed,
                )
                | None => false,
            };
        }
        _ => None,
    };
    name.is_some_and(|name| {
        matches!(name.kind(), Kind::Identifier | Kind::StringLiteral)
            && is_to_json_name(name.text())
    })
}

impl Evaluation {
    pub fn collect(&mut self, checker: &mut Checker, nodes: &[P<Node>], file: P<Node>) {
        self.dispatch.collect(checker, nodes);
        self.code.add(nodes);
        for &node in nodes {
            if matches!(
                node.kind(),
                Kind::FunctionDeclaration
                    | Kind::MethodDeclaration
                    | Kind::Constructor
                    | Kind::GetAccessor
                    | Kind::SetAccessor
            ) && node.body().is_some()
            {
                self.callables.insert(node);
            }
            let declared = tsrs_ast::get_root_declaration(node);
            let binding = module_declaration(declared, file)
                && matches!(
                    declared.kind(),
                    Kind::VariableDeclaration | Kind::ClassDeclaration | Kind::EnumDeclaration
                );
            let field = node.kind() == Kind::PropertyDeclaration
                && node.modifier_flags().contains(ModifierFlags::Static);
            if (binding || field)
                && let Some(name) = node.name()
                && let Some(symbol) = checker.get_symbol_at_location_exported(name)
            {
                self.bindings.insert(symbol);
                if node.kind() == Kind::ClassDeclaration {
                    self.classes.insert(symbol);
                }
            }
        }
    }

    /// Records the flattened namespaces, after `collect`. Their functions are declarations the
    /// module hoists, but in JavaScript none exists before its namespace is created, so each is
    /// a binding that the first member's statement initializes.
    pub fn collect_namespaces(
        &mut self,
        checker: &mut Checker,
        file: P<Node>,
        namespaces: &[Vec<String>],
    ) {
        if namespaces.is_empty() {
            return;
        }
        let members: HashMap<&str, usize> = namespaces
            .iter()
            .enumerate()
            .flat_map(|(index, names)| names.iter().map(move |name| (name.as_str(), index)))
            .collect();
        self.namespace_functions = vec![Vec::new(); namespaces.len()];
        for statement in children(file) {
            let declarations = match statement.kind() {
                Kind::VariableStatement => children(statement)
                    .into_iter()
                    .filter(|list| list.kind() == Kind::VariableDeclarationList)
                    .flat_map(children)
                    .collect(),
                _ => vec![statement],
            };
            for declaration in declarations {
                let Some(name) = declaration
                    .name()
                    .filter(|name| name.kind() == Kind::Identifier)
                else {
                    continue;
                };
                let Some(&index) = members.get(name.text()) else {
                    continue;
                };
                self.namespace_statements.insert(statement, index);
                if declaration.kind() == Kind::FunctionDeclaration
                    && let Some(symbol) = checker.get_symbol_at_location_exported(name)
                {
                    self.bindings.insert(symbol);
                    self.namespace_functions[index].push(symbol);
                }
            }
        }
    }

    /// What evaluating the text settled.
    pub fn evaluated(&self, source: &str) -> Evaluated {
        Evaluated {
            initialized: self
                .ready
                .iter()
                .filter_map(|symbol| name_position(symbol.value_declaration()?, source))
                .collect(),
            installed_private_fields: self
                .installed_private_fields
                .iter()
                .filter_map(|&field| name_position(field, source))
                .collect(),
        }
    }

    /// The conversions collected so far.
    pub fn conversions(&self, source: &str) -> Conversions {
        Conversions {
            methods: self
                .text_calls
                .iter()
                .filter_map(|(&node, methods)| {
                    let methods = methods
                        .iter()
                        .filter_map(|&method| name_position(method, source))
                        .collect();
                    Some((place(node, source)?, methods))
                })
                .collect(),
            values: self
                .text_values
                .iter()
                .filter_map(|&node| place(node, source))
                .collect(),
        }
    }

    /// Takes the conversions that other registrations of this text resolved.
    pub fn take_conversions(&mut self, nodes: &[P<Node>], source: &str, from: &Conversions) {
        for &node in nodes {
            let Some(place) = place(node, source) else {
                continue;
            };
            if let Some(methods) = from.methods.get(&place) {
                let methods: Vec<_> = methods
                    .iter()
                    .filter_map(|method| self.dispatch.method_at(source, method.offset))
                    .collect();
                self.text_calls.entry(node).or_default().extend(methods);
            }
            if from.values.contains(&place) {
                self.text_values.insert(node);
            }
        }
    }

    /// Reads which conversions registration resolved to a project `toString`: the one method of a
    /// direct call, and every `toString` of the project where a view dispatches on the built class.
    pub fn collect_text_calls(&mut self, nodes: &[P<Node>], source: &str, checked: &CheckedSource) {
        let calls = &checked.project_calls.template_text_methods;
        let views = &checked.view_facts.text_view_calls;
        if calls.is_empty() && views.is_empty() {
            return;
        }
        for &node in nodes {
            let direct = crate::site::Site::of_tsrs_expr(source, node)
                .and_then(|site| calls.get(&site))
                .and_then(|target| {
                    self.dispatch.method_at(
                        source,
                        crate::site::InstancePosition::from_oxc(target.method).offset,
                    )
                });
            let methods = if let Some(method) = direct {
                vec![method]
            } else if let (Some(start), Some(end)) = (node.global_pos(), node.global_end())
                && let Some(&(view, member)) = views.get(&crate::site::InstanceSpan::authored(
                    tsrs_scanner::skip_trivia(source, start),
                    end,
                ))
            {
                if checked
                    .view_facts
                    .class_views
                    .get(&view)
                    .is_some_and(|class| class.primitive_members.contains(&member))
                {
                    checked.view_facts.views[&view]
                        .implementations
                        .values()
                        .filter_map(|targets| match targets.get(&member) {
                            Some(crate::hir::ViewTarget::Method(method)) => {
                                self.dispatch.method_at(
                                    source,
                                    crate::site::InstancePosition::from_oxc(method.0).offset,
                                )
                            }
                            _ => None,
                        })
                        .collect()
                } else {
                    self.dispatch.named(TO_STRING)
                }
            } else {
                continue;
            };
            self.text_calls.insert(node, methods);
        }
    }

    /// `collect_text_calls`, for `JSON.stringify` (`stringify` is the library's declarations).
    ///
    /// Keep every candidate when the writer can visit an unknown value,
    /// including descendants of the argument or of a method result.
    pub fn collect_json_calls(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        stringify: &[P<Node>],
        source: &str,
        checked: &CheckedSource,
    ) {
        let calls: Vec<_> = nodes
            .iter()
            .copied()
            .filter(|&node| {
                node.kind() == Kind::CallExpression
                    && checker
                        .get_resolved_signature_exported(node)
                        .declaration()
                        .is_some_and(|declaration| stringify.contains(&declaration))
            })
            .collect();
        if calls.is_empty() {
            return;
        }
        let methods = self.dispatch.named(TO_JSON);
        // A property of that name that is no method, or that is written to, can hold any function
        // made so far.
        let values = self
            .dispatch
            .nodes()
            .iter()
            .any(|&node| holds_to_json_value(checker, node));
        if methods.is_empty() && !values {
            return;
        }
        for node in calls {
            if let Some(reached) = self.dispatch.json_methods(checker, node, source, checked) {
                if !reached.is_empty() {
                    self.text_calls.entry(node).or_default().extend(reached);
                }
                continue;
            }
            self.text_calls
                .entry(node)
                .or_default()
                .extend(methods.iter().copied());
            if values {
                self.text_values.insert(node);
            }
        }
    }

    pub fn refused_in(&self) -> Option<&str> {
        self.refused_in.as_deref()
    }

    /// A refusal placed at `node`, so that the driver can carry its position back to the
    /// author's text.
    fn refuse_at(&mut self, node: P<Node>, reason: &str) -> anyhow::Error {
        self.refused_in =
            tsrs_ast::get_source_file_of_node(node).map(|file| file.file_name().to_string());
        crate::files::at_node(typeudon_hir::Unsupported::reject(reason), node)
    }

    pub fn evaluate(&mut self, checker: &mut Checker, file: P<Node>) -> Result<()> {
        for statement in children(file) {
            // The module's evaluation is one synchronous run of its initializers.
            if !(!awaits(statement)) {
                return Err(self.refuse_at(
                    statement,
                    "project await outside an async function unsupported",
                ));
            }
            // Its functions are hoisted within the namespace, so all of them exist from its
            // first member.
            if let Some(&index) = self.namespace_statements.get(&statement) {
                self.ready
                    .extend(self.namespace_functions[index].iter().copied());
            }
            match statement.kind() {
                Kind::VariableStatement => {
                    for list in children(statement) {
                        if list.kind() == Kind::VariableDeclarationList {
                            for declaration in children(list) {
                                self.initialize(checker, declaration)?;
                            }
                        }
                    }
                }
                Kind::ClassDeclaration => self.class(checker, statement)?,
                Kind::EnumDeclaration => {
                    self.check(checker, statement)?;
                    // Each declaration of a merged enum adds its members when it runs, so the
                    // enum is whole, and a read of any member or reverse entry answers as the
                    // constant written for it, once the last one has.
                    let last = statement
                        .name()
                        .and_then(|name| checker.get_symbol_at_location_exported(name))
                        .and_then(|symbol| symbol.declarations().last().copied());
                    if last == Some(statement) {
                        self.publish(checker, statement);
                    }
                }
                _ => self.check(checker, statement)?,
            }
        }
        Ok(())
    }

    fn publish(&mut self, checker: &mut Checker, node: P<Node>) {
        if let Some(symbol) = node
            .name()
            .and_then(|n| checker.get_symbol_at_location_exported(n))
        {
            self.ready.insert(symbol);
        }
    }

    fn initialize(&mut self, checker: &mut Checker, declaration: P<Node>) -> Result<()> {
        if let Some(initializer) = declaration.initializer() {
            self.check(checker, initializer)?;
        }
        self.bind(checker, declaration)
    }

    /// Makes what `declaration` names. A pattern makes its names one by one, so the key and the
    /// default of one can read those before it and none after.
    fn bind(&mut self, checker: &mut Checker, declaration: P<Node>) -> Result<()> {
        let Some(pattern) = declaration.name().filter(|name| {
            matches!(
                name.kind(),
                Kind::ObjectBindingPattern | Kind::ArrayBindingPattern
            )
        }) else {
            self.publish(checker, declaration);
            return Ok(());
        };
        for &element in pattern.as_binding_pattern().elements().nodes() {
            if element.kind() != Kind::BindingElement {
                continue;
            }
            if let Some(key) = element.as_binding_element().property_name()
                && key.kind() == Kind::ComputedPropertyName
            {
                self.check(checker, key)?;
            }
            if let Some(initializer) = element.initializer() {
                self.check(checker, initializer)?;
            }
            self.bind(checker, element)?;
        }
        Ok(())
    }

    fn class(&mut self, checker: &mut Checker, class: P<Node>) -> Result<()> {
        // Heritage and computed keys run before the inner class binding exists.
        if let Some(expression) =
            super::inheritance::extends_clause(class).and_then(|entry| entry.expression())
        {
            self.check(checker, expression)?;
        }
        for child in children(class) {
            if child.kind() == Kind::Decorator {
                self.check(checker, child)?;
            }
        }
        for member in class.as_class_declaration().members().nodes() {
            for child in children(*member) {
                if matches!(child.kind(), Kind::ComputedPropertyName | Kind::Decorator) {
                    self.check(checker, child)?;
                }
            }
        }
        if let Some(symbol) = class
            .name()
            .and_then(|n| checker.get_symbol_at_location_exported(n))
        {
            self.inner_ready.insert(symbol);
        }
        // Why refused: a private static field is installed where it is declared, and code that runs
        // before it and reaches it throws, where the member renamed to a public name reads undefined.
        // Why only a field some code names: one nothing reads cannot be told from a public name.
        // Why refused and not guarded at run time: the guard would throw where the author wrote no
        // `throw`.
        let mut names = Vec::new();
        private_names(class, &mut names);
        let last_private_field = class
            .as_class_declaration()
            .members()
            .nodes()
            .iter()
            .filter(|member| {
                member.kind() == Kind::PropertyDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static)
                    && member
                        .name()
                        .is_some_and(|name| name.kind() == Kind::PrivateIdentifier)
            })
            .filter(|member| {
                let symbol = member
                    .name()
                    .and_then(|name| checker.get_symbol_at_location_exported(name));
                names.iter().any(|name| {
                    Some(*name) != member.name()
                        && symbol.is_some()
                        && checker.get_symbol_at_location_exported(*name) == symbol
                })
            })
            .map(|member| member.pos())
            .max();
        for member in class.as_class_declaration().members().nodes() {
            let runs_code = member.kind() == Kind::ClassStaticBlockDeclaration
                || (member.kind() == Kind::PropertyDeclaration
                    && member.modifier_flags().contains(ModifierFlags::Static));
            // Why the field's own initializer is read for a private name alone: its call cannot
            // reach the field either, but a name in it can name the field before it is installed.
            if runs_code && last_private_field == Some(member.pos()) {
                let mut own = Vec::new();
                private_names(*member, &mut own);
                if !(own.iter().all(|name| Some(*name) == member.name())) {
                    return Err(self.refuse_at(
                        *member,
                        "a private static field may be read before the declaration that installs it runs",
                    ));
                }
                // An indirect brand test can observe absence even from the field's
                // own initializer. Earlier initializers pass the inert check below.
                if member.initializer().is_none_or(|value| {
                    self.code
                        .runs_none(checker, value, Default::default(), &Default::default())
                }) {
                    self.installed_private_fields.insert(*member);
                }
            }
            if runs_code && last_private_field.is_some_and(|last| member.pos() < last) {
                // Why a block is refused whole: it holds statements, which `runs_none` does not
                // answer for. A private name is refused too: reading it is what throws.
                let mut own = Vec::new();
                private_names(*member, &mut own);
                let inert = member.kind() == Kind::PropertyDeclaration
                    && own.is_empty()
                    && member.initializer().is_none_or(|value| {
                        // No array type or library declaration is read here, so what needs one
                        // is taken as code.
                        self.code
                            .runs_none(checker, value, Default::default(), &Default::default())
                    });
                if !(inert) {
                    return Err(self.refuse_at(
                        *member,
                        "a private static field may be read before the declaration that installs it runs",
                    ));
                }
            }
            if member.kind() == Kind::PropertyDeclaration
                && member.modifier_flags().contains(ModifierFlags::Static)
            {
                self.initialize(checker, *member)?;
            } else if member.kind() == Kind::ClassStaticBlockDeclaration {
                self.check(checker, *member)?;
            }
        }
        self.publish(checker, class);
        Ok(())
    }

    fn check(&mut self, checker: &mut Checker, node: P<Node>) -> Result<()> {
        let mut root = Dependencies::default();
        self.scan(checker, node, &mut root);
        let mut pending = vec![root];
        let mut visited = HashSet::default();
        let mut indirect = false;
        while let Some(dependencies) = pending.pop() {
            if let Some(node) = dependencies.unsupported {
                return Err(self.refuse_at(
                    node,
                    "module initialization requires resolved source dispatch",
                ));
            }
            for (reference, symbol, inner) in dependencies.reads {
                if !(self.ready.contains(&symbol) || (inner && self.inner_ready.contains(&symbol)))
                {
                    return Err(
                        self.refuse_at(reference, "module binding used before initialization")
                    );
                }
            }
            self.created.extend(dependencies.creates);
            indirect |= dependencies.indirect;
            for declaration in dependencies.calls {
                self.visit(checker, declaration, &mut visited, &mut pending);
            }
            if pending.is_empty() && indirect {
                let created: Vec<_> = self.created.iter().copied().collect();
                for function in created {
                    self.visit(checker, Task::Call(function), &mut visited, &mut pending);
                }
            }
        }
        // Readiness grows monotonically; a successful call closure stays valid. Why not one
        // that calls a function value: a later call of it can reach functions made since.
        if !indirect {
            self.validated.extend(visited);
        }
        Ok(())
    }

    fn visit(
        &mut self,
        checker: &mut Checker,
        task: Task,
        visited: &mut HashSet<Task>,
        pending: &mut Vec<Dependencies>,
    ) {
        if self.validated.contains(&task) || !visited.insert(task) {
            return;
        }
        if !self.summaries.contains_key(&task) {
            let summary = self.summarize(checker, task);
            self.summaries.insert(task, summary);
        }
        pending.push(self.summaries[&task].clone());
    }

    fn reference(&self, checker: &mut Checker, node: P<Node>, dependencies: &mut Dependencies) {
        let Some(raw) = checker.get_symbol_at_location_exported(node) else {
            return;
        };
        self.symbol_reference(checker, node, raw, dependencies);
    }

    fn symbol_reference(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        raw: P<Symbol>,
        dependencies: &mut Dependencies,
    ) {
        let symbol = canonical(checker, raw);
        // A function declaration read as a value can be called through that value.
        if !is_callee(node)
            && let Some(declaration) = symbol.value_declaration()
            && declaration.kind() == Kind::FunctionDeclaration
            && declaration.name() != Some(node)
            && self.callables.contains(&declaration)
        {
            dependencies.creates.push(declaration);
        }
        if !self.bindings.contains(&symbol) {
            return;
        }
        let mut inner = false;
        if self.classes.contains(&symbol) && !raw.flags().contains(SymbolFlags::Alias) {
            let mut ancestor = node.parent();
            while let Some(parent) = ancestor {
                if parent.kind() == Kind::ClassDeclaration
                    && parent
                        .name()
                        .and_then(|n| checker.get_symbol_at_location_exported(n))
                        == Some(symbol)
                {
                    inner = true;
                    break;
                }
                ancestor = parent.parent();
            }
        }
        dependencies.reads.push((node, symbol, inner));
    }
}

/// Whether `node`, through any parentheses, is what a call calls.
fn is_callee(mut node: P<Node>) -> bool {
    while let Some(parent) = node.parent() {
        match parent.kind() {
            Kind::ParenthesizedExpression => node = parent,
            Kind::CallExpression => return parent.as_call_expression().expression() == node,
            // The name of a called property: `namespace.name()`.
            Kind::PropertyAccessExpression
                if parent.as_property_access_expression().name() == node =>
            {
                node = parent;
            }
            _ => return false,
        }
    }
    false
}

/// Every private name written inside `node`.
fn private_names(node: P<Node>, found: &mut Vec<P<Node>>) {
    if node.kind() == Kind::PrivateIdentifier {
        found.push(node);
    }
    for child in children(node) {
        private_names(child, found);
    }
}

/// Whether running `node` itself, no function written in it, awaits.
fn awaits(node: P<Node>) -> bool {
    match node.kind() {
        Kind::AwaitExpression => true,
        Kind::ForOfStatement if node.as_for_in_or_of_statement().await_modifier().is_some() => true,
        Kind::ArrowFunction
        | Kind::FunctionExpression
        | Kind::FunctionDeclaration
        | Kind::MethodDeclaration
        | Kind::Constructor
        | Kind::GetAccessor
        | Kind::SetAccessor => false,
        _ => children(node).into_iter().any(awaits),
    }
}

fn children(node: P<Node>) -> Vec<P<Node>> {
    let mut children = Vec::new();
    node.for_each_child(&mut |child| {
        children.push(child);
        false
    });
    children
}

/// The whole written file matters here. Registration has already dropped
/// siblings that can run as separate programs with their own module copies.
pub struct Observers<'a> {
    input: &'a super::source::SourceInventory<'a>,
    checked: &'a CheckedSource,
    host: &'a super::host_registry::HostRegistry,
    names: super::shared_writes::flow::whole::Names,
}

impl<'a> Observers<'a> {
    pub fn new(
        input: &'a super::source::SourceInventory<'a>,
        checked: &'a CheckedSource,
        host: &'a super::host_registry::HostRegistry,
    ) -> Self {
        Self {
            input,
            checked,
            host,
            names: Default::default(),
        }
    }

    fn original(&self, declaration: P<Node>) -> Option<()> {
        // Flattening can erase an import or an export. A fresh linker name
        // alone cannot prove privacy in the declaring module.
        let name = declaration.name()?.text();
        (!self.checked.generated.linked_bindings.contains(name)).then_some(())
    }

    pub(super) fn binding(
        &mut self,
        checker: &mut Checker,
        symbol: P<Symbol>,
        observed: impl Fn(P<Node>) -> bool,
    ) -> Option<P<Node>> {
        let declaration = symbol.value_declaration()?;
        self.original(declaration)?;
        if !self.input.evaluated.initializes(symbol, self.input.text)
            || !module_owned_declaration(declaration)
        {
            return None;
        }
        self.names
            .module_uses(checker, &self.input.written_nodes, symbol)?
            .into_iter()
            .all(observed)
            .then_some(declaration)
    }

    pub(super) fn close(
        &mut self,
        checker: &mut Checker,
        file: P<Node>,
        executions: &HashSet<P<Node>>,
    ) -> Option<()> {
        let nodes = &self.input.written_nodes;
        let (_, entry) = super::nominal_behaviours::selected_entry(
            checker,
            nodes,
            self.host,
            &self.checked.generated,
        )?;
        if entry.parent()? != file
            || !self.host.host.written_behaviour(checker, entry).based
            || !super::inheritance::below(checker, nodes, entry).is_empty()
        {
            return None;
        }
        let mut pending: Vec<_> = executions.iter().copied().collect();
        let mut seen = HashSet::default();
        let mut reached_entry = false;
        while let Some(owner) = pending.pop() {
            if owner == file || !seen.insert(owner) {
                continue;
            }
            let calls = if tsrs_ast::is_function_declaration(owner) {
                self.original(owner)?;
                self.names.module_calls(checker, nodes, owner)?
            } else if tsrs_ast::is_method_declaration(owner)
                && owner.parent()? == entry
                && !tsrs_ast::has_static_modifier(owner)
            {
                if !owner.modifier_flags().contains(ModifierFlags::Private) {
                    reached_entry = true;
                    continue;
                }
                let source = self.input.text;
                let offset = tsrs_scanner::skip_trivia(source, owner.name()?.global_pos()?);
                self.names.bind_method(checker, nodes, owner, |call| {
                    crate::site::Site::of_tsrs_call(source, call)
                        .and_then(|site| self.checked.project_calls.method_calls.get(&site))
                        == Some(&crate::hir::FunctionId(offset))
                })?;
                self.names.bound_method_calls(owner)?.to_vec()
            } else {
                return None;
            };
            for call in calls {
                pending.push(super::value_flow::running_code(call)?);
            }
        }
        reached_entry.then_some(())
    }
}
