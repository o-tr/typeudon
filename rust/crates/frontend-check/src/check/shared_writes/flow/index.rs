//! Where each binding and each member name is used, built at the first use that needs it.

use super::*;
use crate::check::constructions::Constructions;
use crate::check::this_binding::{self, This};
use crate::check::value_flow::{Accessed, accessed_names, named};

pub type InstanceCalls = HashMap<P<Node>, Vec<P<Node>>>;

#[derive(Default)]
pub struct Index {
    pub behaviour_calls: HashMap<P<Node>, Vec<P<Node>>>,
    pub behaviour_targets: HashMap<P<Node>, P<Node>>,
    pub behaviour_fields: HashMap<P<Node>, P<Symbol>>,
    pub field_uses: HashMap<P<Symbol>, Vec<P<Node>>>,
    /// Authenticated reads of scalar tuple arguments by a library operation.
    /// None means that no consumer census has been requested.
    pub scalar_tuple_reads: Option<HashSet<P<Node>>>,
    pub order: crate::check::value_flow::order::Order,
    /// The identifiers that name a binding, past an import of it, other than the one that declares
    /// it. A declared binding with none has an empty entry: one with no entry is one whose uses
    /// this index did not find, which is not to have none.
    pub uses: HashMap<P<Symbol>, Vec<P<Node>>>,
    /// The property accesses of each name.
    pub members: HashMap<String, Vec<P<Node>>>,
    /// The elements of object patterns that take each name apart.
    pub patterns: HashMap<String, Vec<P<Node>>>,
    /// The element accesses that do not name their members ([`accessed_names`]).
    pub computed: Vec<P<Node>>,
    /// The function-like declarations of each member name.
    pub functions: HashMap<String, Vec<P<Node>>>,
    /// Every function with a body that can be held as a value.
    pub values: Vec<P<Node>>,
    /// The declarations that give a member of each name its first value: class fields, object
    /// literal properties and constructor parameters that declare a field.
    pub declarations: HashMap<String, Vec<P<Node>>>,
    /// The names that `catch` clauses bind.
    pub caught: Vec<P<Node>>,
    /// The functions given to a function of the library that hands them an `any`, as a Promise
    /// does with the reason it was rejected with, a thrown value included.
    pub handed_any: Vec<P<Node>>,
    /// Whether the program has a namespace, whose bindings are read as `X.name`: no use here.
    pub namespaces: bool,
    /// The text of every string literal.
    pub strings: HashSet<String>,
    /// The setters of each member name.
    pub setters: HashMap<String, Vec<P<Node>>>,
    /// The bindings that an export specifier names.
    pub exported: HashSet<P<Symbol>>,
    /// The functions whose own `arguments` are read, and the arrow functions that read them.
    pub with_arguments: HashSet<P<Node>>,
    /// Each `this` that is an instance of a class, under that class.
    pub instance_this: HashMap<P<Node>, Vec<P<Node>>>,
    /// Classes with a lexical instance `super` member entrance. This is not
    /// an ordinary virtual receiver dispatch; it needs its own checked home.
    pub instance_super_members: HashSet<P<Node>>,
    /// Each `this` that is the class itself, under it.
    pub class_this: HashMap<P<Node>, Vec<P<Node>>>,
    /// Static declarations read from a class or its static this during the construction inventory.
    pub static_reads: HashMap<P<Node>, HashSet<P<Node>>>,
    /// Which classes the program builds, and where.
    pub constructions: Option<Constructions>,
    /// Where the instances of each class asked about are made ([`super::made`]).
    pub news: HashMap<P<Node>, Option<super::made::News>>,
    /// All checked method entrances by class, or none if a receiver escapes.
    pub invocations: HashMap<P<Node>, Option<InstanceCalls>>,
    /// Each class asked about with those below it.
    pub below: HashMap<P<Node>, Option<Vec<P<Node>>>>,
}

/// Whether what `signature` takes at `position` is a function that it calls with an `any`.
fn hands_any(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    position: usize,
) -> bool {
    let taken = checker.get_type_at_position_exported(signature, position);
    let taken = checker.get_non_nullable_type(taken);
    checker
        .get_signatures_of_type_exported(taken, SignatureKind::Call)
        .to_vec()
        .into_iter()
        .any(|callback| {
            !callback.parameters().is_empty()
                && checker
                    .get_type_at_position_exported(callback, 0)
                    .flags()
                    .intersects(TypeFlags::Any)
        })
}

impl Index {
    pub(super) fn build(checker: &mut Checker, nodes: &[P<Node>]) -> Self {
        let mut index = Self {
            constructions: Some(Constructions::collect(checker, nodes)),
            ..Self::default()
        };
        for &node in nodes {
            if (matches!(
                node.kind(),
                Kind::PropertyDeclaration
                    | Kind::PropertyAssignment
                    | Kind::ShorthandPropertyAssignment
                    | Kind::GetAccessor
            ) || node.kind() == Kind::Parameter && !node.modifier_flags().is_empty())
                && let Some(name) = node.name().and_then(member_name)
            {
                index.declarations.entry(name).or_default().push(node);
            }
            if matches!(
                node.kind(),
                Kind::ArrowFunction
                    | Kind::FunctionExpression
                    | Kind::FunctionDeclaration
                    | Kind::MethodDeclaration
            ) && node.body().is_some()
            {
                index.values.push(node);
            }
            match node.kind() {
                Kind::Block => index.order.block(node),
                Kind::ExportSpecifier => index
                    .exported
                    .extend(checker.get_export_specifier_local_target_symbol(node)),
                Kind::SetAccessor => {
                    if let Some(name) = node.name().and_then(member_name) {
                        index.setters.entry(name).or_default().push(node);
                    }
                }
                Kind::Identifier => index.identifier(checker, node),
                Kind::ThisKeyword if tsrs_ast::is_expression_node(node) => {
                    match this_binding::this_at(node) {
                        This::Instance { class, .. } => {
                            index.instance_this.entry(class).or_default().push(node);
                        }
                        This::Class { member } => {
                            if let Some(class) = member.parent() {
                                index.class_this.entry(class).or_default().push(node);
                            }
                        }
                        This::Neither => {}
                    }
                }
                Kind::SuperKeyword if tsrs_ast::is_expression_node(node) => {
                    if matches!(sink(node), Sink::Member(_) | Sink::Element(_))
                        && let This::Instance { class, .. } = this_binding::this_at(node)
                    {
                        index.instance_super_members.insert(class);
                    }
                }
                Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral => {
                    index.strings.insert(node.text().to_string());
                }
                Kind::PropertyAccessExpression => {
                    let name = node.as_property_access_expression().name().text();
                    index
                        .members
                        .entry(name.to_string())
                        .or_default()
                        .push(node);
                }
                Kind::ElementAccessExpression => match accessed_names(checker, node) {
                    Accessed::Members(names) => {
                        for name in names {
                            index.members.entry(name).or_default().push(node);
                        }
                    }
                    Accessed::Element(_) | Accessed::Any => index.computed.push(node),
                },
                Kind::BindingElement => {
                    if let Some(name) = node.property_name_or_name()
                        && node
                            .parent()
                            .is_some_and(|p| p.kind() == Kind::ObjectBindingPattern)
                        && let Some(name) = member_name(name)
                    {
                        index.patterns.entry(name).or_default().push(node);
                    }
                }
                Kind::MethodDeclaration => index.function(node.name(), node),
                Kind::CatchClause => index.caught.extend(
                    node.as_catch_clause()
                        .variable_declaration()
                        .and_then(|declaration| declaration.name()),
                ),
                Kind::CallExpression => index.handed_any(checker, node),
                Kind::ModuleDeclaration => index.namespaces = true,
                Kind::PropertyDeclaration | Kind::PropertyAssignment => {
                    if let Some(initializer) = node.initializer()
                        && matches!(
                            initializer.kind(),
                            Kind::ArrowFunction | Kind::FunctionExpression
                        )
                    {
                        index.function(node.name(), initializer);
                    }
                }
                _ => {}
            }
        }
        index
    }

    fn handed_any(&mut self, checker: &mut Checker, call: P<Node>) {
        let signature = checker.get_resolved_signature_exported(call);
        for (at, &argument) in call.arguments().iter().enumerate() {
            let filled = if argument.kind() == Kind::SpreadElement {
                // Why all where the spread does not say: it can begin at any.
                widening::spread_parameters(checker, call, at)
                    .unwrap_or(0..=crate::check::signature_positions::count(checker, signature))
            } else {
                widening::argument_parameters(checker, call, at)
            };
            if filled
                .into_iter()
                .any(|position| hands_any(checker, signature, position))
            {
                self.handed_any.push(argument);
            }
        }
    }

    fn function(&mut self, name: Option<P<Node>>, function: P<Node>) {
        if let Some(name) = name.and_then(member_name) {
            self.functions.entry(name).or_default().push(function);
        }
    }

    fn identifier(&mut self, checker: &mut Checker, node: P<Node>) {
        let Some(parent) = node.parent() else {
            return;
        };
        let shorthand =
            parent.kind() == Kind::ShorthandPropertyAssignment && parent.name() == Some(node);
        if !shorthand
            && (parent.name() == Some(node) && parent.kind() != Kind::PropertyAccessExpression
                || parent.kind() == Kind::PropertyAccessExpression && parent.name() == Some(node))
        {
            if parent.kind() != Kind::PropertyAccessExpression
                && let Some(symbol) = named(checker, node)
            {
                self.uses.entry(symbol).or_default();
            }
            return;
        }
        if checker
            .symbol_at(node)
            .is_some_and(|symbol| checker.is_arguments_symbol(symbol))
            && let Some(function) = enclosing_function(node)
        {
            self.with_arguments
                .extend(std::iter::successors(Some(function), |&inner| {
                    // An arrow function has the `arguments` of the function around it, and so has
                    // what computes the name of a method.
                    let names = inner
                        .name()
                        .is_some_and(|name| name.pos() <= node.pos() && node.end() <= name.end());
                    (inner.kind() == Kind::ArrowFunction || names)
                        .then(|| enclosing_function(inner))
                        .flatten()
                }));
        }
        if let Some(symbol) = named(checker, node) {
            self.uses.entry(symbol).or_default().push(node);
        }
    }
}
