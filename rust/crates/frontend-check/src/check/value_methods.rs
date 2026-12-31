//! An object literal method that reads no `this`, `super` or `arguments` is a function expression
//! stored in its property: nothing can tell which object it was read from, so it captures, sits
//! beside function-valued properties and is passed as a value like one.
use super::registration::SymbolAt;
use super::*;
use crate::files::GlobalPosition as _;

/// Why the other methods stay members of their literal: an accessor runs on a read, an async or
/// generator function has no function value, a generic one has no single signature, and a method
/// that reads its receiver means the object.
pub fn is_value_method(checker: &mut Checker, node: P<Node>) -> bool {
    super::method_fields::is_slot(node)
        || node.kind() == Kind::MethodDeclaration
            && node
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::ObjectLiteralExpression)
            && node
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier)
            && node.modifier_flags().is_empty()
            && node.as_method_declaration().asterisk_token().is_none()
            && node.type_parameters().is_empty()
            && node
                .parameters()
                .iter()
                .all(|parameter| function_value_parameter(*parameter))
            && !super::method_values::reads_receiver(node)
            && !reads_arguments(checker, node)
}

/// A contextual signature says how to call the member. Only the producing
/// declaration determines whether its value is stored in the record.
pub struct RecordCallables {
    retained: HashSet<P<Node>>,
    objects: value_flow::HeldObjects,
}

impl RecordCallables {
    pub fn new(checker: &mut Checker, nodes: &[P<Node>]) -> Self {
        let retained = nodes
            .iter()
            .copied()
            .filter(|&node| {
                node.kind() == Kind::MethodDeclaration
                    && node
                        .parent()
                        .is_some_and(|owner| owner.kind() == Kind::ObjectLiteralExpression)
                    && !is_value_method(checker, node)
            })
            .collect();
        Self {
            retained,
            objects: value_flow::HeldObjects::default(),
        }
    }

    pub(super) fn allows_storage(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
    ) -> bool {
        use super::shared_writes::flow::Step;
        use super::value_flow::{Accessed, Object};
        if self.retained.is_empty() {
            return true;
        }
        let (keys, origins, receiver_type) = if access.kind() == Kind::BindingElement {
            let Some(Step::Member(name)) = value_flow::bound_part(access) else {
                return true;
            };
            let pattern = access
                .parent()
                .expect("a bound member belongs to a pattern");
            (
                Accessed::Members(vec![name]),
                self.objects.binding_container(checker, nodes, access),
                declared_types::pattern_value(checker, pattern),
            )
        } else {
            let Some(receiver) = access.expression() else {
                return false;
            };
            (
                value_flow::accessed_names(checker, access),
                self.objects.of(checker, nodes, receiver),
                Some(checker.type_at(receiver)),
            )
        };
        let names = keys.known_names();
        let Some(origins) = origins else {
            // Class methods and accessors have separate representation owners.
            let in_class = receiver_type.is_some_and(|ty| {
                let ty = checker.get_non_nullable_type(ty);
                names.is_some_and(|names| {
                    names.iter().all(|name| {
                        checker
                            .get_property_of_type_exported(ty, name)
                            .is_some_and(|member| {
                                // Why not an empty list: a key of a mapped type has none.
                                !member.declarations().is_empty()
                                    && member.declarations().iter().all(|declaration| {
                                        declaration.parent().is_some_and(tsrs_ast::is_class_like)
                                    })
                            })
                    })
                })
            });
            // Why not the kind of the declaration: a property of a function type holds a method too.
            return in_class || !self.names_retained(names);
        };
        origins.iter().all(|origin| {
            let Object::Literal(literal) = *origin else {
                return true;
            };
            self.literal_stores(checker, nodes, literal, names)
        })
    }

    /// Whether every member `names` that an object made by `literal` has, or every member for
    /// `None`, has a value that a property can store: its own, or one a spread copied.
    pub fn literal_stores(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        names: Option<&[String]>,
    ) -> bool {
        if self.retained.is_empty() {
            return true;
        }
        match self
            .objects
            .member_declarations(checker, nodes, literal, names)
        {
            Some(members) => members.iter().all(|member| !self.retained.contains(member)),
            None => !self.names_retained(names),
        }
    }

    /// Whether every `toJSON` that an object literal of the program declares has a stored value, so
    /// that a call of what a `toJSON` property holds cannot meet an empty slot.
    pub fn stores_every_to_json(&self) -> bool {
        !self.names_retained(Some(&[called_body::TO_JSON.to_owned()]))
    }

    /// Whether the program has a method without a stored value under one of `names`.
    fn names_retained(&self, names: Option<&[String]>) -> bool {
        self.retained
            .iter()
            .any(|&method| value_flow::property_named(method, names))
    }
}

/// Whether `property` is a method that `literal` runs on itself: a body of its own under a plain
/// name, with one signature, that completes before the call returns.
pub(super) fn receiver_method(literal: P<Node>, property: P<Node>) -> bool {
    tsrs_ast::is_method_declaration(property)
        && property.parent() == Some(literal)
        && property.body().is_some()
        && property.modifier_flags().is_empty()
        && property.type_parameters().is_empty()
        && !super::function_timing::suspends(property)
}

/// Whether `node` makes a function value: an arrow, a function expression or a value method.
pub fn is_function_expression(checker: &mut Checker, node: P<Node>) -> bool {
    matches!(node.kind(), Kind::ArrowFunction | Kind::FunctionExpression)
        || is_value_method(checker, node)
}

/// The span the facts of `node` are keyed by, and whether it is a value method, whose function
/// starts at its parameter list.
pub fn function_span(
    checker: &mut Checker,
    source: &str,
    node: P<Node>,
) -> Option<(bool, SourceSpan)> {
    let value_method = is_value_method(checker, node);
    let start = match value_method {
        true => function_start(source, node)?,
        false => tsrs_scanner::skip_trivia(source, node.global_pos()?),
    };
    let end = node.global_end()?;
    Some((value_method, SourceSpan { start, end }))
}

/// Where the function a node makes starts in the lowering's syntax tree: a method's function
/// starts at its parameter list, any other at the node.
pub(crate) fn function_start(source: &str, node: P<Node>) -> Option<u32> {
    let at = match node.kind() {
        Kind::MethodDeclaration => node.name()?.global_end()?,
        _ => node.global_pos()?,
    };
    Some(tsrs_scanner::skip_trivia(source, at))
}

/// Whether a function value takes `parameter`: not a rest or object pattern, and no default that
/// runs a call, whose result the value's dispatch cannot prove present.
fn function_value_parameter(parameter: P<Node>) -> bool {
    let mut default = Vec::new();
    if let Some(initializer) = parameter.initializer() {
        collect_nodes(initializer, &mut default);
    }
    parameter
        .as_parameter_declaration()
        .dot_dot_dot_token()
        .is_none()
        && parameter
            .name()
            .is_none_or(|name| name.kind() != Kind::ObjectBindingPattern)
        && !default
            .iter()
            .any(|node| matches!(node.kind(), Kind::CallExpression | Kind::NewExpression))
}

pub fn reads_arguments(checker: &mut Checker, method: P<Node>) -> bool {
    let mut nodes = Vec::new();
    collect_nodes(method, &mut nodes);
    nodes.into_iter().any(|node| {
        node.kind() == Kind::Identifier
            && super::registration::use_symbol(checker, node)
                .is_some_and(|symbol| checker.is_arguments_symbol(symbol))
    })
}

/// Whether `method` reads what an arrow in its place would take from elsewhere: `super` or
/// `arguments`.
pub(super) fn reads_super_or_arguments(checker: &mut Checker, method: P<Node>) -> bool {
    let mut nodes = Vec::new();
    collect_nodes(method, &mut nodes);
    reads_arguments(checker, method) || nodes.iter().any(|node| node.kind() == Kind::SuperKeyword)
}
