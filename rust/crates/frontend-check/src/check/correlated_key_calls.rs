//! Authorizes splitting a generic method call into one instance per key of a finite key type.
//! `recv.m(k, obj[k])`, where `m<K>(k: K, v: R[K])`, runs `m<"a">("a", obj["a"])` when `k` is
//! `"a"`, and so on. Each instance body is checked with its key like any other instance; the
//! proof here is that the split passes what the original call passes: every argument whose
//! parameter type depends on `K` is the key itself or a read by it, and the key is a binding
//! that nothing assigns, so switching on it before the arguments are evaluated reads the same
//! value.
use super::{literal_keys, registration, value_flow};
use crate::site::MAX_INSTANCES;
use tsrs_ast::{Kind, Node, NodeFlags, Symbol};
use tsrs_checker::{Checker, Type};
use tsrs_core::P;
use typeudon_hir::HashSet;

/// A split call: the argument that is the key, the arguments that are reads by it, and each key
/// with what names its instance.
#[derive(Clone, Debug)]
pub struct CorrelatedCall<I> {
    pub key: usize,
    pub reads: Vec<usize>,
    pub arms: Vec<(String, I)>,
    /// Whether each arm key is a numeric property name rather than a string literal.
    pub numeric: bool,
}

impl<I> CorrelatedCall<I> {
    pub fn try_map<J>(&self, mut map: impl FnMut(&I) -> Option<J>) -> Option<CorrelatedCall<J>> {
        Some(CorrelatedCall {
            key: self.key,
            reads: self.reads.clone(),
            arms: self
                .arms
                .iter()
                .map(|(key, instance)| Some((key.clone(), map(instance)?)))
                .collect::<Option<_>>()?,
            numeric: self.numeric,
        })
    }
}

pub struct CorrelatedKeyCalls<'s> {
    nodes: &'s [P<Node>],
    assigned: std::cell::OnceCell<HashSet<P<Symbol>>>,
}

impl<'s> CorrelatedKeyCalls<'s> {
    pub fn new(nodes: &'s [P<Node>]) -> Self {
        Self {
            nodes,
            assigned: std::cell::OnceCell::new(),
        }
    }

    /// The generic planner has already resolved the callee to `method` and ruled out replacement
    /// or escape of its member. `types` are what the call gives each type parameter. Answers the
    /// split type parameter and the call, each key with its literal type.
    pub fn prove(
        &self,
        checker: &mut Checker,
        call: P<Node>,
        method: P<Node>,
        types: &[(P<Type>, bool)],
    ) -> Option<(usize, CorrelatedCall<P<Type>>)> {
        let callee = call.expression()?;
        if call.question_dot_token().is_some()
            || !call.type_arguments().is_empty()
            || callee.kind() != Kind::PropertyAccessExpression
            || callee.question_dot_token().is_some()
        {
            return None;
        }
        // Why not: the arms repeat the receiver and the arguments, and a function or class written
        // there would be declared once for each.
        if declares_code(callee) || call.arguments().iter().any(|&a| declares_code(a)) {
            return None;
        }
        types
            .iter()
            .enumerate()
            .find_map(|(position, &(inferred, literal))| {
                if !literal {
                    return None;
                }
                let split = self.split(checker, call, method, position, inferred)?;
                Some((position, split))
            })
    }

    fn split(
        &self,
        checker: &mut Checker,
        call: P<Node>,
        method: P<Node>,
        position: usize,
        inferred: P<Type>,
    ) -> Option<CorrelatedCall<P<Type>>> {
        let (mut keys, numeric) = if let Some(keys) = literal_keys::finite_string_keys(inferred) {
            if !keys
                .iter()
                .all(|key| oxc_syntax::identifier::is_identifier_name(key))
            {
                return None;
            }
            (
                keys.into_iter()
                    .map(|key| (key.to_owned(), None))
                    .collect::<Vec<_>>(),
                false,
            )
        } else {
            let keys = literal_keys::finite_numeric_keys(checker, inferred)?;
            (
                keys.into_iter()
                    .map(|(key, value)| (key, Some(value)))
                    .collect::<Vec<_>>(),
                true,
            )
        };
        if keys.len() < 2 || keys.len() >= MAX_INSTANCES as usize {
            return None;
        }
        keys.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let parameter = *method.type_parameters().get(position)?;
        let name = parameter.name()?;
        let symbol = checker.get_symbol_at_location_exported(name)?;
        let type_parameter = crate::check::element_types::type_at(checker, name);
        // Another type parameter or the result that depends on the key would differ by arm.
        if method
            .type_parameters()
            .iter()
            .any(|&other| other != parameter && mentions(checker, other, symbol))
            || !result_is_independent(checker, method, symbol)
        {
            return None;
        }

        let arguments = call.arguments();
        let mut key = None;
        let mut reads = Vec::new();
        let mut records = Vec::new();
        for (index, &declared) in method.parameters().iter().enumerate() {
            let parts = declared.as_parameter_declaration();
            if parts.dot_dot_dot_token().is_some() {
                return None;
            }
            let annotation = declared.type_node();
            if !annotation.is_some_and(|annotation| mentions(checker, annotation, symbol)) {
                continue;
            }
            let annotation = annotation?;
            let argument = *arguments.get(index)?;
            if checker.get_type_from_type_node_exported(annotation) == type_parameter {
                let binding = self.unassigned_binding(checker, argument)?;
                if key.is_some_and(|(_, _, known)| known != binding) {
                    return None;
                }
                key.get_or_insert((index, argument, binding));
                continue;
            }
            if annotation.kind() != Kind::IndexedAccessType {
                return None;
            }
            let indexed = annotation.as_indexed_access_type_node();
            if checker.get_type_from_type_node_exported(indexed.index_type()) != type_parameter
                || mentions(checker, indexed.object_type(), symbol)
                || argument.kind() != Kind::ElementAccessExpression
                || argument.question_dot_token().is_some()
            {
                return None;
            }
            reads.push(index);
            records.push((
                argument,
                checker.get_type_from_type_node_exported(indexed.object_type()),
            ));
        }
        let (key, key_argument, binding) = key?;
        if arguments.iter().any(|a| a.kind() == Kind::SpreadElement) {
            return None;
        }
        let key_type = crate::check::element_types::type_at(checker, key_argument);
        let mut evaluated = if numeric {
            literal_keys::finite_numeric_keys(checker, key_type)?
                .into_iter()
                .map(|(key, _)| key)
                .collect::<Vec<_>>()
        } else {
            literal_keys::finite_string_keys(key_type)?
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        };
        evaluated.sort_unstable();
        if keys.iter().map(|(key, _)| key).ne(evaluated.iter()) {
            return None;
        }
        let mut differs = false;
        for (read, expected) in records {
            let access = read.as_element_access_expression();
            if self.unassigned_binding(checker, access.argument_expression()) != Some(binding) {
                return None;
            }
            let object = crate::check::element_types::type_at(checker, read.expression()?);
            let mut first = None;
            for (name, _) in &keys {
                let declared = checker.get_property_of_type_exported(expected, name)?;
                let own = checker.get_property_of_type_exported(object, name)?;
                let declared = crate::check::element_types::symbol_type(checker, declared);
                let own = crate::check::element_types::symbol_type(checker, own);
                if !checker.is_type_assignable_to_exported(own, declared) {
                    return None;
                }
                differs |= first.is_some_and(|first| first != declared);
                first.get_or_insert(declared);
            }
        }
        // Where every key gives one type, the single instance of the key's union serves.
        differs.then(|| CorrelatedCall {
            key,
            reads,
            arms: keys
                .into_iter()
                .map(|(key, number)| {
                    let literal = match number {
                        Some(value) => checker
                            .get_number_literal_type_exported(tsrs_core::jsnum::Number(value)),
                        None => checker.get_string_literal_type_exported(&key),
                    };
                    (key, literal)
                })
                .collect(),
            numeric,
        })
    }

    /// The declaration of a local or parameter named by `reference` that no code assigns after
    /// it is declared.
    fn unassigned_binding(&self, checker: &mut Checker, reference: P<Node>) -> Option<P<Symbol>> {
        if reference.kind() != Kind::Identifier {
            return None;
        }
        let symbol = registration::use_symbol(checker, reference)?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        match declaration.kind() {
            Kind::Parameter | Kind::VariableDeclaration | Kind::BindingElement => {}
            _ => return None,
        }
        // Why only the declaring list: a parameter or `let` inside a `const` initializer is
        // still assignable.
        let declaring =
            std::iter::successors(Some(*declaration), |node| node.parent()).find(|node| {
                !matches!(
                    node.kind(),
                    Kind::BindingElement | Kind::ObjectBindingPattern | Kind::ArrayBindingPattern
                )
            });
        if declaring.is_some_and(|node| {
            node.kind() == Kind::VariableDeclaration
                && node.parent().is_some_and(|list| {
                    list.kind() == Kind::VariableDeclarationList
                        && list.flags().contains(NodeFlags::Const)
                })
        }) {
            return Some(symbol);
        }
        let assigned = self.assigned.get_or_init(|| {
            self.nodes
                .iter()
                .filter(|&&node| {
                    node.kind() == Kind::Identifier && value_flow::written_by(node).is_some()
                })
                .filter_map(|&node| registration::use_symbol(checker, node))
                .collect()
        });
        (!assigned.contains(&symbol)).then_some(symbol)
    }
}

fn declares_code(node: P<Node>) -> bool {
    tsrs_ast::is_function_like_or_class_static_block_declaration(node)
        || node.kind() == Kind::ClassExpression
        || node.for_each_child(&mut |child| declares_code(child))
}

/// Whether `node` or a node below it names the type parameter `symbol`.
fn mentions(checker: &mut Checker, node: P<Node>, symbol: P<Symbol>) -> bool {
    (node.kind() == Kind::Identifier
        && checker.get_symbol_at_location_exported(node) == Some(symbol))
        || node.for_each_child(&mut |child| mentions(checker, child, symbol))
}

/// Whether the method's result has one type whatever the key. Why an unannotated method only when
/// it returns nothing: its inferred result could follow the key.
fn result_is_independent(checker: &mut Checker, method: P<Node>, symbol: P<Symbol>) -> bool {
    fn returns_a_value(node: P<Node>) -> bool {
        (node.kind() == Kind::ReturnStatement && node.expression().is_some())
            || (!tsrs_ast::is_function_like_or_class_static_block_declaration(node)
                && node.for_each_child(&mut |child| returns_a_value(child)))
    }
    match method.type_node() {
        Some(annotation) => !mentions(checker, annotation, symbol),
        None => method.body().is_none_or(|body| !returns_a_value(body)),
    }
}
