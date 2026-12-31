//! The generic declarations whose instantiations never end, such as
//! `interface N<T> { next?: N<T[]> }`: every `N<X>` holds an `N<X[]>`.
//!
//! A walk of the types a type holds ends by meeting a type it has met. Such a declaration makes a
//! new one at every step, so the walks ask here and hold its instantiations as opaque. Each is a
//! type that holds itself, which no record layout represents.

use super::*;

thread_local! {
    static ACTIVE: RefCell<Expanding> = RefCell::default();
}

/// Installed for one registration pass: the symbols name the checker's arena.
pub struct ActiveGuard;

impl Drop for ActiveGuard {
    fn drop(&mut self) {
        ACTIVE.with(|active| *active.borrow_mut() = Expanding::default());
    }
}

pub(super) fn contains(ty: P<Type>) -> bool {
    ACTIVE.with(|active| active.borrow().contains(ty))
}

/// The expanding declarations of one checker arena. Copy planning holds its own answer
/// because it uses a different checker from the registration pass.
#[derive(Default)]
pub(super) struct Expanding(HashSet<P<tsrs_ast::Symbol>>);

impl Expanding {
    pub(super) fn contains(&self, ty: P<Type>) -> bool {
        if self.0.is_empty() {
            return false;
        }
        // Why the arguments of an alias are asked too: an alias over an expanding type
        // (`Partial<N<T[]>>`) makes members of its own, which carry the alias's symbol and hold
        // the next instantiation under it again, so no member is one of the declaration's.
        let mut seen = HashSet::default();
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            let alias = ty.alias();
            let symbol = alias.and_then(|alias| alias.symbol());
            if [symbol, ty.symbol()]
                .into_iter()
                .flatten()
                .any(|symbol| self.0.contains(&symbol))
            {
                return true;
            }
            // Why not of a union with a primitive member: the alias only names the union
            // (`Or<F, N<T>>` is `F | N<T>`), and opaque it would hide `F | number` from the
            // checks that refuse it. A walk asks about each member.
            if let Some(alias) = alias
                && (!ty.flags().intersects(TypeFlags::Union)
                    || ty.types().iter().all(|member| {
                        member
                            .flags()
                            .intersects(TypeFlags::Object | TypeFlags::Null | TypeFlags::Undefined)
                    }))
            {
                pending.extend_from_slice(alias.type_arguments());
            }
            if ty
                .flags()
                .intersects(TypeFlags::Union | TypeFlags::Intersection)
            {
                pending.extend_from_slice(ty.types());
            }
        }
        false
    }
}

/// A type parameter, as the declaration that has it and its position.
type Parameter = (P<tsrs_ast::Symbol>, usize);

/// A reference passes the parameter `from` into the argument of `to`; `grows` when the argument
/// builds a type around a parameter.
struct Flow {
    from: Parameter,
    to: Parameter,
    grows: bool,
}

/// A declaration is expanding when a parameter returns to itself through a flow that grows it.
/// Why from the written references and not from the instantiations: those have no end to inspect.
pub fn install(checker: &mut Checker, nodes: &[P<Node>]) -> ActiveGuard {
    let expanding = collect(checker, nodes);
    ACTIVE.with(|active| *active.borrow_mut() = expanding);
    ActiveGuard
}

pub(super) fn collect(checker: &mut Checker, nodes: &[P<Node>]) -> Expanding {
    let mut flows = Vec::new();
    for &node in nodes {
        if !super::lexical_type_homes::declares_only_a_type(node)
            || node.type_parameters().is_empty()
        {
            continue;
        }
        let Some(owner) = node
            .name()
            .and_then(|name| checker.get_symbol_at_location_exported(name))
        else {
            continue;
        };
        let parameters: Vec<_> = node
            .type_parameters()
            .iter()
            .map(|parameter| {
                parameter
                    .name()
                    .and_then(|name| checker.get_symbol_at_location_exported(name))
            })
            .collect();
        // A default stands where a reference leaves its argument out, so it flows as one.
        let defaults = node
            .type_parameters()
            .iter()
            .enumerate()
            .filter_map(|(at, parameter)| {
                let default = parameter.as_type_parameter_declaration().default_type()?;
                Some((owner, at, default))
            });
        let mut arguments = references(checker, node);
        arguments.extend(defaults);
        for (target, argument, written) in arguments {
            let grows = builds(checker, written, &mut HashSet::default());
            for (position, parameter) in parameters.iter().enumerate() {
                let Some(parameter) = *parameter else {
                    continue;
                };
                // Why an `infer` variable counts as every parameter: it binds a part of
                // whatever was tested.
                if mentions(checker, written, |symbol| {
                    symbol == parameter || is_inferred(symbol)
                }) {
                    flows.push(Flow {
                        from: (owner, position),
                        to: (target, argument),
                        grows,
                    });
                }
            }
        }
    }
    // Why every declaration of the cycle and not only the one that grows: a walk can go round
    // through the others without meeting an instance of that one (`B<T>["g"]`).
    let mut expanding = HashSet::default();
    for growing in flows.iter().filter(|flow| flow.grows) {
        if reaches(&flows, growing.to, growing.from) {
            expanding.extend(
                flows
                    .iter()
                    .filter(|flow| {
                        reaches(&flows, growing.to, flow.from)
                            && reaches(&flows, flow.from, growing.from)
                    })
                    .map(|flow| flow.from.0),
            );
        }
    }
    // Why the written literals too: one that is a member of a union has no alias and an anonymous
    // symbol, so nothing else names the declaration it is from.
    let mut written = Vec::new();
    for &node in nodes {
        if super::lexical_type_homes::declares_only_a_type(node)
            && !node.type_parameters().is_empty()
            && node
                .name()
                .and_then(|name| checker.get_symbol_at_location_exported(name))
                .is_some_and(|owner| expanding.contains(&owner))
        {
            collect_literals(node, &mut written);
        }
    }
    expanding.extend(written);
    Expanding(expanding)
}

/// The symbols of the types written as literals under `node`.
fn collect_literals(node: P<Node>, found: &mut Vec<P<tsrs_ast::Symbol>>) {
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        if matches!(
            node.kind(),
            Kind::TypeLiteral | Kind::FunctionType | Kind::ConstructorType | Kind::MappedType
        ) {
            found.extend(node.symbol());
        }
        node.for_each_child(&mut |child| {
            pending.push(child);
            false
        });
    }
}

/// Whether the written type is a new type around a type parameter, and so is larger than what the
/// parameter stands for. A bare parameter, a member of it (`T[K]`), `keyof T` and the aliases that
/// only select (`NonNullable<T>`, `Exclude<T, U>`) are not.
fn builds(
    checker: &mut Checker,
    node: P<Node>,
    aliases: &mut HashSet<P<tsrs_ast::Symbol>>,
) -> bool {
    let parts: Vec<P<Node>> = match node.kind() {
        Kind::ArrayType
        | Kind::TupleType
        | Kind::TypeLiteral
        | Kind::FunctionType
        | Kind::ConstructorType
        | Kind::MappedType
        | Kind::TemplateLiteralType => return mentions_parameter(checker, node),
        Kind::ParenthesizedType => vec![node.as_parenthesized_type_node().type_()],
        Kind::UnionType => node.as_union_type_node().types().nodes().to_vec(),
        Kind::IntersectionType => node.as_intersection_type_node().types().nodes().to_vec(),
        Kind::ConditionalType => {
            let conditional = node.as_conditional_type_node();
            vec![conditional.true_type(), conditional.false_type()]
        }
        Kind::IndexedAccessType => vec![node.as_indexed_access_type_node().object_type()],
        Kind::TypeOperator => {
            let operator = node.as_type_operator_node();
            if operator.operator() == Kind::KeyOfKeyword {
                return false;
            }
            vec![operator.type_()]
        }
        Kind::TypeReference | Kind::ExpressionWithTypeArguments => {
            let Some(symbol) = referenced(checker, node) else {
                return false;
            };
            if symbol.flags().intersects(SymbolFlags::TypeParameter) {
                return false;
            }
            // An interface or a class is a type around its arguments; an alias is what it
            // is written as.
            if !symbol.flags().intersects(SymbolFlags::TypeAlias) {
                return node
                    .type_arguments()
                    .iter()
                    .any(|argument| mentions_parameter(checker, *argument));
            }
            let given = node.type_arguments().len();
            if aliases.insert(symbol)
                && symbol.declarations().iter().any(|declaration| {
                    declaration.kind() == Kind::TypeAliasDeclaration
                        && (declaration
                            .type_node()
                            .is_some_and(|body| builds(checker, body, aliases))
                            || declaration
                                .type_parameters()
                                .iter()
                                .skip(given)
                                .any(|parameter| {
                                    parameter
                                        .as_type_parameter_declaration()
                                        .default_type()
                                        .is_some_and(|default| builds(checker, default, aliases))
                                }))
                })
            {
                return true;
            }
            node.type_arguments().to_vec()
        }
        _ => return false,
    };
    parts.into_iter().any(|part| builds(checker, part, aliases))
}

/// The name a type reference, a heritage clause or an import type names.
pub fn reference_name(node: P<Node>) -> Option<P<Node>> {
    match node.kind() {
        Kind::TypeReference => Some(node.as_type_reference_node().type_name()),
        Kind::ExpressionWithTypeArguments => {
            Some(node.as_expression_with_type_arguments().expression())
        }
        Kind::ImportType => node.as_import_type_node().qualifier(),
        _ => None,
    }
}

/// The declaration of that name, through an import alias.
pub(super) fn referenced(checker: &mut Checker, node: P<Node>) -> Option<P<tsrs_ast::Symbol>> {
    let symbol = checker.get_symbol_at_location_exported(reference_name(node)?)?;
    Some(super::element_types::canonical_symbol(checker, symbol))
}

/// Every type argument written under `node`, with the declaration and position it is for.
fn references(checker: &mut Checker, node: P<Node>) -> Vec<(P<tsrs_ast::Symbol>, usize, P<Node>)> {
    let mut found = Vec::new();
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        if let Some(target) = referenced(checker, node) {
            for (position, argument) in node.type_arguments().iter().enumerate() {
                found.push((target, position, *argument));
            }
        }
        node.for_each_child(&mut |child| {
            pending.push(child);
            false
        });
    }
    found
}

fn is_inferred(symbol: P<tsrs_ast::Symbol>) -> bool {
    symbol.declarations().iter().any(|declaration| {
        declaration
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::InferType)
    })
}

fn mentions(
    checker: &mut Checker,
    node: P<Node>,
    wanted: impl Fn(P<tsrs_ast::Symbol>) -> bool,
) -> bool {
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        if referenced(checker, node).is_some_and(&wanted) {
            return true;
        }
        node.for_each_child(&mut |child| {
            pending.push(child);
            false
        });
    }
    false
}

fn mentions_parameter(checker: &mut Checker, node: P<Node>) -> bool {
    mentions(checker, node, |symbol| {
        symbol.flags().intersects(SymbolFlags::TypeParameter)
    })
}

fn reaches(flows: &[Flow], start: Parameter, goal: Parameter) -> bool {
    let mut seen = HashSet::default();
    let mut pending = vec![start];
    while let Some(parameter) = pending.pop() {
        if parameter == goal {
            return true;
        }
        if seen.insert(parameter) {
            pending.extend(
                flows
                    .iter()
                    .filter(|flow| flow.from == parameter)
                    .map(|flow| flow.to),
            );
        }
    }
    false
}
