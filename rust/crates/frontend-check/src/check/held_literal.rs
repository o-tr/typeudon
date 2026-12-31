//! The one reader of the literal an expression's value is known to be, from the value itself: a
//! written literal, an enum member, a member of a `const` object written out, or a `const` or a
//! choice made of these. Evaluating such an expression does nothing, so a reader may rewrite it to
//! the literal. A direct choice keeps its test (`holds_only`); an initialized immutable alias
//! may have a single value from all choices after that test has already run.
//!
//! Why not the checker's type of the expression or of a parameter or property: an object can hold
//! a property its type leaves out, so a type of one literal does not say what the value is.
use super::initialized::initialized_before;
use super::variants::{TagLiteral, tag_literal};
use super::*;
use crate::wrappers;

/// The literal the value of `node` always is.
pub fn held_literal(checker: &mut Checker, node: P<Node>) -> Option<TagLiteral> {
    // Why a visited list: a `const` read before its own initializer finishes names itself.
    read(checker, node, &mut Vec::new(), ReadDomain::Any)
}

/// Check only the carrier of an actual authored occurrence, not its value. A closed
/// source evaluator may then establish the value of the actual initializer independently.
pub fn ordinary_scalar_domain(
    checker: &mut Checker,
    node: P<Node>,
    records: &super::records::Records,
    udon_int: Option<P<Type>>,
) -> bool {
    ReadDomain::Ordinary { records, udon_int }.admits(checker, node)
}

/// The same held-literal proof for a consumer that evaluates ordinary JavaScript scalars.
/// Unlike a discriminator, it must not erase a cast to another carrier in the const chain.
pub fn ordinary_held_literal(
    checker: &mut Checker,
    node: P<Node>,
    records: &super::records::Records,
    udon_int: Option<P<Type>>,
) -> Option<TagLiteral> {
    read(
        checker,
        node,
        &mut Vec::new(),
        ReadDomain::Ordinary { records, udon_int },
    )
}

#[derive(Clone, Copy)]
enum ReadDomain<'a> {
    Any,
    EnumOrLiteral,
    Ordinary {
        records: &'a super::records::Records,
        udon_int: Option<P<Type>>,
    },
}

impl ReadDomain<'_> {
    fn admits(self, checker: &mut Checker, node: P<Node>) -> bool {
        let Self::Ordinary { records, udon_int } = self else {
            return true;
        };
        let ty = super::element_types::type_at(checker, node);
        records.branded_scalar(ty).is_none()
            && matches!(
                super::types::scalar_kind(ty, udon_int),
                Ok(ScalarKind::Number | ScalarKind::Boolean | ScalarKind::String)
            )
    }
}

/// Additional proofs scoped to one complete source inventory. The ordinary literal reader
/// remains independent of call sites; this query additionally knows the exact value of a
/// stable parameter where every actual argument itself has the same held literal, and a
/// selected immutable record member whose actual initialized producer is preserved.
#[derive(Default)]
pub(super) struct ContextualLiterals {
    objects: super::value_flow::HeldObjects,
    parameters: HashMap<P<Node>, Option<TagLiteral>>,
}

/// A value dependency comes only from the existing exact caller inventory.
/// Enter before following its arguments; a pending parameter has no held
/// value, so a cycle cannot authenticate itself. An explicit work list keeps
/// arbitrarily deep acyclic caller chains off the Rust call stack.
enum ParameterWork {
    Enter(P<Node>),
    Exit(P<Node>, TagLiteral, Vec<P<Node>>),
}

impl ContextualLiterals {
    pub(super) fn read(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        node: P<Node>,
    ) -> Option<TagLiteral> {
        read_with(
            checker,
            node,
            &mut Vec::new(),
            ReadDomain::Any,
            &mut |checker, leaf| self.leaf_read(checker, nodes, leaf),
        )
    }

    fn leaf_read(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        node: P<Node>,
    ) -> Option<TagLiteral> {
        if node.kind() == Kind::Identifier {
            return self.parameter_read(checker, nodes, node);
        }
        self.member_read(checker, nodes, node)
    }

    fn member_read(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        node: P<Node>,
    ) -> Option<TagLiteral> {
        let (_, literal) = member_declaration(checker, node)?;
        let producer = self.objects.immutable_record_member(checker, nodes, node)?;
        exact_member_value(checker, producer, literal, &mut Vec::new())
    }

    fn parameter_read(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        node: P<Node>,
    ) -> Option<TagLiteral> {
        let parameter = parameter_at(checker, node)?;
        if !self.parameters.contains_key(&parameter) {
            self.resolve_parameters(checker, nodes, parameter);
        }
        self.parameters.get(&parameter)?.clone()
    }

    fn resolve_parameters(&mut self, checker: &mut Checker, nodes: &[P<Node>], parameter: P<Node>) {
        let mut work = vec![ParameterWork::Enter(parameter)];
        while let Some(next) = work.pop() {
            match next {
                ParameterWork::Enter(parameter) => {
                    if self.parameters.contains_key(&parameter) {
                        continue;
                    }
                    // None is also the fail-closed answer while this proof is pending.
                    self.parameters.insert(parameter, None);
                    let Some((declared, dependencies)) =
                        self.parameter_inputs(checker, nodes, parameter)
                    else {
                        continue;
                    };
                    if dependencies.is_empty() {
                        self.parameters.insert(parameter, Some(declared));
                    } else {
                        let exit = work.len();
                        work.extend(dependencies.iter().rev().copied().map(ParameterWork::Enter));
                        // Insert only before the newly appended entries, not another
                        // traversal of previously queued work or a second edge buffer.
                        work.insert(exit, ParameterWork::Exit(parameter, declared, dependencies));
                    }
                }
                ParameterWork::Exit(parameter, declared, dependencies) => {
                    let held = dependencies
                        .iter()
                        .all(|dependency| {
                            self.parameters.get(dependency).and_then(Option::as_ref)
                                == Some(&declared)
                        })
                        .then_some(declared);
                    self.parameters.insert(parameter, held);
                }
            }
        }
    }

    fn parameter_inputs(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        parameter: P<Node>,
    ) -> Option<(TagLiteral, Vec<P<Node>>)> {
        // Scope this additional proof to a declared single literal. The declaration
        // is a contract to check against the value, never evidence for that value.
        let annotation = parameter.type_node()?;
        let declared = crate::check::element_types::type_at(checker, annotation);
        let declared = tag_literal(checker, declared)?;
        let arguments = super::shared_writes::flow::whole::stable_parameter_arguments(
            checker,
            nodes,
            &mut self.objects.names,
            parameter,
        )?;
        let mut dependencies = Vec::new();
        for argument in arguments {
            let actual = read_with(
                checker,
                argument,
                &mut Vec::new(),
                ReadDomain::Any,
                &mut |checker, leaf| {
                    if leaf.kind() == Kind::Identifier {
                        let dependency = parameter_at(checker, leaf)?;
                        dependencies.push(dependency);
                        // A provisional answer checks every alternative against the same
                        // contract. The work list settles all these dependencies before
                        // publishing a value; this does not yet prove a parameter value.
                        Some(declared.clone())
                    } else {
                        self.member_read(checker, nodes, leaf)
                    }
                },
            )?;
            if actual != declared {
                return None;
            }
        }
        Some((declared, dependencies))
    }
}

fn parameter_at(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    let parameter = symbol_of(checker, node)?.value_declaration()?;
    super::initialized::parameter_initialized_before(parameter, node).then_some(parameter)
}

/// The literal `node` is written as: a value whose evaluation does nothing.
pub(super) fn written_literal(checker: &mut Checker, node: P<Node>) -> Option<TagLiteral> {
    match node.kind() {
        Kind::ParenthesizedExpression => written_literal(checker, node.expression()?),
        Kind::TrueKeyword => Some(TagLiteral::Boolean(true)),
        Kind::FalseKeyword => Some(TagLiteral::Boolean(false)),
        Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral | Kind::NumericLiteral => {
            of_expression(checker, node)
        }
        // Why negated here: the type of `-0` is `0`.
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            if unary.operator != Kind::MinusToken || unary.operand.kind() != Kind::NumericLiteral {
                return None;
            }
            match of_expression(checker, unary.operand)? {
                TagLiteral::Number(bits) => {
                    Some(TagLiteral::Number((-f64::from_bits(bits)).to_bits()))
                }
                TagLiteral::Boolean(_) | TagLiteral::String(_) => None,
            }
        }
        _ => None,
    }
}

/// An erasable scalar key. Object members can be changed through another
/// reference even when their original literal has a single declared type.
pub(super) fn property_literal(checker: &mut Checker, node: P<Node>) -> Option<TagLiteral> {
    read(checker, node, &mut Vec::new(), ReadDomain::EnumOrLiteral)
}

/// A choice retains its test. A stable parameter is bounded by every actual
/// argument in the complete invocation inventory, never by its annotation.
pub fn property_choices(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut super::shared_writes::flow::whole::Names,
    node: P<Node>,
) -> Option<Vec<TagLiteral>> {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    let inputs = if let Some(parameter) = symbol_of(checker, node)
        .and_then(|s| s.value_declaration())
        .filter(|p| p.kind() == Kind::Parameter)
    {
        if !super::initialized::parameter_initialized_before(parameter, node) {
            return None;
        }
        super::shared_writes::flow::whole::stable_parameter_arguments(
            checker, nodes, names, parameter,
        )?
    } else {
        vec![node]
    };
    choices(checker, inputs, ReadDomain::EnumOrLiteral)
}

/// The finite numeric domain of an evaluated key from its declared value, not
/// its currently narrowed type. Generic keys are bounded by their constraint.
/// This is an over-approximation even for an effectful expression or a call
/// with a finite written return; it does not assert that evaluation is erasable.
pub fn numeric_declared_domain(checker: &mut Checker, node: P<Node>) -> Option<Vec<(String, f64)>> {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    let mut ty = super::declared_types::declared_value(checker, node)?;
    if ty
        .flags()
        .intersects(TypeFlags::TypeParameter | TypeFlags::IndexedAccess)
        && let Some(constraint) = checker.get_base_constraint_of_type_exported(ty)
    {
        ty = constraint;
    }
    super::literal_keys::finite_numeric_keys(checker, ty)
}

/// Every literal `node` can be, where each of its choices is a known one.
pub(super) fn held_choices(checker: &mut Checker, node: P<Node>) -> Option<Vec<TagLiteral>> {
    choices(checker, [node], ReadDomain::Any)
}

fn choices(
    checker: &mut Checker,
    inputs: impl IntoIterator<Item = P<Node>>,
    domain: ReadDomain<'_>,
) -> Option<Vec<TagLiteral>> {
    let mut values = Vec::new();
    for input in inputs {
        if !chosen(
            checker,
            input,
            &mut |literal| {
                values.push(literal.clone());
                true
            },
            &mut Vec::new(),
            domain,
        ) {
            return None;
        }
    }
    Some(values)
}

/// Whether every literal `node` can be is one `allowed` takes.
pub(super) fn holds_only(
    checker: &mut Checker,
    node: P<Node>,
    allowed: &impl Fn(&TagLiteral) -> bool,
) -> bool {
    chosen(
        checker,
        node,
        &mut |value| allowed(value),
        &mut Vec::new(),
        ReadDomain::Any,
    )
}

fn chosen(
    checker: &mut Checker,
    node: P<Node>,
    allowed: &mut impl FnMut(&TagLiteral) -> bool,
    seen: &mut Vec<P<Node>>,
    domain: ReadDomain<'_>,
) -> bool {
    visit_choices(
        checker,
        node,
        &mut ChoiceWalk::new(seen),
        domain,
        true,
        &mut |_, _| None,
        allowed,
    )
}

fn read(
    checker: &mut Checker,
    node: P<Node>,
    seen: &mut Vec<P<Node>>,
    domain: ReadDomain<'_>,
) -> Option<TagLiteral> {
    read_with(checker, node, seen, domain, &mut |_, _| None)
}

/// The same initialized-constant walk can end in a contextual leaf proof. The
/// ordinary reader supplies no such leaf; a complete actual caller or allocation
/// inventory supplies the parameter or selected member's preserved value, not
/// its declared literal type alone.
fn read_with(
    checker: &mut Checker,
    node: P<Node>,
    seen: &mut Vec<P<Node>>,
    domain: ReadDomain<'_>,
    unresolved_leaf: &mut impl FnMut(&mut Checker, P<Node>) -> Option<TagLiteral>,
) -> Option<TagLiteral> {
    let mut actual = None;
    let all = visit_choices(
        checker,
        node,
        &mut ChoiceWalk::new(seen),
        domain,
        false,
        unresolved_leaf,
        &mut |literal| {
            if let Some(previous) = &actual {
                previous == literal
            } else {
                actual = Some(literal.clone());
                true
            }
        },
    );
    all.then_some(actual).flatten()
}

/// A joined immutable alias can be reached from several branches. Once its exact
/// initializer has been fully visited, another initialized read adds no possible
/// value or dependency. Keep the existing active declaration stack for cycle
/// refusal; no set allocation is needed when there is no choice.
struct ChoiceWalk<'a> {
    seen: &'a mut Vec<P<Node>>,
    settled: HashSet<P<Node>>,
    branched: bool,
}

impl<'a> ChoiceWalk<'a> {
    fn new(seen: &'a mut Vec<P<Node>>) -> Self {
        Self {
            seen,
            settled: HashSet::default(),
            branched: false,
        }
    }
}

/// One walk for the possible held values. The direct expression is erasable
/// only when no choice evaluation is discarded. Following an initialized const
/// permits choices in its already completed initializer; reading the binding
/// does not run its test or its branches again.
fn visit_choices(
    checker: &mut Checker,
    node: P<Node>,
    walk: &mut ChoiceWalk<'_>,
    domain: ReadDomain<'_>,
    choices: bool,
    unresolved_leaf: &mut impl FnMut(&mut Checker, P<Node>) -> Option<TagLiteral>,
    allowed: &mut impl FnMut(&TagLiteral) -> bool,
) -> bool {
    let outer = match domain {
        ReadDomain::Any | ReadDomain::EnumOrLiteral => wrappers::ANY,
        ReadDomain::Ordinary { .. } => wrappers::PARENTHESES,
    };
    let node = wrappers::skip_outer_expressions(node, outer);
    if !domain.admits(checker, node) {
        return false;
    }
    let literal = match node.kind() {
        Kind::ConditionalExpression if choices => {
            walk.branched = true;
            let choice = node.as_conditional_expression();
            return [choice.when_true(), choice.when_false()]
                .into_iter()
                .all(|branch| {
                    visit_choices(
                        checker,
                        branch,
                        walk,
                        domain,
                        true,
                        unresolved_leaf,
                        allowed,
                    )
                });
        }
        Kind::Identifier => {
            if let Some((declaration, initializer)) = constant_at(checker, node) {
                if walk.seen.contains(&declaration) {
                    return false;
                }
                if walk.settled.contains(&declaration) {
                    return true;
                }
                walk.seen.push(declaration);
                // Why not its type: a test may have narrowed a binding's type,
                // and the other operand of that test can have changed since.
                let all = visit_choices(
                    checker,
                    initializer,
                    walk,
                    domain,
                    true,
                    unresolved_leaf,
                    allowed,
                );
                walk.seen.pop();
                if all && walk.branched {
                    walk.settled.insert(declaration);
                }
                return all;
            }
            unresolved_leaf(checker, node)
        }
        // A consumer that authenticates ordinary scalar leaves does not infer a member's
        // read from its declared type or table shape.
        Kind::PropertyAccessExpression if !matches!(domain, ReadDomain::Ordinary { .. }) => {
            member(checker, node, walk.seen, domain).or_else(|| unresolved_leaf(checker, node))
        }
        Kind::PrefixUnaryExpression
            if !domain.admits(checker, node.as_prefix_unary_expression().operand) =>
        {
            None
        }
        _ => written_literal(checker, node),
    };
    literal.as_ref().is_some_and(allowed)
}

/// An enum member, or a member of a `const` object that is written out, whose declared type lets
/// no write give it another value.
fn member(
    checker: &mut Checker,
    node: P<Node>,
    seen: &mut Vec<P<Node>>,
    domain: ReadDomain<'_>,
) -> Option<TagLiteral> {
    let (declaration, literal) = member_declaration(checker, node)?;
    if declaration.kind() == Kind::EnumMember {
        // Why the enum by its own name: any other object can be what a call or a getter gives.
        let object = node.expression()?;
        let named = object.kind() == Kind::Identifier
            && symbol_of(checker, object)?
                .value_declaration()
                .is_some_and(|owner| {
                    owner.kind() == Kind::EnumDeclaration && initialized_before(owner, object)
                });
        return named.then_some(literal);
    }
    if matches!(domain, ReadDomain::EnumOrLiteral) {
        return None;
    }
    let owner = written_object(checker, node.expression()?)?;
    if declaration.kind() != Kind::PropertyAssignment || declaration.parent() != Some(owner) {
        return None;
    }
    exact_member_value(checker, declaration.initializer()?, literal, seen)
}

fn member_declaration(checker: &mut Checker, node: P<Node>) -> Option<(P<Node>, TagLiteral)> {
    // Why not an optional chain: it can be `undefined` whatever the member holds.
    if node.flags().contains(tsrs_ast::NodeFlags::OptionalChain) {
        return None;
    }
    let symbol = symbol_of(checker, node)?;
    let declaration = symbol.value_declaration()?;
    let declared = crate::check::element_types::symbol_type(checker, symbol);
    Some((declaration, tag_literal(checker, declared)?))
}

fn exact_member_value(
    checker: &mut Checker,
    producer: P<Node>,
    literal: TagLiteral,
    seen: &mut Vec<P<Node>>,
) -> Option<TagLiteral> {
    // Why not a zero: `-0` can be written where the type says `0`. An enum cannot be written.
    (!is_zero(&literal)
        && read(checker, producer, seen, ReadDomain::Any).as_ref() == Some(&literal))
    .then_some(literal)
}

/// The object literal, without a spread, that `node` names: a `const` made of it, or a member of
/// such an object.
fn written_object(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    let symbol = symbol_of(checker, node)?;
    let value = if node.kind() == Kind::Identifier {
        constant_at(checker, node)?.1
    } else {
        let owner = written_object(checker, node.expression()?)?;
        symbol
            .value_declaration()
            .filter(|declaration| declaration.parent() == Some(owner))?
            .initializer()?
    };
    let value = wrappers::skip_outer_expressions(value, wrappers::ANY);
    (value.kind() == Kind::ObjectLiteralExpression
        && !value
            .as_object_literal_expression()
            .properties()
            .nodes()
            .iter()
            .any(|property| property.kind() == Kind::SpreadAssignment))
    .then_some(value)
}

/// A zero of either sign: the type does not tell them apart.
fn is_zero(literal: &TagLiteral) -> bool {
    matches!(literal, TagLiteral::Number(bits) if f64::from_bits(*bits) == 0.0)
}

fn symbol_of(checker: &mut Checker, node: P<Node>) -> Option<P<tsrs_ast::Symbol>> {
    if node.kind() == Kind::PropertyAccessExpression {
        return super::called_body::local_value_symbol(checker, node);
    }
    let Kind::Identifier = node.kind() else {
        return None;
    };
    let name = node;
    let shorthand = node
        .parent()
        .filter(|parent| parent.kind() == Kind::ShorthandPropertyAssignment);
    if shorthand.is_some() {
        checker.get_shorthand_assignment_value_symbol(shorthand)
    } else {
        checker.get_symbol_at_location_exported(name)
    }
}

/// The exact absent primitive a written literal supplies, independent of a
/// flow-narrowed type. A strict inequality to null does not exclude undefined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Nullish {
    Null,
    Undefined,
}

/// Whether `node` is written as `null` or `undefined`: the keyword, the global
/// name, `void` of a literal, or an initialized `const` of one of these.
pub fn written_nullish(checker: &mut Checker, node: P<Node>) -> bool {
    written_nullish_value(checker, node).is_some()
}

pub(super) fn written_nullish_value(checker: &mut Checker, node: P<Node>) -> Option<Nullish> {
    nullish(checker, node, &mut Vec::new())
}

fn nullish(checker: &mut Checker, node: P<Node>, seen: &mut Vec<P<Node>>) -> Option<Nullish> {
    match node.kind() {
        Kind::ParenthesizedExpression => nullish(checker, node.expression()?, seen),
        Kind::NullKeyword => Some(Nullish::Null),
        Kind::VoidExpression => matches!(
            node.expression()?.kind(),
            Kind::NumericLiteral | Kind::StringLiteral
        )
        .then_some(Nullish::Undefined),
        Kind::Identifier => {
            if checker
                .get_symbol_at_location_exported(node)
                .is_some_and(|symbol| checker.is_undefined_symbol(symbol))
            {
                return Some(Nullish::Undefined);
            }
            let (declaration, initializer) = constant_at(checker, node)?;
            if seen.contains(&declaration) {
                return None;
            }
            seen.push(declaration);
            nullish(checker, initializer, seen)
        }
        _ => None,
    }
}

/// What the `const` declaration `declaration` binds its name, or pattern, to.
pub fn constant_initializer(declaration: P<Node>) -> Option<P<Node>> {
    (declaration.kind() == Kind::VariableDeclaration && tsrs_ast::is_var_const(declaration))
        .then(|| declaration.initializer())?
}

/// The `const` that `node` names, with its initializer, where `node` can only run after it.
pub fn constant_at(checker: &mut Checker, node: P<Node>) -> Option<(P<Node>, P<Node>)> {
    symbol_of(checker, node)
        .and_then(constant_declaration)
        .filter(|&(declaration, _)| initialized_before(declaration, node))
}

/// The declaration of a `const` binding with its initializer.
fn constant_declaration(symbol: P<tsrs_ast::Symbol>) -> Option<(P<Node>, P<Node>)> {
    let declaration = symbol.value_declaration()?;
    let initializer = constant_initializer(declaration)?;
    (declaration.name()?.kind() == Kind::Identifier).then_some((declaration, initializer))
}

fn of_expression(checker: &mut Checker, node: P<Node>) -> Option<TagLiteral> {
    let ty = crate::check::element_types::type_at(checker, node);
    tag_literal(checker, ty)
}
