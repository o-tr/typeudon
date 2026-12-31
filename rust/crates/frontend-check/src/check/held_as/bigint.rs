//! Where a `UdonLong`, `UdonULong`, `UdonUInt` or `UdonInt` is held as a `bigint` or as another
//! brand, so that it has to be converted.

use super::*;
use crate::check::bigint_operations::{is_branded, is_branded_bigint};
use crate::check::registration::SymbolAt as _;
use crate::check::types::is_udon_int;
use crate::wrappers;

/// The expressions at `node` whose value takes the `bigint` representation: `node` itself where
/// it is asserted to `bigint` or goes to a place declared one, and the branded operands of a
/// comparison with a `bigint`.
pub fn widened(checker: &mut Checker, node: P<Node>, udon_int: Option<P<Type>>) -> Vec<P<Node>> {
    let mut widened = Vec::new();
    if asserted_from_brand(checker, node) || widened_by_context(checker, node, udon_int) {
        widened.push(node);
    }
    if node.kind() == Kind::BinaryExpression {
        widened.extend(widened_comparands(checker, node, udon_int));
    }
    widened
}

/// Whether `node` asserts a branded value to `bigint`.
fn asserted_from_brand(checker: &mut Checker, node: P<Node>) -> bool {
    matches!(
        node.kind(),
        Kind::AsExpression | Kind::TypeAssertionExpression
    ) && node
        .type_node()
        .is_some_and(|ty| declares_plain_bigint(checker.type_at(ty), None))
        && node.expression().is_some_and(|expression| {
            is_branded_bigint(
                checker,
                wrappers::skip_outer_expressions(expression, wrappers::TYPED),
            )
        })
        // Branded again (`m as bigint as UdonUInt`), the native value stays as it is.
        && !asserted_over(node).is_some_and(|outer| {
            outer
                .type_node()
                .is_some_and(|ty| is_branded(checker.type_at(ty)))
        })
}

/// The assertion that takes the value of `node` on, past what only hands it on.
fn asserted_over(node: P<Node>) -> Option<P<Node>> {
    match sink(passed_on(node).0) {
        Sink::Through(assertion) => Some(assertion),
        _ => None,
    }
}

/// `value as UdonInt` of a value the program declares `bigint`: the brand claims a 32-bit
/// integer, which the emitter admits only where it proves the value in range. A literal is
/// range-checked where it is written. A composite operand is converted when none of its leaves is
/// a UdonInt, so that its carrier is decimal text; arithmetic over UdonInt operands is native
/// Int32 arithmetic and stays so.
pub fn converts_to_udon_int(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
) -> bool {
    if !matches!(
        node.kind(),
        Kind::AsExpression | Kind::TypeAssertionExpression
    ) || !node
        .type_node()
        .is_some_and(|ty| is_udon_int(checker.type_at(ty), udon_int))
    {
        return false;
    }
    let Some(expression) = node.expression() else {
        return false;
    };
    let operand = wrappers::skip_outer_expressions(expression, wrappers::TYPED);
    (matches!(
        operand.kind(),
        Kind::CallExpression
            | Kind::Identifier
            | Kind::PropertyAccessExpression
            | Kind::ElementAccessExpression
            | Kind::BinaryExpression
            | Kind::ConditionalExpression
    ) || is_bigint_negation(operand))
        && checker
            .type_at(operand)
            .flags()
            .intersects(TypeFlags::BigInt | TypeFlags::BigIntLiteral)
        && !(matches!(
            operand.kind(),
            Kind::BinaryExpression | Kind::ConditionalExpression | Kind::PrefixUnaryExpression
        ) && matches!(leaf_carriers(operand, checker, udon_int), (true, false)))
        && !widened_by_assertion(checker, node, udon_int)
}

/// Whether the value of `node` is a `UdonUInt`, `UdonULong` or `UdonLong` standing where a
/// `bigint` is declared, so that it has to take the `bigint` representation.
/// Why only these: the compiler also computes arithmetic on brands, and the operands of `??`,
/// `||` and `&&`, in the brand's representation although TypeScript types the result `bigint`, and
/// `UdonInt` values already mix with such results. So the value is converted only where the whole
/// context is a declared `bigint`.
fn widened_by_context(checker: &mut Checker, node: P<Node>, udon_int: Option<P<Type>>) -> bool {
    if !matches!(
        node.kind(),
        Kind::Identifier
            | Kind::PropertyAccessExpression
            | Kind::ElementAccessExpression
            | Kind::CallExpression
            | Kind::AsExpression
            | Kind::TypeAssertionExpression
    ) || node
        .parent()
        .is_some_and(|parent| parent.name() == Some(node))
        || !is_wide_integer(checker, node, udon_int)
    {
        return false;
    }
    let Some(context) = checker.get_contextual_type_exported(node, ContextFlags::None) else {
        return false;
    };
    if !is_plain_bigint(context) {
        return false;
    }
    goes_to_written_place(checker, node)
}

/// Whether the place the value of `node` goes to holds what its own declaration writes. Why
/// not told by the contextual type alone: a callback's parameter, its array argument and an
/// asserted array declare `bigint` and hold the brand's values.
fn goes_to_written_place(checker: &mut Checker, node: P<Node>) -> bool {
    match sink(node) {
        // An assertion changes what its operand is typed, not what holds it.
        Sink::Through(parent) => {
            !matches!(
                parent.kind(),
                Kind::AsExpression | Kind::TypeAssertionExpression
            ) && goes_to_written_place(checker, parent)
        }
        Sink::ArrayElement(literal) => goes_to_written_place(checker, literal),
        // Why not the name: a computed key is no value of the object.
        Sink::Property { literal, name } => name != node && goes_to_written_place(checker, literal),
        Sink::Initializes(declaration) => {
            matches!(
                declaration.kind(),
                Kind::VariableDeclaration | Kind::PropertyDeclaration
            ) && declaration.type_node().is_some()
        }
        Sink::Assigned { target, .. } => {
            let target = wrappers::skip_outer_expressions(target, wrappers::TYPED);
            let target = match target.kind() {
                Kind::ElementAccessExpression => target.as_element_access_expression().expression(),
                _ => target,
            };
            names_written_place(checker, target)
        }
        Sink::Returned(function) => function.is_some_and(|function| function.type_node().is_some()),
        Sink::Argument(call) => passes_to_written_parameter(checker, call),
        Sink::Unused
        | Sink::Compared
        | Sink::Thrown
        | Sink::Tag(_)
        | Sink::Member(_)
        | Sink::Element(_)
        | Sink::Callee(_)
        | Sink::Spread(_)
        | Sink::ObjectSpread(_)
        | Sink::Iterated(_)
        | Sink::Awaited(_)
        | Sink::Yielded { .. }
        | Sink::Declares(_)
        | Sink::Default(_)
        | Sink::Unknown(_) => false,
    }
}

/// Why not a host function: it takes the value in the representation its own declaration names.
fn passes_to_written_parameter(checker: &mut Checker, call: P<Node>) -> bool {
    let Some(declaration) = checker.get_resolved_signature_exported(call).declaration() else {
        return false;
    };
    if crate::check::unity_storage::is_host_declaration(declaration) {
        return false;
    }
    // A library method takes the elements of its receiver.
    if tsrs_ast::get_source_file_of_node(declaration)
        .is_some_and(|file| file.is_declaration_file.get())
    {
        return call.expression().is_some_and(|callee| {
            callee.kind() == Kind::PropertyAccessExpression
                && names_written_place(checker, callee.as_property_access_expression().expression())
        });
    }
    matches!(
        declaration.kind(),
        Kind::FunctionDeclaration | Kind::MethodDeclaration | Kind::Constructor
    )
}

/// The variable or property that `node` names, unless it is a parameter or a binding pattern.
fn named_place(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    match node.kind() {
        Kind::Identifier => checker.symbol_at(node),
        Kind::PropertyAccessExpression => crate::check::called_body::declared_symbol(checker, node),
        _ => None,
    }
    .and_then(|symbol| symbol.declarations().first().copied())
    .filter(|declaration| {
        matches!(
            declaration.kind(),
            Kind::VariableDeclaration | Kind::PropertyDeclaration
        )
    })
}

fn names_written_place(checker: &mut Checker, node: P<Node>) -> bool {
    named_place(checker, node).is_some_and(|declaration| {
        declaration.type_node().is_some()
            || declaration
                .initializer()
                .is_some_and(|value| value.kind() == Kind::BigIntLiteral)
    })
}

/// Whether the value of `node` is a branded integer that is held natively as an unsigned or a
/// 64-bit integer.
fn is_wide_integer(checker: &mut Checker, node: P<Node>, udon_int: Option<P<Type>>) -> bool {
    let ty = crate::check::element_types::type_at(checker, node);
    is_branded(ty) && !is_udon_int(ty, udon_int)
}

/// Whether every arm of `ty` but `null` and `undefined` is an unbranded `bigint`.
/// Why not a union with another primitive: what stands there is boxed by the kind it has.
fn is_plain_bigint(ty: P<Type>) -> bool {
    let arms = if ty.flags() == TypeFlags::Union {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    let mut present = arms
        .iter()
        .filter(|arm| !nullability::is_nullish(**arm))
        .peekable();
    present.peek().is_some()
        && present.all(|arm| arm.flags().intersects(TypeFlags::BigIntLike) && !is_branded(*arm))
}

/// Whether `node` is written as a `bigint` value: an assertion to it, or a variable or property
/// declared with that type or with a `bigint` literal. Why not by its type alone: TypeScript types
/// arithmetic on brands `bigint` too. Why not a parameter's annotation: a callback that declares
/// `bigint` still receives the brand's value.
fn written_as_bigint(checker: &mut Checker, node: P<Node>, udon_int: Option<P<Type>>) -> bool {
    match node.kind() {
        // Only the assertion of a brand or a literal: it changes no other value's representation.
        Kind::AsExpression | Kind::TypeAssertionExpression => {
            node.type_node()
                .is_some_and(|ty| is_plain_bigint(checker.type_at(ty)))
                && node.expression().is_some_and(|operand| {
                    let operand = wrappers::skip_outer_expressions(operand, wrappers::TYPED);
                    operand.kind() == Kind::BigIntLiteral
                        || is_wide_integer(checker, operand, udon_int)
                })
        }
        Kind::Identifier | Kind::PropertyAccessExpression => named_place(checker, node)
            .is_some_and(|declaration| match declaration.type_node() {
                Some(ty) => is_plain_bigint(checker.type_at(ty)),
                None => declaration
                    .initializer()
                    .is_some_and(|value| value.kind() == Kind::BigIntLiteral),
            }),
        _ => false,
    }
}

/// The branded operands of a comparison whose other operand is written as a `bigint`.
fn widened_comparands(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
) -> Vec<P<Node>> {
    let binary = node.as_binary_expression();
    if !matches!(
        binary.operator_token().kind(),
        Kind::EqualsEqualsToken
            | Kind::EqualsEqualsEqualsToken
            | Kind::ExclamationEqualsToken
            | Kind::ExclamationEqualsEqualsToken
            | Kind::LessThanToken
            | Kind::LessThanEqualsToken
            | Kind::GreaterThanToken
            | Kind::GreaterThanEqualsToken
    ) {
        return Vec::new();
    }
    let left = wrappers::skip_outer_expressions(binary.left(), wrappers::TYPED);
    let right = wrappers::skip_outer_expressions(binary.right(), wrappers::TYPED);
    [(left, right), (right, left)]
        .into_iter()
        .filter(|&(operand, other)| {
            is_wide_integer(checker, operand, udon_int)
                && written_as_bigint(checker, other, udon_int)
        })
        .map(|(operand, _)| operand)
        .collect()
}

/// Whether the value of `node` goes on as a plain `bigint`, as in `v as UdonInt as bigint`. Why
/// refused there: the emitter would keep the Int32 carrier in an expression the source types as
/// an unbounded bigint, whose sums would then wrap. A repeated `as UdonInt` keeps the carrier.
pub fn widened_by_assertion(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
) -> bool {
    // A destination the source declares as a plain bigint (`const w: bigint = v as UdonInt`, a
    // parameter, a return) widens the value as an outer assertion does.
    if checker
        .get_contextual_type_exported(node, ContextFlags::None)
        .is_some_and(|ty| declares_plain_bigint(ty, udon_int))
    {
        return true;
    }
    let mut value = node;
    while let Some(assertion) = asserted_over(value) {
        if !assertion
            .type_node()
            .is_some_and(|ty| is_udon_int(checker.type_at(ty), udon_int))
        {
            return true;
        }
        value = assertion;
    }
    false
}

/// The carriers a composite bigint expression computes with, in one pass: whether a leaf is typed
/// `UdonInt` (its arithmetic is then native Int32 arithmetic, whose carrier an assertion must not
/// rewrap), and whether it computes with the plain `bigint` carrier (decimal text). A plain
/// carrier is a non-literal operand not typed `UdonInt`, or a computation with no `UdonInt` leaf
/// (`1n + 2n`, a conditional of literals), which no context turns into Int32. Arithmetic with
/// such an operand is bigint arithmetic, so an assertion wraps it even where another leaf is a
/// `UdonInt`. A bare literal adopts the carrier of the operand it meets.
fn leaf_carriers(node: P<Node>, checker: &mut Checker, udon_int: Option<P<Type>>) -> (bool, bool) {
    let node = wrappers::skip_outer_expressions(node, wrappers::TYPED);
    match node.kind() {
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            // The left operand of a comma is evaluated and discarded, so it fixes no carrier.
            let (left_udon, left_plain) = if binary.operator_token().kind() == Kind::CommaToken {
                (false, false)
            } else {
                leaf_carriers(binary.left(), checker, udon_int)
            };
            let (right_udon, right_plain) = leaf_carriers(binary.right(), checker, udon_int);
            let udon = left_udon || right_udon;
            (udon, left_plain || right_plain || !udon)
        }
        Kind::PrefixUnaryExpression => leaf_carriers(
            node.as_prefix_unary_expression().operand(),
            checker,
            udon_int,
        ),
        Kind::ConditionalExpression => {
            let conditional = node.as_conditional_expression();
            let (true_udon, true_plain) = leaf_carriers(conditional.when_true(), checker, udon_int);
            let (false_udon, false_plain) =
                leaf_carriers(conditional.when_false(), checker, udon_int);
            let udon = true_udon || false_udon;
            (udon, true_plain || false_plain || !udon)
        }
        Kind::BigIntLiteral => (false, false),
        _ => {
            let ty = checker.type_at(node);
            let udon = is_udon_int(ty, udon_int);
            let bigint = ty
                .flags()
                .intersects(TypeFlags::BigInt | TypeFlags::BigIntLiteral);
            (udon, bigint && !udon)
        }
    }
}

fn declares_plain_bigint(ty: P<Type>, udon_int: Option<P<Type>>) -> bool {
    if ty.flags() == TypeFlags::Union {
        return ty
            .types()
            .iter()
            .any(|member| declares_plain_bigint(*member, udon_int));
    }
    ty.flags()
        .intersects(TypeFlags::BigInt | TypeFlags::BigIntLiteral)
        && !is_udon_int(ty, udon_int)
}

/// `-v` of a value that is not itself a literal: a literal operand is a constant whose
/// range is checked where it is written.
fn is_bigint_negation(node: P<Node>) -> bool {
    node.kind() == Kind::PrefixUnaryExpression && {
        let unary = node.as_prefix_unary_expression();
        unary.operator() == Kind::MinusToken
            && wrappers::skip_outer_expressions(unary.operand(), wrappers::TYPED).kind()
                != Kind::BigIntLiteral
    }
}
