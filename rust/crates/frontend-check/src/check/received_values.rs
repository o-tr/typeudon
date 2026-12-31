//! The value a `yield` receives where the generator is consumed by a loop, a spread or a
//! collection: none of them passes a value to `next`, so it is `undefined`, and `const x = yield e;`
//! is `yield e; const x = undefined;`. A held iterator is given one by `next(value)`: the class
//! written for it reads what the call was given in the place of that `undefined`.
//!
//! Why the checker decides and the normalization only rewrites: the program that is registered
//! may type the received value `any`, which no local can hold, so the type of the local and whether
//! the target admits `undefined` at all are checker answers, recorded at the `yield` they apply to.
use super::called_body::CalledBodies;
use super::registration::SymbolAt;
use super::source::SourceInventory;
use super::*;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;

/// The `yield` an expression is made of, through the wrappers that only name a type for its value.
pub(super) fn peel_yield(node: P<Node>) -> Option<P<Node>> {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    (node.kind() == Kind::YieldExpression).then_some(node)
}

/// Whether every `as` and `satisfies` between the expression and its `yield` names a type that
/// admits `undefined`: `(void 0) as number` is a type error, as the value is `undefined` in Node.
fn wrappers_admit_undefined(checker: &mut Checker, expression: P<Node>) -> bool {
    let undefined = checker.get_undefined_type();
    let mut node = expression;
    while node.kind() != Kind::YieldExpression {
        if wrappers::is_outer_expression(
            node,
            tsrs_ast::OuterExpressionKinds::TypeAssertions
                | tsrs_ast::OuterExpressionKinds::Satisfies,
        ) {
            let named = checker.type_at(node);
            if !checker.is_type_assignable_to_exported(undefined, named) {
                return false;
            }
        }
        let Some(inner) = node.expression() else {
            return false;
        };
        node = inner;
    }
    true
}

/// Whether an `as` between the expression and its `yield` names the type of the value; a
/// `satisfies` leaves the type of its operand.
fn asserted(expression: P<Node>) -> bool {
    let mut node = expression;
    while node.kind() != Kind::YieldExpression {
        if wrappers::is_outer_expression(node, tsrs_ast::OuterExpressionKinds::TypeAssertions) {
            return true;
        }
        let Some(inner) = node.expression() else {
            return false;
        };
        node = inner;
    }
    false
}

/// Whether a `!` sits between the expression and its `yield`.
fn has_non_null(expression: P<Node>) -> bool {
    let mut node = expression;
    while node.kind() != Kind::YieldExpression {
        if node.kind() == Kind::NonNullExpression {
            return true;
        }
        let Some(inner) = node.expression() else {
            return false;
        };
        node = inner;
    }
    false
}

/// Whether a generator declared at the top of the module completes normally with `undefined`
/// alone: none of its `return`s (nested functions aside) carries a value other than `void e` and
/// the global `undefined`. Neither a `void` annotation nor a binding named `undefined` proves it.
fn is_silent_generator(
    checker: &mut Checker,
    input: &SourceInventory<'_>,
    generator: P<Node>,
) -> bool {
    // The registration's typed nodes can omit an entire generic body. Absence of
    // returns there is not a proof. Read the complete reached source body, including
    // generic templates, and refuse the proof if its exact body is not in that inventory.
    let Some(body) = generator.body() else {
        return false;
    };
    let Some(end) = body.global_end() else {
        return false;
    };
    let Some(mut nodes) = input.ordered_source().within(body, end) else {
        return false;
    };
    let undefined = checker.get_undefined_symbol();
    !nodes.any(|node| {
        if node.kind() != Kind::ReturnStatement
            || value_flow::enclosing_function(node) != Some(generator)
        {
            return false;
        }
        let Some(value) = node.expression().map(tsrs_ast::skip_parentheses) else {
            return false;
        };
        value.kind() != Kind::VoidExpression
            && !(value.kind() == Kind::Identifier
                && checker.get_symbol_at_location_exported(value) == Some(undefined))
    })
}

/// Whether the `yield` evaluates to `undefined` where the generator is consumed: any `yield`, and a
/// `yield*` of an array literal or of a call of a module generator that completes with `undefined`.
fn evaluates_to_undefined(
    checker: &mut Checker,
    input: &SourceInventory<'_>,
    calls: &mut CalledBodies,
    yielded: P<Node>,
) -> bool {
    let delegate = yielded.as_yield_expression();
    if delegate.asterisk_token().is_none() {
        return true;
    }
    let Some(operand) = delegate.expression().map(tsrs_ast::skip_parentheses) else {
        return false;
    };
    match operand.kind() {
        Kind::ArrayLiteralExpression => true,
        Kind::CallExpression => checker
            .get_resolved_signature_exported(operand)
            .declaration()
            .is_some_and(|declaration| {
                declaration.kind() == Kind::FunctionDeclaration
                    && declaration
                        .as_function_declaration()
                        .asterisk_token()
                        .is_some()
                    && declaration
                        .parent()
                        .is_some_and(|parent| parent.kind() == Kind::SourceFile)
                    // A signature can describe another function value; only the checked
                    // call's actual source body can prove its normal completion is undefined.
                    && calls.of(checker, &input.source_nodes, operand) == Some(declaration)
                    && is_silent_generator(checker, input, declaration)
            }),
        _ => false,
    }
}

fn offset(source: &str, node: P<Node>) -> Option<InstancePosition> {
    node.global_pos()
        .map(|start| InstancePosition::authored(tsrs_scanner::skip_trivia(source, start)))
}

/// The type a `const` or `let` takes that a `yield` initializes, when its rewrite is admitted, and
/// the offset of the `yield`, which the normalization rewrites. An annotation or an assertion
/// around the `yield` that excludes `undefined` admits nothing, and the local keeps the type the
/// checker gave it (the lowering then names the generator).
///
/// `held` are the locals that a held iterator may be sent a value for, by the start of their name:
/// their type is that value's with `undefined` (`held_iterators::types`).
pub fn received_local(
    checker: &mut Checker,
    input: &SourceInventory<'_>,
    calls: &mut CalledBodies,
    declaration: P<Node>,
    held: &HashSet<InstancePosition>,
    source: &str,
) -> Option<(P<Type>, InstancePosition)> {
    let name = declaration
        .name()
        .filter(|name| name.kind() == Kind::Identifier)?;
    let initializer = declaration.initializer()?;
    let yielded = peel_yield(initializer)?;
    let list = declaration
        .parent()
        .filter(|list| list.kind() == Kind::VariableDeclarationList)?;
    if list
        .as_variable_declaration_list()
        .declarations()
        .nodes()
        .len()
        != 1
        || !list
            .parent()
            .is_some_and(|statement| statement.kind() == Kind::VariableStatement)
        || !(tsrs_ast::is_var_const(declaration) || tsrs_ast::is_var_let(declaration))
        || !evaluates_to_undefined(checker, input, calls, yielded)
        || !wrappers_admit_undefined(checker, initializer)
    {
        return None;
    }
    let symbol = checker.symbol_at(name)?;
    let declared = crate::check::element_types::symbol_type(checker, symbol);
    let undefined = checker.get_undefined_type();
    let given = offset(source, name).is_some_and(|name| held.contains(&name));
    let ty = if declaration.type_node().is_some() || given {
        if !checker.is_type_assignable_to_exported(undefined, declared) {
            return None;
        }
        declared
    } else if !asserted(initializer) {
        // The type the original gives it is what `next` would pass (`any`, or the third type
        // argument of the generator), and nothing passes one: the local holds `undefined`. The
        // authored check types a `let` so too, and refuses a later write of another type.
        undefined
    } else if has_non_null(initializer) {
        // `(yield e as T | undefined)!` types the local `NonNullable<T>`, while the value that
        // is written once the assertion is dropped is `undefined`.
        return None;
    } else {
        declared
    };
    Some((ty, offset(source, yielded)?))
}

/// The `yield` of `target = yield e;` as a whole statement, when the target is a local or a field
/// of `this` that admits `undefined`. Why no other member: the target of an assignment is evaluated
/// before the `yield`, so `other.x = yield e` reads `other` first, and only `this` (and a local,
/// which nothing outside the generator writes) is the same after it.
pub fn received_assignment(
    checker: &mut Checker,
    input: &SourceInventory<'_>,
    calls: &mut CalledBodies,
    yielded: P<Node>,
    source: &str,
) -> Option<InstancePosition> {
    let outer = wrappers::outer(yielded, wrappers::ANY);
    let assignment = outer.parent().filter(|parent| {
        parent.kind() == Kind::BinaryExpression
            && parent.as_binary_expression().right() == outer
            && parent.as_binary_expression().operator_token().kind() == Kind::EqualsToken
    })?;
    assignment
        .parent()
        .filter(|statement| statement.kind() == Kind::ExpressionStatement)?;
    let target = tsrs_ast::skip_parentheses(assignment.as_binary_expression().left());
    let plain = match target.kind() {
        Kind::Identifier => true,
        Kind::PropertyAccessExpression => target
            .expression()
            .is_some_and(|object| object.kind() == Kind::ThisKeyword),
        _ => false,
    };
    let undefined = checker.get_undefined_type();
    let held = checker.type_at(target);
    if !plain
        || !evaluates_to_undefined(checker, input, calls, yielded)
        || !wrappers_admit_undefined(checker, outer)
        || !checker.is_type_assignable_to_exported(undefined, held)
    {
        return None;
    }
    offset(source, yielded)
}
