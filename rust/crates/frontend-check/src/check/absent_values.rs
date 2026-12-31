use super::called_body::CalledBodies;
use super::source::Ordered;
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// The expressions whose type includes `undefined`, which the density analysis asks about the
/// values a program stores into an array. Why the checker's type and not the spelling: a local, a
/// call result, an element read, a conditional or a logical expression can all be `undefined` and
/// none is spelled `undefined`. Why every expression and not a list of the storing places: a place
/// left out would be taken to hold a present value.
///
/// Also the stored `const` values the checker proves present: the elements of an array literal, the
/// right side of an assignment, an argument of a call and what a callback returns.
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) {
    let mut operands: Vec<P<Node>> = Vec::new();
    for &node in nodes {
        match node.kind() {
            Kind::ArrayLiteralExpression => {
                operands.extend(node.as_array_literal_expression().elements().nodes().iter());
            }
            Kind::BinaryExpression
                if tsrs_ast::is_assignment_operator(
                    node.as_binary_expression().operator_token().kind(),
                ) =>
            {
                operands.push(node.as_binary_expression().right());
            }
            Kind::CallExpression => operands.extend(node.arguments().iter().copied()),
            // What a callback returns: `map` stores it into the result, and the checker's type of
            // the returned expression is narrowed by the callback's own guards, which a binding's
            // declared type is not.
            Kind::ReturnStatement => operands.extend(node.expression()),
            Kind::ArrowFunction => {
                if let Some(body) = node.body()
                    && body.kind() != Kind::Block
                {
                    operands.push(body);
                }
            }
            _ => {}
        }
    }
    let stored: HashSet<P<Node>> = operands.into_iter().collect();
    for &node in nodes {
        // A shorthand name is the value of its property, which `is_expression_node` leaves out.
        let shorthand = crate::symbol_uses::shorthand_name(node).is_some();
        if !shorthand && !stored.contains(&node) && !tsrs_ast::is_expression_node(node) {
            continue;
        }
        let mut operand = node;
        // The lowering erases parentheses, type assertions, `satisfies` and non-null assertions
        // and lowers the expression under them. The value under an assertion is what can be
        // `undefined` at run time, whatever type the assertion claims. Every span on the way down
        // is recorded because some wrappers are not erased: an assertion of an opaque value is
        // lowered as a projection with an expression of its own.
        let mut spans = Vec::new();
        loop {
            if let Some(start) = operand.global_pos()
                && let Some(end) = operand.global_end()
            {
                spans.push(InstanceSpan::authored(
                    tsrs_scanner::skip_trivia(source, start),
                    end,
                ));
            }
            if !matches!(
                operand.kind(),
                Kind::ParenthesizedExpression
                    | Kind::AsExpression
                    | Kind::TypeAssertionExpression
                    | Kind::SatisfiesExpression
                    | Kind::NonNullExpression
            ) {
                break;
            }
            operand = operand.expression().expect("a wrapper has an expression");
        }
        if nullability::may_be_undefined(number_text::value_type(checker, operand)) {
            checked.absent_values.extend(spans);
        } else if stored.contains(&node) && is_const_binding(checker, operand) {
            checked.present_values.extend(spans);
        }
    }
}

/// Whether `operand` names a `const` variable. Why not a `let`: TypeScript keeps a narrowing of a
/// `let` across a call that assigns it from a closure, so the narrowed type says nothing there.
pub(super) fn is_const_binding(checker: &mut Checker, operand: P<Node>) -> bool {
    operand.kind() == Kind::Identifier
        && checker
            .get_symbol_at_location_exported(operand)
            .and_then(|symbol| symbol.value_declaration())
            .filter(|variable| variable.kind() == Kind::VariableDeclaration)
            .and_then(|variable| variable.parent())
            .is_some_and(|list| list.flags().contains(tsrs_ast::NodeFlags::Const))
}

/// The first parameters of callbacks that the program narrows on its own word: a cast or a
/// non-null assertion anywhere in the callback, or a call whose resolved signature declares a written
/// type predicate (or an assertion) on the argument that is the parameter. TypeScript trusts both, so
/// the parameter may still be the stored `undefined` of the array the callback walks. The
/// parameter is found by its symbol, so a shadowing binding of the same name is another
/// parameter, and a call that only consumes it (the signature declares no predicate on it) leaves
/// the type the checker computed from the body's own guards. Why not `new` or a tagged template:
/// neither narrows an argument.
pub(super) fn collect_narrowed_parameters(
    checker: &mut Checker,
    functions: &[P<Node>],
    nodes: Ordered<'_>,
    all: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) {
    let mut calls = CalledBodies::default();
    let mut proof = PredicateProof {
        nodes,
        all,
        calls: &mut calls,
    };
    for &function in functions {
        if !matches!(
            function.kind(),
            Kind::ArrowFunction | Kind::FunctionExpression
        ) {
            continue;
        }
        let Some(name) = function
            .parameters()
            .first()
            .and_then(|parameter| parameter.name())
        else {
            continue;
        };
        let (Some(span_start), Some(span_end)) = (name.global_pos(), name.global_end()) else {
            continue;
        };
        if parameter_proof(checker, &mut proof, function, 0, &mut Vec::new())
            == Some(Narrowing::Asserted)
        {
            checked.narrowed_parameters.insert(InstanceSpan::authored(
                tsrs_scanner::skip_trivia(source, span_start),
                span_end,
            ));
        }
    }
}

/// Whether the wrapper arrow (a)=>callback(a) narrows its parameter on the program's word: it
/// calls a predicate that TypeScript does not check.
pub fn callback_wrapper_facts(
    checker: &mut Checker,
    nodes: Ordered<'_>,
    all: &[P<Node>],
    calls: &mut CalledBodies,
    callback: P<Node>,
) -> bool {
    let mut proof = PredicateProof { nodes, all, calls };
    let ty = crate::check::element_types::type_at(checker, callback);
    let signatures = checker
        .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
        .to_vec();
    signatures.into_iter().any(|signature| {
        let Some(predicate) = checker.get_type_predicate_of_signature_exported(signature) else {
            return false;
        };
        let (Some(_), Some(parameter)) = (signature.declaration(), predicate.parameter_index())
        else {
            return false;
        };
        predicate.kind() == tsrs_checker::TypePredicateKind::Identifier
            && predicate_proof(
                checker,
                &mut proof,
                Some(callback),
                signature,
                Some(parameter),
                &mut Vec::new(),
            ) == Narrowing::Asserted
    })
}

struct PredicateProof<'a, 'b> {
    nodes: Ordered<'a>,
    all: &'a [P<Node>],
    calls: &'b mut CalledBodies,
}

/// Preserve the prior inference-only verdict, and distinguish a proof that depends on
/// a verified written predicate: every enclosing callee must authenticate its body too.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Narrowing {
    Inferred,
    ProvenWritten,
    Asserted,
}

/// Whether `function` holds a cast or a non-null assertion, or a reference to its parameter at
/// `position` narrows it on the program's word (see `narrows_on_word`); `None` where the
/// function, the parameter's name or its symbol is not found among `nodes`. `pending` holds the functions whose answer is being computed.
fn parameter_proof(
    checker: &mut Checker,
    proof: &mut PredicateProof<'_, '_>,
    function: P<Node>,
    position: usize,
    pending: &mut Vec<P<Node>>,
) -> Option<Narrowing> {
    let name = function.parameters().get(position)?.name()?;
    let end = function.global_end()?;
    let inside = proof.nodes.within(function, end)?;
    if name.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(name)?;
    let text = name.text();
    pending.push(function);
    let mut narrowed = Narrowing::Inferred;
    for node in inside {
        // Why an assertion that is not over the parameter: the predicate TypeScript infers
        // is checked against the types of the whole test, so `x !== (0 as unknown as
        // undefined)` is inferred to exclude `undefined` while it compares with `0`.
        let next = if matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression | Kind::NonNullExpression
        ) {
            Narrowing::Asserted
        } else if node.kind() == Kind::Identifier
            && node != name
            && node.text() == text
            && checker.get_symbol_at_location_exported(node) == Some(symbol)
        {
            narrows_on_word(checker, proof, node, function, pending)
        } else {
            Narrowing::Inferred
        };
        narrowed = narrowed.max(next);
        if narrowed == Narrowing::Asserted {
            break;
        }
    }
    pending.pop();
    Some(narrowed)
}

/// Whether the reference `reference` inside `function` is under a cast or a non-null assertion, or
/// is itself an argument of a call whose signature declares a predicate on it, or the receiver of
/// a call whose signature declares one on `this`, unless the call's answer is dropped (see
/// `answer_dropped`).
fn narrows_on_word(
    checker: &mut Checker,
    proof: &mut PredicateProof<'_, '_>,
    reference: P<Node>,
    function: P<Node>,
    pending: &mut Vec<P<Node>>,
) -> Narrowing {
    let mut narrowed = Narrowing::Inferred;
    let mut child = reference;
    // Only parentheses lie between the reference and the argument that names it.
    let mut direct = true;
    while let Some(parent) = child.parent() {
        if parent == function {
            return narrowed;
        }
        match parent.kind() {
            Kind::AsExpression | Kind::TypeAssertionExpression | Kind::NonNullExpression => {
                return Narrowing::Asserted;
            }
            // `x.isA()` where the method declares `this is A`: the receiver is narrowed by a
            // predicate that is always written, as TypeScript infers none on `this`.
            Kind::CallExpression
                if matches!(
                    child.kind(),
                    Kind::PropertyAccessExpression | Kind::ElementAccessExpression
                ) && parent.expression() == Some(child)
                    && child.expression().is_some_and(|object| {
                        let mut object = object;
                        object = wrappers::skip_outer_expressions(object, wrappers::PARENTHESES);
                        object == reference
                    }) =>
            {
                let signature = checker.get_resolved_signature_exported(parent);
                if checker
                    .get_type_predicate_of_signature_exported(signature)
                    .is_some_and(|predicate| {
                        predicate.kind() == tsrs_checker::TypePredicateKind::This
                    })
                    && !answer_dropped(parent)
                {
                    return Narrowing::Asserted;
                }
            }
            Kind::CallExpression => {
                let arguments = parent.arguments();
                let position = arguments.iter().position(|argument| *argument == child);
                if let Some(position) = position {
                    let signature = checker.get_resolved_signature_exported(parent);
                    if let Some(predicate) =
                        checker.get_type_predicate_of_signature_exported(signature)
                        && predicate.kind() == tsrs_checker::TypePredicateKind::Identifier
                    {
                        // A spread before the argument fills any number of parameters from
                        // its own position on, so the argument may fill the predicate's parameter
                        // only when that parameter is not before the first spread.
                        let first_spread = arguments[..position]
                            .iter()
                            .position(|argument| argument.kind() == Kind::SpreadElement);
                        let fills = match (first_spread, predicate.parameter_index()) {
                            (None, index) => index == Some(position),
                            (Some(spread), index) => index.is_some_and(|index| index >= spread),
                        };
                        if fills && direct && !answer_dropped(parent) {
                            narrowed = narrowed.max(predicate_proof(
                                checker,
                                proof,
                                parent.expression(),
                                signature,
                                predicate.parameter_index(),
                                pending,
                            ));
                            if narrowed == Narrowing::Asserted {
                                return narrowed;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        if parent.kind() != Kind::ParenthesizedExpression {
            direct = false;
        }
        child = parent;
    }
    narrowed
}

/// Whether the answer of the predicate call `call` is dropped where it is written: the call is a
/// statement, the operand of `void` or the left side of a comma. TypeScript narrows an argument by
/// a predicate only where the answer is a condition, so such a call leaves the argument's type to
/// the tests around it; an assertion narrows as a statement and is not asked here. Why the dropped
/// forms are listed and not the forms that reach the returned value: an answer narrows through any
/// condition (an `if` that throws, a loop, a `case`), so a form missing from a list of uses would
/// be an unchecked narrowing taken as checked, where one missing from this list is only refused.
fn answer_dropped(call: P<Node>) -> bool {
    let mut child = call;
    while let Some(parent) = child.parent() {
        match parent.kind() {
            Kind::ParenthesizedExpression => child = parent,
            Kind::ExpressionStatement | Kind::VoidExpression => return true,
            Kind::BinaryExpression => {
                let binary = parent.as_binary_expression();
                return binary.operator_token().kind() == Kind::CommaToken
                    && binary.left() == child;
            }
            _ => return false,
        }
    }
    false
}

/// A checked predicate may depend on another body's inferred guard. A written
/// predicate is usable only with the same inference proof as validation, no
/// assertions/cycles, and a canonical receipt for each invoked body on that path.
fn predicate_proof(
    checker: &mut Checker,
    proof: &mut PredicateProof<'_, '_>,
    callee: Option<P<Node>>,
    signature: P<tsrs_checker::Signature>,
    parameter: Option<usize>,
    pending: &mut Vec<P<Node>>,
) -> Narrowing {
    let (Some(declaration), Some(parameter)) = (signature.declaration(), parameter) else {
        return Narrowing::Asserted;
    };
    // A borrowed declaration can supply an inferred predicate too. Its body
    // proves nothing about a different function stored under the same type.
    let held = declaration.body().is_none()
        || ((declaration.type_node().is_some() || declaration.kind() == Kind::FunctionDeclaration)
            && callee.and_then(|value| proof.calls.named(checker, proof.all, value, declaration))
                != Some(declaration));
    let declaration = if held {
        let Some(body) = callee.and_then(|value| {
            super::type_predicates::held_body(
                checker,
                proof.calls,
                proof.all,
                value,
                signature,
                parameter,
            )
        }) else {
            return Narrowing::Asserted;
        };
        if declaration.body().is_some() && declaration != body {
            return Narrowing::Asserted;
        }
        body
    } else {
        declaration
    };
    if pending.contains(&declaration) {
        return Narrowing::Asserted;
    }
    let written = declaration.type_node().is_some();
    if written
        && super::type_predicates::body_proves_written(checker, declaration) != Some(parameter)
    {
        return Narrowing::Asserted;
    }
    let body = parameter_proof(checker, proof, declaration, parameter, pending)
        .unwrap_or(Narrowing::Asserted);
    if body == Narrowing::Asserted {
        return body;
    }
    if held || written {
        return Narrowing::ProvenWritten;
    }
    if body == Narrowing::ProvenWritten {
        if callee.and_then(|callee| proof.calls.named(checker, proof.all, callee, declaration))
            != Some(declaration)
        {
            return Narrowing::Asserted;
        }
        return Narrowing::ProvenWritten;
    }
    Narrowing::Inferred
}
