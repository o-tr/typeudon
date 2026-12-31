//! Whether a use of a value asks only for its truth or presence, or drops it, by the syntax
//! around it. The questions differ in what else they let pass, and each says what.

use super::registration::SymbolAt;
use super::*;
use tsrs_ast::{FlowFlags, FlowNode};

/// Whether `node` is the test that decides which way `parent`, a branch, a loop or `?:`, goes.
fn branch_test(node: P<Node>, parent: P<Node>) -> bool {
    let kind = parent.kind();
    if kind == Kind::IfStatement || kind == Kind::WhileStatement || kind == Kind::DoStatement {
        parent.expression() == Some(node)
    } else if kind == Kind::ForStatement {
        parent.as_for_statement().condition() == Some(node)
    } else {
        kind == Kind::ConditionalExpression
            && parent.as_conditional_expression().condition() == node
    }
}

/// Whether `node` only decides which way control goes, through `!`, `&&` and `||`.
pub fn is_condition(node: P<Node>) -> bool {
    condition_root(node).is_some()
}

/// The actual complete branch test containing this term. An independent
/// trailing term does not make the complete compound guard independent.
pub(super) fn condition_root(node: P<Node>) -> Option<P<Node>> {
    let parent = node.parent()?;
    if branch_test(node, parent) {
        return Some(node);
    }
    let kind = parent.kind();
    let passes = if kind == Kind::PrefixUnaryExpression {
        parent.as_prefix_unary_expression().operator == Kind::ExclamationToken
    } else if kind == Kind::BinaryExpression {
        let operator = parent.as_binary_expression().operator_token().kind();
        operator == Kind::AmpersandAmpersandToken || operator == Kind::BarBarToken
    } else {
        kind == Kind::ParenthesizedExpression
    };
    passes.then(|| condition_root(parent)).flatten()
}

/// Whether the value read at `node` is used only to ask whether it is there: tested for truth, or
/// compared with `undefined` or `null`. Why: a method of an interface is dispatched by a helper
/// that takes the call's arguments and has no value of its own, but its presence has one.
pub(super) fn only_presence_is_read(checker: &mut Checker, node: P<Node>) -> bool {
    let mut below = node;
    while let Some(above) = below.parent() {
        match above.kind() {
            Kind::ParenthesizedExpression | Kind::NonNullExpression => below = above,
            Kind::IfStatement
            | Kind::WhileStatement
            | Kind::DoStatement
            | Kind::ForStatement
            | Kind::ConditionalExpression => return branch_test(below, above),
            Kind::PrefixUnaryExpression => {
                return above.as_prefix_unary_expression().operator() == Kind::ExclamationToken;
            }
            Kind::BinaryExpression => {
                let binary = above.as_binary_expression();
                match binary.operator_token().kind() {
                    // A falsy left side is the value, and it is `undefined` as written.
                    Kind::AmpersandAmpersandToken if binary.left() == below => return true,
                    // Otherwise the value of the whole stands where this one did.
                    Kind::AmpersandAmpersandToken | Kind::BarBarToken => below = above,
                    Kind::EqualsEqualsToken
                    | Kind::ExclamationEqualsToken
                    | Kind::EqualsEqualsEqualsToken
                    | Kind::ExclamationEqualsEqualsToken => {
                        let other = if binary.left() == below {
                            binary.right()
                        } else {
                            binary.left()
                        };
                        return crate::check::held_literal::written_nullish(checker, other);
                    }
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}

enum BinaryObservation {
    Strict { unequal: FlowFlags },
    Loose { unequal: FlowFlags },
    Comma,
}

fn binary_observation(operator: Kind) -> Option<BinaryObservation> {
    match operator {
        Kind::EqualsEqualsEqualsToken => Some(BinaryObservation::Strict {
            unequal: FlowFlags::FalseCondition,
        }),
        Kind::ExclamationEqualsEqualsToken => Some(BinaryObservation::Strict {
            unequal: FlowFlags::TrueCondition,
        }),
        kind @ (Kind::EqualsEqualsToken | Kind::ExclamationEqualsToken) => {
            Some(BinaryObservation::Loose {
                unequal: if kind == Kind::ExclamationEqualsToken {
                    FlowFlags::TrueCondition
                } else {
                    FlowFlags::FalseCondition
                },
            })
        }
        Kind::CommaToken => Some(BinaryObservation::Comma),
        _ => None,
    }
}

/// The actual result of comparing an absent optional-chain arm (undefined)
/// to a written effect-free counterpart. Strict present literals are unequal;
/// a loose comparison is admitted here only for an actual nullish literal.
#[derive(Clone, Copy, Debug)]
pub(super) struct AbsentComparison {
    pub strict: bool,
    pub unequal: bool,
    pub absent: bool,
}

pub(super) fn absent_comparison(
    checker: &mut Checker,
    operator: Kind,
    other: P<Node>,
) -> Option<AbsentComparison> {
    let (strict, unequal) = match binary_observation(operator)? {
        BinaryObservation::Strict { unequal } => (true, unequal),
        BinaryObservation::Loose { unequal } => (false, unequal),
        BinaryObservation::Comma => return None,
    };
    let unequal = unequal == FlowFlags::TrueCondition;
    let same = match super::held_literal::written_nullish_value(checker, other) {
        Some(super::held_literal::Nullish::Undefined) => true,
        Some(super::held_literal::Nullish::Null) => !strict,
        None if strict && super::held_literal::written_literal(checker, other).is_some() => false,
        None => return None,
    };
    Some(AbsentComparison {
        strict,
        unequal,
        absent: same != unequal,
    })
}

/// Whether the use `parent` of the value `node` reads no member of it: it discards the value, or
/// reads whether there is one or which one it is.
pub(super) fn observes_only(checker: &mut Checker, node: P<Node>, parent: P<Node>) -> bool {
    match parent.kind() {
        Kind::ExpressionStatement
        | Kind::VoidExpression
        // Why any part of a `for`: its initializer and its step drop their values.
        | Kind::ForStatement
        | Kind::SwitchStatement
        | Kind::CaseClause => true,
        Kind::PrefixUnaryExpression => {
            parent.as_prefix_unary_expression().operator() == Kind::ExclamationToken
        }
        Kind::IfStatement
        | Kind::WhileStatement
        | Kind::DoStatement
        | Kind::ConditionalExpression => branch_test(node, parent),
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            match binary_observation(binary.operator_token().kind()) {
                Some(BinaryObservation::Strict { .. }) => true,
                // Why only a test of presence: lowering has no loose equality of two objects.
                Some(BinaryObservation::Loose { .. }) => {
                    let other = if binary.left() == node {
                        binary.right()
                    } else {
                        binary.left()
                    };
                    let other = crate::check::element_types::type_at(checker, other);
                    nullability::is_nullish(other)
                }
                Some(BinaryObservation::Comma) => binary.left() == node,
                None => false,
            }
        }
        _ => false,
    }
}

/// Whether the parent of `node` asks nothing of it but whether it is there, or drops it.
pub(super) fn only_tested(checker: &mut Checker, node: P<Node>) -> bool {
    let Some(parent) = node.parent() else {
        return true;
    };
    match parent.kind() {
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            let operator = binary.operator_token().kind();
            if operator == Kind::EqualsEqualsToken
                || operator == Kind::EqualsEqualsEqualsToken
                || operator == Kind::ExclamationEqualsToken
                || operator == Kind::ExclamationEqualsEqualsToken
            {
                [binary.left(), binary.right()]
                    .into_iter()
                    .any(|operand| nullability::is_nullish(checker.type_at(operand)))
            } else {
                // An operand of an assignment, `&&` or a comma.
                operator == Kind::EqualsToken
                    || operator == Kind::AmpersandAmpersandToken
                    || operator == Kind::CommaToken
            }
        }
        Kind::ExpressionStatement
        | Kind::VoidExpression
        | Kind::PrefixUnaryExpression
        | Kind::IfStatement
        | Kind::WhileStatement
        | Kind::DoStatement
        | Kind::ForStatement
        | Kind::ConditionalExpression
        // Asked by the `typeof` arm of `demote_by_uses`.
        | Kind::TypeOfExpression
        // A type position and an export name read no value.
        | Kind::TypeQuery
        | Kind::ExportSpecifier => true,
        _ => false,
    }
}

/// All uses must observe the incoming value in this invocation. A capture, write or
/// escaping copy would need its own proof that the destination can hold absence.
pub fn observes_optional_parameter(
    checker: &mut Checker,
    uses: &source::LocalBindingUses<'_>,
    function: P<Node>,
    parameter: P<Node>,
    log_host: Option<&host_registry::HostRegistry>,
) -> bool {
    parameter.initializer().is_none()
        && parameter
            .name()
            .is_some_and(|name| name.kind() == Kind::Identifier)
        && uses
            .parameter_uses(checker, parameter)
            .is_some_and(|reads| {
                reads.iter().all(|&read| {
                    value_flow::running_code(read) == Some(function)
                        && observes_optional_value(checker, read, log_host)
                })
            })
}

/// A loop can keep the optional read for local observations. Record members
/// still require the ordinary receiver proof. Scalar consumers need proof at
/// each read because the declared element type already excludes undefined.
pub fn observes_iteration_binding(
    checker: &mut Checker,
    uses: &source::LocalBindingUses<'_>,
    declaration: P<Node>,
    (element, ordinary_log): (ArrayElementKind, bool),
    host: &host_registry::HostRegistry,
    authority: &super::registration::FlowAuthority<'_>,
) -> Option<typeudon_hir::IterationObservation> {
    let record = matches!(element, ArrayElementKind::Object(_));
    // The ordinary owned reference descriptor distinguishes a missing slot
    // from its native payload. Keep the same checked local observation
    // boundary; an Inspector array or an unproved receiver is not evidence.
    let external = matches!(
        element,
        ArrayElementKind::External(_) | ArrayElementKind::NullableExternal(_)
    );
    let nullable_external = matches!(element, ArrayElementKind::NullableExternal(_));
    let existing_scalar = matches!(
        element,
        ArrayElementKind::Scalar(ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean)
    );
    let scalar = match element {
        // Single has no presence-array representation, so it keeps its
        // refusal even when an authored guard would exclude a hole.
        ArrayElementKind::Scalar(kind) if kind != ScalarKind::Single => Some(kind),
        _ => None,
    };
    if !record && !external && scalar.is_none() {
        return None;
    }
    let reads = uses.by_declaration(checker).get(&declaration)?;
    let symbol = declaration
        .name()
        .and_then(|name| checker.symbol_at(name))?;
    let owner = value_flow::running_code(declaration);
    let proof = scalar.map(|kind| PresentProof {
        symbol,
        spelling: kind.typeof_spelling(),
        owner,
        authority,
    });
    let mut observed = false;
    let mut proved = false;
    let mut log = false;
    for &read in reads {
        if value_flow::running_code(read) != owner {
            return None;
        }
        // The same canonical log sink already observes optional scalar
        // payloads at indexed reads. This is an actual consuming observation
        // of the carried value, not evidence that the element is present.
        if observes_optional_value(checker, read, (!record).then_some(host)) {
            observed = true;
        } else if existing_scalar && ordinary_log && observed_log_argument(checker, read, host) {
            observed = true;
            log = true;
        } else if !record {
            if nullable_external {
                if !after_nullish_tests(checker, read, symbol, authority) {
                    return None;
                }
                proved = true;
            } else if after_presence_test(checker, read) {
                // A checked strict undefined edge proves presence for every scalar kind,
                // like the strict typeof edge below; this is not an observed-only use.
                proved = true;
            } else if proof
                .as_ref()
                .is_some_and(|proof| proof.read(checker, read))
            {
                proved = true;
            } else {
                return None;
            }
        } else {
            let used = crate::wrappers::outer(read, crate::wrappers::PARENTHESES);
            if !used.parent().is_some_and(|parent| {
                parent.kind() == Kind::PropertyAccessExpression && parent.expression() == Some(used)
            }) {
                return None;
            }
        }
    }
    // A scalar kind outside the original observed set is admitted only when a
    // checked strict undefined or strict typeof edge proves a consuming read
    // present; the observed-only rule for those kinds stays unchanged.
    if scalar.is_some() && !existing_scalar && !proved {
        return None;
    }
    observed.then_some(if log {
        typeudon_hir::IterationObservation::ClosedLog
    } else {
        typeudon_hir::IterationObservation::Checked
    })
}

/// The authored condition term and the edge's truth for it. Parentheses
/// preserve the edge; a logical negation flips it. Consumers authenticate
/// the resulting actual term rather than inspecting a nearby syntax branch.
pub fn condition_value(flow: P<FlowNode>) -> Option<(P<Node>, bool)> {
    let mut truth = flow.flags().intersects(FlowFlags::TrueCondition);
    if truth == flow.flags().intersects(FlowFlags::FalseCondition) {
        return None;
    }
    let mut term = flow.node()?;
    loop {
        term = tsrs_ast::skip_parentheses(term);
        if term.kind() != Kind::PrefixUnaryExpression {
            return Some((term, truth));
        }
        let unary = term.as_prefix_unary_expression();
        if unary.operator != Kind::ExclamationToken {
            return Some((term, truth));
        }
        truth = !truth;
        term = unary.operand;
    }
}

/// The operand whose strict comparison to a written undefined literal is
/// unequal on this actual checked flow edge. No lexical spelling or type-only
/// narrowing is treated as an absent value.
fn defined_operand(checker: &mut Checker, flow: P<FlowNode>) -> Option<P<Node>> {
    let (value, excluded) = excluded_nullish(checker, flow)?;
    (excluded == super::held_literal::Nullish::Undefined).then_some(value)
}

/// The strict comparison of an actual operand to a written absent primitive,
/// and the branch outcome that excludes that primitive.
fn strict_nullish_comparison(
    checker: &mut Checker,
    test: P<Node>,
) -> Option<(P<Node>, super::held_literal::Nullish, bool)> {
    let test = tsrs_ast::skip_parentheses(test);
    if test.kind() != Kind::BinaryExpression {
        return None;
    }
    let binary = test.as_binary_expression();
    let BinaryObservation::Strict { unequal } = binary_observation(binary.operator_token().kind())?
    else {
        return None;
    };
    let left = tsrs_ast::skip_parentheses(binary.left());
    let right = tsrs_ast::skip_parentheses(binary.right());
    [(left, right), (right, left)]
        .into_iter()
        .find_map(|(value, absent)| {
            super::held_literal::written_nullish_value(checker, absent)
                .map(|literal| (value, literal, unequal == FlowFlags::TrueCondition))
        })
}

fn excluded_nullish(
    checker: &mut Checker,
    flow: P<FlowNode>,
) -> Option<(P<Node>, super::held_literal::Nullish)> {
    let (test, truth) = condition_value(flow)?;
    let (value, absent, unequal) = strict_nullish_comparison(checker, test)?;
    (truth == unequal).then_some((value, absent))
}

/// The same bounded condition path used for checked immutable iteration
/// consumers, with two independent absence exclusions. Neither strict null
/// nor strict undefined alone proves a nullable host-reference read.
fn after_nullish_tests(
    checker: &mut Checker,
    read: P<Node>,
    symbol: P<Symbol>,
    authority: &super::registration::FlowAuthority<'_>,
) -> bool {
    let Some(flow) = read.flow_node() else {
        return false;
    };
    let mut null = false;
    let mut undefined = false;
    super::registration::preceding_protected_condition(
        checker,
        flow,
        symbol,
        authority,
        |checker, flow| {
            if let Some((value, absent)) = excluded_nullish(checker, flow)
                && value.kind() == Kind::Identifier
                && super::registration::use_symbol(checker, value) == Some(symbol)
            {
                match absent {
                    super::held_literal::Nullish::Null => null = true,
                    super::held_literal::Nullish::Undefined => undefined = true,
                }
            }
            null && undefined
        },
        |checker, expression| {
            strict_nullish_comparison(checker, expression).is_some_and(|(value, _, _)| {
                value.kind() == Kind::Identifier
                    && super::registration::use_symbol(checker, value) == Some(symbol)
            })
        },
    )
    .is_some()
}

/// An actual comparison edge can exclude undefined exactly when its
/// outcome differs from the shared absent-operand result. The true
/// truthiness path of the authored value itself also excludes undefined.
/// A true test of some other expression cannot authorize its operands.
pub fn present_operand(checker: &mut Checker, flow: P<FlowNode>) -> Option<P<Node>> {
    let (test, truth) = condition_value(flow)?;
    if test.kind() == Kind::BinaryExpression {
        let binary = test.as_binary_expression();
        for (value, other) in [
            (binary.left(), binary.right()),
            (binary.right(), binary.left()),
        ] {
            let Some(result) = absent_comparison(checker, binary.operator_token().kind(), other)
            else {
                continue;
            };
            if truth != result.absent {
                return Some(tsrs_ast::skip_parentheses(value));
            }
        }
    }
    truth.then_some(test)
}

/// Only the incoming condition of this immutable binding's read is evidence.
fn after_presence_test(checker: &mut Checker, read: P<Node>) -> bool {
    let Some(value) = read
        .flow_node()
        .and_then(|flow| defined_operand(checker, flow))
    else {
        return false;
    };
    value.kind() == Kind::Identifier
        && checker
            .get_symbol_at_location_exported(read)
            .is_some_and(|symbol| checker.get_symbol_at_location_exported(value) == Some(symbol))
}

/// The checked strict `typeof` match that establishes a scalar iteration
/// binding is present. Only an actual written string equal to the scalar's
/// present spelling qualifies; another binding or a type-only narrowing does not.
fn typeof_present_condition(
    checker: &mut Checker,
    flow: P<FlowNode>,
    symbol: P<tsrs_ast::Symbol>,
    spelling: &str,
) -> bool {
    let Some((test, truth)) = condition_value(flow) else {
        return false;
    };
    let test = tsrs_ast::skip_parentheses(test);
    if test.kind() != Kind::BinaryExpression {
        return false;
    }
    let binary = test.as_binary_expression();
    let Some(BinaryObservation::Strict { unequal }) =
        binary_observation(binary.operator_token().kind())
    else {
        return false;
    };
    // The matching edge is the strict comparison's equal branch. `unequal`
    // names the opposite branch, so an edge on it cannot establish presence.
    let branch = if truth {
        FlowFlags::TrueCondition
    } else {
        FlowFlags::FalseCondition
    };
    if branch.intersects(unequal) {
        return false;
    }
    [
        (binary.left(), binary.right()),
        (binary.right(), binary.left()),
    ]
    .into_iter()
    .any(|(value, literal)| {
        let value = tsrs_ast::skip_parentheses(value);
        value.kind() == Kind::TypeOfExpression
            && typeof_operand_is(value, checker, symbol)
            && written_string_equals(checker, tsrs_ast::skip_parentheses(literal), spelling)
    })
}

fn undefined_present_condition(
    checker: &mut Checker,
    flow: P<FlowNode>,
    symbol: P<tsrs_ast::Symbol>,
) -> bool {
    defined_operand(checker, flow).is_some_and(|value| {
        value.kind() == Kind::Identifier
            && super::registration::use_symbol(checker, value) == Some(symbol)
    })
}

fn typeof_operand_is(
    expression: P<Node>,
    checker: &mut Checker,
    symbol: P<tsrs_ast::Symbol>,
) -> bool {
    let operand = tsrs_ast::skip_parentheses(expression.as_type_of_expression().expression());
    operand.kind() == Kind::Identifier
        && super::registration::use_symbol(checker, operand) == Some(symbol)
}

fn written_string_equals(checker: &mut Checker, node: P<Node>, expected: &str) -> bool {
    matches!(
        super::held_literal::written_literal(checker, node),
        Some(super::variants::TagLiteral::String(units))
            if units.iter().copied().eq(expected.encode_utf16())
    )
}

fn collect_symbol_reads(
    checker: &mut Checker,
    node: P<Node>,
    symbol: P<tsrs_ast::Symbol>,
    reads: &mut Vec<P<Node>>,
) -> bool {
    if node.kind() == Kind::Identifier {
        if super::registration::use_symbol(checker, node) == Some(symbol) {
            reads.push(node);
        }
        return true;
    }
    let mut complete = true;
    node.for_each_child(&mut |child| {
        complete &= collect_symbol_reads(checker, child, symbol, reads);
        !complete
    });
    complete
}

struct PresentProof<'a, 'b> {
    symbol: P<tsrs_ast::Symbol>,
    spelling: &'a str,
    owner: Option<P<Node>>,
    authority: &'b super::registration::FlowAuthority<'a>,
}

impl PresentProof<'_, '_> {
    fn read(&self, checker: &mut Checker, read: P<Node>) -> bool {
        let mut remaining = 64;
        let mut active = HashSet::default();
        self.read_within(checker, read, &mut remaining, &mut active)
    }

    fn read_within(
        &self,
        checker: &mut Checker,
        read: P<Node>,
        remaining: &mut usize,
        active: &mut HashSet<P<Node>>,
    ) -> bool {
        if *remaining == 0 || !active.insert(read) {
            return false;
        }
        *remaining -= 1;
        let dominated = self.dominated(checker, read, remaining, active);
        active.remove(&read);
        dominated
    }

    fn dominated(
        &self,
        checker: &mut Checker,
        read: P<Node>,
        remaining: &mut usize,
        active: &mut HashSet<P<Node>>,
    ) -> bool {
        if read.kind() != Kind::Identifier
            || super::registration::use_symbol(checker, read) != Some(self.symbol)
            || value_flow::running_code(read) != self.owner
        {
            return false;
        }
        let Some(flow) = read.flow_node() else {
            return false;
        };
        let spelling = self.spelling;
        super::registration::preceding_protected_condition(
            checker,
            flow,
            self.symbol,
            self.authority,
            |checker, flow| {
                typeof_present_condition(checker, flow, self.symbol, spelling)
                    || undefined_present_condition(checker, flow, self.symbol)
            },
            |checker, expression| {
                let mut reads = Vec::new();
                if !collect_symbol_reads(checker, expression, self.symbol, &mut reads)
                    || reads.is_empty()
                {
                    return false;
                }
                reads
                    .into_iter()
                    .all(|read| self.read_within(checker, read, &mut *remaining, &mut *active))
            },
        )
        .is_some()
    }
}

/// Exact single-argument observation through the authenticated host log
/// operation. A project lookalike, optional/indirect call or spread does
/// not inherit this capability.
fn observed_log_argument(
    checker: &mut Checker,
    value: P<Node>,
    host: &host_registry::HostRegistry,
) -> bool {
    let value = crate::wrappers::outer(value, crate::wrappers::PARENTHESES);
    value.parent().is_some_and(|consumer| {
        registration::early_log_call(checker, host, consumer).is_some()
            && consumer.arguments() == [value]
    })
}

fn observes_optional_value(
    checker: &mut Checker,
    read: P<Node>,
    log_host: Option<&host_registry::HostRegistry>,
) -> bool {
    let used = crate::wrappers::outer(read, crate::wrappers::PARENTHESES);
    let Some(parent) = used.parent() else {
        return false;
    };
    if observes_only(checker, used, parent) {
        return true;
    }
    // The declared type need not include the result produced at a hole. Keep
    // the result of typeof or a fallback in an observation too.
    if parent.kind() == Kind::TypeOfExpression
        || (tsrs_ast::is_nullish_coalesce(parent) && parent.as_binary_expression().left() == used)
    {
        let result = crate::wrappers::outer(parent, crate::wrappers::PARENTHESES);
        return result.parent().is_some_and(|consumer| {
            observes_only(checker, result, consumer)
                // Only the type name may leave the observation, and only for a
                // known log sink. A fallback can still carry the value.
                || (parent.kind() == Kind::TypeOfExpression
                    && log_host.is_some_and(|host| observed_log_argument(checker, result, host)))
        });
    }
    false
}

/// Each expression in a closed test of one binding must be a read of that
/// binding, a literal value or a transparent or non-coercing operation on them.
/// A literal *type* alone cannot authenticate a value used to exclude a case.
pub(super) fn literal_test_input(
    checker: &mut Checker,
    node: P<Node>,
    binding: P<tsrs_ast::Symbol>,
) -> bool {
    if tsrs_ast::is_identifier(node) {
        return checker.get_symbol_at_location_exported(node) == Some(binding);
    }
    if tsrs_ast::is_binary_expression(node) {
        return matches!(
            binary_observation(node.as_binary_expression().operator_token().kind()),
            Some(BinaryObservation::Strict { .. })
        );
    }
    tsrs_ast::is_parenthesized_expression(node)
        || super::held_literal::written_literal(checker, node).is_some()
}
