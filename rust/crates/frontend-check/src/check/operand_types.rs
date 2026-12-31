use super::*;
use crate::files::GlobalPosition as _;

/// Records the type of every expression on the way from the node up to its statement and of
/// every operand beside them. Why this is not asked for when the normalization needs it: it runs
/// after the check, and an expression it makes up has no type to ask for; an operand that is read
/// into a constant stands where the source wrote it, so its type is the checker's for that span.
#[allow(clippy::too_many_arguments)]
pub fn record_operands(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
    array_targets: arrays::Targets,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
    source: &str,
    checked: &mut CheckedSource,
) {
    record_operands_with_frontier(
        checker,
        node,
        udon_int,
        array_targets,
        source_shapes,
        records,
        source,
        checked,
        None,
        None,
    );
}

/// An exact structural frontier, scoped to one ordered sequence registration.
/// The two walks record different facts but reuse the same ancestor walker.
#[derive(Default)]
pub struct OrderedOperandFrontier {
    pub operands: HashSet<P<Node>>,
    pub targets: HashSet<P<Node>>,
}

/// Visit each complete ancestor once when a frontier is supplied. A visitor
/// that stops at an unsupported boundary has not recorded that node, so the
/// frontier does not mark it. Existing callers may omit the frontier.
pub fn ordered_ancestors(
    node: P<Node>,
    mut frontier: Option<&mut HashSet<P<Node>>>,
    mut visit: impl FnMut(P<Node>) -> bool,
) {
    let mut below = node;
    while let Some(above) = below.parent() {
        if frontier.as_ref().is_some_and(|seen| seen.contains(&above)) || !visit(above) {
            return;
        }
        if let Some(seen) = frontier.as_deref_mut() {
            seen.insert(above);
        }
        below = above;
    }
}

#[allow(clippy::too_many_arguments)]
pub fn record_operands_with_frontier(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
    array_targets: arrays::Targets,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
    source: &str,
    checked: &mut CheckedSource,
    closed_records: Option<&HashMap<P<Node>, ShapeId>>,
    frontier: Option<&mut HashSet<P<Node>>>,
) {
    ordered_ancestors(node, frontier, |above| {
        if !matches!(
            above.kind(),
            Kind::BinaryExpression
                | Kind::PropertyAccessExpression
                | Kind::ElementAccessExpression
                | Kind::CallExpression
                | Kind::NewExpression
                | Kind::ParenthesizedExpression
                | Kind::AsExpression
                | Kind::SatisfiesExpression
                | Kind::TypeAssertionExpression
                | Kind::NonNullExpression
                | Kind::AwaitExpression
                | Kind::PrefixUnaryExpression
                | Kind::PostfixUnaryExpression
                | Kind::ConditionalExpression
                | Kind::ArrayLiteralExpression
                | Kind::TemplateExpression
                | Kind::TemplateSpan
                | Kind::SpreadElement
                | Kind::ObjectLiteralExpression
                | Kind::PropertyAssignment
        ) {
            return false;
        }
        let mut operands = vec![above];
        // The value a method is read from is typed too: the normalization asks whether it is a
        // project object before it moves the read of the method behind the arguments.
        if above.kind() == Kind::CallExpression
            && let Some(callee) = above.expression()
            && callee.kind() == Kind::PropertyAccessExpression
            && let Some(receiver) = callee.expression()
        {
            operands.push(receiver);
        }
        above.for_each_child(&mut |child| {
            operands.push(child);
            false
        });
        // A template span or a spread beside the path holds the operand that is read, not itself.
        let spread_values: Vec<_> = operands
            .iter()
            .filter(|operand| matches!(operand.kind(), Kind::TemplateSpan | Kind::SpreadElement))
            .filter_map(|operand| operand.expression())
            .collect();
        operands.extend(spread_values);
        // A property of an object literal beside the path holds the value that is read.
        let property_values: Vec<_> = operands
            .iter()
            .filter(|operand| operand.kind() == Kind::PropertyAssignment)
            .filter_map(|operand| operand.initializer())
            .collect();
        operands.extend(property_values);
        for operand in operands {
            let (Some(start), Some(end)) = (operand.global_pos(), operand.global_end()) else {
                continue;
            };
            let ty = crate::check::element_types::type_at(checker, operand);
            // Why the view beside the type: an operand that reads a proven parameter is
            // spilled as its class, although its written type has no carrier.
            let ty = closed_records
                .and_then(|facts| facts.get(&operand).copied())
                .map(ValueType::object)
                .or_else(|| records.array_like_expression(checker, operand))
                .map_or_else(
                    || {
                        stored_type(
                            checker,
                            ty,
                            Position::Signature,
                            udon_int,
                            array_targets,
                            source_shapes,
                            records,
                        )
                    },
                    Ok,
                );
            if let Ok(ty) = ty {
                checked.erased.spilled_operands.insert(
                    SourceSpan {
                        start: tsrs_scanner::skip_trivia(source, start),
                        end,
                    },
                    ty,
                );
            }
        }
        true
    });
}
