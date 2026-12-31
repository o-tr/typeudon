//! A numeric-index object (`Record<number, V>`) is stored as a `Map<number, V>`. The checker
//! answers `V | undefined` for a read of it (`Checker::absent_number_index`), so what is left is
//! to record the object literals and element accesses that are map operations, and to refuse the
//! uses a map cannot answer as the object would: the members and enumeration order of an object,
//! and a value of another representation flowing into or out of it.
use super::*;
use crate::wrappers;

const ONLY_ELEMENTS: &str = "an object with only a number index signature is stored as a map: use it by element (`table[key]`, `key in table`, `delete table[key]`); its enumeration order, its members and its use as another type are unsupported";

pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    records: &records::Records,
    source: &str,
    checked: &mut CheckedSource,
    error: &mut Option<anyhow::Error>,
) {
    let fail = |error: &mut Option<anyhow::Error>, message: &str| {
        error.get_or_insert_with(|| typeudon_hir::Unsupported::reject(message.to_owned()));
    };
    match node.kind() {
        Kind::ElementAccessExpression => {
            let Some(receiver) = node.expression() else {
                return;
            };
            let Some(kind) = table(checker, records, receiver) else {
                return;
            };
            let key = node.as_element_access_expression().argument_expression();
            let key = crate::check::element_types::type_at(checker, key);
            if !numeric(key) || super::registration::in_optional_chain(node) {
                return fail(
                    error,
                    "a numeric-index object is indexed by a number, without `?.`",
                );
            }
            // Why a plain assignment statement only: its value is used by nothing.
            if super::value_flow::write_of(node).is_some_and(|write| {
                !write.deletes
                    && (write.reads
                        || !write.is_direct()
                        || write
                            .node
                            .parent()
                            .is_none_or(|used| used.kind() != Kind::ExpressionStatement))
            }) {
                return fail(
                    error,
                    "a numeric-index object is written only by the statement `table[key] = value;`",
                );
            }
            if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
                checked.host_calls.table_elements.insert(site, kind);
            }
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            if binary.operator_token().kind() == Kind::InKeyword
                && let Some(kind) = table(checker, records, binary.right())
            {
                let key = crate::check::element_types::type_at(checker, binary.left());
                if !numeric(key) {
                    return fail(error, "`in` of a numeric-index object takes a number");
                }
                if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
                    checked.host_calls.table_in.insert(site, kind);
                }
            }
        }
        _ => {}
    }
    if !is_value(node) {
        return;
    }
    let own = crate::check::element_types::type_at(checker, node);
    let present = checker.get_non_nullable_type(own);
    let own_table = records.table_type(checker, present);
    let context = checker.get_contextual_type_exported(node, ContextFlags::None);
    let context_table = context.and_then(|context| {
        let context = checker.get_non_nullable_type(context);
        records.table_type(checker, context)
    });
    if node.kind() == Kind::ObjectLiteralExpression
        && let Some(kind) = context_table
    {
        for &property in node.properties() {
            let numeric_name = property.kind() == Kind::PropertyAssignment
                && property.name().is_some_and(|name| match name.kind() {
                    Kind::NumericLiteral => true,
                    Kind::ComputedPropertyName => name.expression().is_some_and(|key| {
                        numeric(crate::check::element_types::type_at(checker, key))
                    }),
                    _ => false,
                });
            if !numeric_name {
                return fail(
                    error,
                    "a numeric-index object literal has only number-keyed `key: value` members",
                );
            }
        }
        if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
            checked.host_calls.table_literals.insert(site, kind);
        }
        return;
    }
    if let Some(kind) = own_table {
        if consumes_table_as_object(
            checker,
            records,
            node,
            kind,
            context.is_some() && context_table != Some(kind),
        ) {
            fail(error, ONLY_ELEMENTS);
        }
    } else if context_table.is_some() && !composite(node) {
        let absent = nullability::is_nullish(own) || own.flags().intersects(TypeFlags::Never);
        if !absent {
            fail(
                error,
                "only a numeric-index object or an object literal is a value of a numeric-index type: arrays, records and classes are stored differently",
            );
        }
    }
}

/// The map kind of `expression` when it is a numeric-index object, possibly absent.
fn table(
    checker: &mut Checker,
    records: &records::Records,
    expression: P<Node>,
) -> Option<crate::hir::MapType> {
    let ty = crate::check::element_types::type_at(checker, expression);
    let present = checker.get_non_nullable_type(ty);
    records.table_type(checker, present)
}

fn numeric(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::NumberLike)
        || ty.flags() == TypeFlags::Union && ty.types().iter().all(|ty| numeric(*ty))
}

/// The expressions whose value may be an object that some other code holds.
fn is_value(node: P<Node>) -> bool {
    match node.kind() {
        Kind::Identifier => {
            tsrs_ast::is_in_expression_context(node) && !tsrs_ast::is_declaration_name(node)
        }
        Kind::PropertyAccessExpression
        | Kind::ElementAccessExpression
        | Kind::CallExpression
        | Kind::NewExpression
        | Kind::ObjectLiteralExpression
        | Kind::ArrayLiteralExpression
        | Kind::AsExpression
        | Kind::TypeAssertionExpression
        | Kind::ConditionalExpression => true,
        _ => false,
    }
}

/// An expression whose operands are checked themselves.
fn composite(node: P<Node>) -> bool {
    node.kind() == Kind::ConditionalExpression
}

/// A held table's typed wrappers do not change its representation.
fn consumes_table_as_object(
    checker: &mut Checker,
    records: &records::Records,
    node: P<Node>,
    kind: crate::hir::MapType,
    context_mismatch: bool,
) -> bool {
    // A typed wrapper holds the same value. Its context can describe the operand
    // without saying how the enclosing use sees the value. Keep the operand's
    // context check and ask about the actual consumer too. Do not look through a
    // cast that can change its declared carrier.
    let outer = wrappers::outer(node, wrappers::TYPED);
    let widened = outer
        .parent()
        .filter(|parent| {
            matches!(
                parent.kind(),
                Kind::AsExpression | Kind::TypeAssertionExpression
            )
        })
        .is_some_and(|parent| {
            let asserted = crate::check::element_types::type_at(checker, parent);
            let asserted = checker.get_non_nullable_type(asserted);
            records.table_type(checker, asserted) != Some(kind)
        });
    if widened || consumes_object(outer) || context_mismatch {
        return true;
    }
    outer != node
        && checker
            .get_contextual_type_exported(outer, ContextFlags::None)
            .is_some_and(|context| {
                let present = checker.get_non_nullable_type(context);
                records.table_type(checker, present) != Some(kind)
            })
}

/// Whether this use observes the object's members, enumeration or coercion.
fn consumes_object(node: P<Node>) -> bool {
    use super::value_flow::Sink;
    if matches!(
        super::value_flow::sink(node),
        Sink::Member(_) | Sink::Spread(_) | Sink::ObjectSpread(_)
    ) {
        return true;
    }
    let Some(parent) = node.parent() else {
        return false;
    };
    // These observations are not value holders. In particular, the shared sink
    // calls a primitive conversion or a for-in use unused.
    match parent.kind() {
        Kind::TemplateSpan | Kind::ShorthandPropertyAssignment | Kind::ForInStatement => true,
        Kind::BinaryExpression => matches!(
            parent.as_binary_expression().operator_token().kind(),
            Kind::InstanceOfKeyword | Kind::PlusToken | Kind::PlusEqualsToken
        ),
        _ => false,
    }
}
