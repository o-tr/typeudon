use super::registration::SymbolAt;
use super::*;
use crate::files::GlobalPosition as _;

/// A read of a variable or property declared as a union of primitive kinds (`number | string`)
/// that the checker narrowed to fewer kinds at that read: the narrowed type, by the span of the
/// read. Why recorded here: the typed IR carries no types of its own, so the lowering needs the
/// checker's answer at each read to unbox a mixed value to the kind the program uses it as.
pub fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
    source: &str,
    checked: &mut CheckedSource,
) {
    record_store(checker, node, source, checked);
    // Why apart: see `element_read`.
    if node.kind() == Kind::ElementAccessExpression {
        element_read(checker, node, udon_int, source, checked);
        return;
    }
    // Why the shorthand through its own lookup: `{ source }` names the variable, and the generic
    // lookup of that identifier gives the property it creates.
    let symbol = match node.kind() {
        Kind::Identifier => super::registration::use_symbol(checker, node),
        Kind::PropertyAccessExpression => super::called_body::declared_symbol(checker, node),
        _ => None,
    };
    let Some(symbol) = symbol else {
        return;
    };
    if !symbol.declarations().iter().any(|declaration| {
        matches!(
            declaration.kind(),
            Kind::VariableDeclaration
                | Kind::BindingElement
                | Kind::Parameter
                | Kind::PropertyDeclaration
                | Kind::PropertySignature
                | Kind::GetAccessor
        )
    }) {
        return;
    }
    let declared = crate::check::element_types::symbol_type(checker, symbol);
    // Why not the flags alone: `boolean` and an enum are unions that say more of themselves.
    if !declared.flags().intersects(TypeFlags::Union) {
        return;
    }
    // Why of every narrowed read, an object among them: the walk takes a read with no
    // reference for one that no store before it narrowed. Why not a getter: its reference
    // says the call answers as it was tested.
    if checker.type_at(node) != declared
        && symbol
            .declarations()
            .iter()
            .all(|declaration| declaration.kind() != Kind::GetAccessor)
        && let Some(span) = read_span(node, source)
    {
        checked
            .read_references
            .insert(span, reference(checker, node, &checked.reference_numbers));
    }
    // Why literals too: a function lowered apart starts with none of the tests and assignments
    // around it, which the checker narrows its reads by.
    if checker.type_at(node) != declared
        && super::function_timing::capture(checker, node, checked).is_some()
        && let Some(span) = read_span(node, source)
    {
        checked.captured_narrowed_reads.insert(span);
    }
    let Ok(ValueType {
        payload: Some(PayloadKind::Mixed(_)),
        ..
    }) = value_type(declared, udon_int)
    else {
        return;
    };
    // Why the whole value where the read is tested: the checker keeps a narrowing of a field
    // across a call that assigns it, so the tag the test reads must be the one the value holds
    // now and not the kind the checker believes; a test dispatches on the tag by itself.
    if is_tested(node) {
        // Why recorded: a test tells what the value holds now only as far as the type it
        // starts from, which may be narrowed by an earlier test that no longer holds.
        if let Ok(before) = value_type(checker.type_at(node), udon_int)
            && let Some(span) = read_span(node, source)
        {
            checked.tested_types.insert(span, before);
            checked
                .read_references
                .insert(span, reference(checker, node, &checked.reference_numbers));
        }
        return;
    }
    // Why not a getter that may be absent: a stale read of one is not taken back as the union,
    // so recording it would refuse the reads that take any kind.
    if symbol
        .declarations()
        .iter()
        .any(|declaration| declaration.kind() == Kind::GetAccessor)
        && matches!(value_type(declared, udon_int), Ok(declared) if declared.nullable())
    {
        return;
    }
    let narrowed = checker.type_at(node);
    if narrowed == declared {
        return;
    }
    let Ok(narrowed) = value_type(narrowed, udon_int) else {
        return;
    };
    if let Some(span) = read_span(node, source) {
        checked.mixed_reads.insert(span, narrowed);
        checked
            .read_references
            .insert(span, reference(checker, node, &checked.reference_numbers));
    }
}

/// Whether `typeof` or a strict comparison reads `node`.
fn is_tested(node: P<Node>) -> bool {
    node.parent().is_some_and(|parent| match parent.kind() {
        Kind::TypeOfExpression => true,
        Kind::BinaryExpression => matches!(
            parent.as_binary_expression().operator_token().kind(),
            Kind::EqualsEqualsEqualsToken | Kind::ExclamationEqualsEqualsToken
        ),
        _ => false,
    })
}

/// Records the type a test of an element of a union starts from, as for a tested variable.
fn tested_element(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
    source: &str,
    checked: &mut CheckedSource,
) {
    if is_tested(node)
        && let Ok(before) = value_type(checker.type_at(node), udon_int)
        && matches!(
            before.payload,
            Some(PayloadKind::Mixed(_) | PayloadKind::Scalar(_))
        )
        && let Some(span) = read_span(node, source)
    {
        checked.tested_types.entry(span).or_insert(before);
        checked
            .read_references
            .insert(span, reference(checker, node, &checked.reference_numbers));
    }
}

/// Records `cells[0]` where the checker narrowed it. The checker keeps the kind a test or an
/// assignment narrowed it to across a write through another reference to the array, so this is
/// not taken as the type of the read where the program may put another kind there.
fn element_read(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
    source: &str,
    checked: &mut CheckedSource,
) {
    let access = node.as_element_access_expression();
    let key = access.argument_expression();
    tested_element(checker, node, udon_int, source, checked);
    if !matches!(key.kind(), Kind::NumericLiteral | Kind::StringLiteral) {
        return;
    }
    let object = checker.type_at(access.expression());
    // A tuple position or a property spelled as an element; an array has neither.
    let property = checker.get_property_of_type_exported(object, key.text());
    let mixed = |ty| match value_type(ty, udon_int) {
        Ok(ValueType {
            payload: Some(PayloadKind::Mixed(kinds)),
            ..
        }) => Some(kinds),
        _ => None,
    };
    let element = (key.kind() == Kind::NumericLiteral)
        .then(|| checker.get_index_type_of_type(object, checker.number_type))
        .flatten()
        .and_then(mixed);
    // Why the property after the index: the elements of a tuple together may be of no union.
    let declared = element.or_else(|| {
        let ty = crate::check::element_types::symbol_type(checker, property?);
        mixed(ty)
    });
    let Some(declared) = declared else {
        return;
    };
    let Ok(narrowed) = value_type(checker.type_at(node), udon_int) else {
        return;
    };
    let fewer = match narrowed.payload {
        Some(PayloadKind::Scalar(kind)) => declared.contains(kind),
        Some(PayloadKind::Mixed(kinds)) => kinds != declared && kinds.is_subset_of(declared),
        _ => false,
    };
    if fewer
        && !narrowed.nullable()
        && let Some(span) = read_span(node, source)
    {
        checked.element_reads.insert(span, narrowed);
        // Why for an array element too: without one the walk cannot tell a store of the array
        // or of what holds it from one the checker follows.
        checked
            .read_references
            .insert(span, reference(checker, node, &checked.reference_numbers));
    }
}

pub fn read_span(node: P<Node>, source: &str) -> Option<InstanceSpan> {
    let span = span(node, source)?;
    Some(InstanceSpan::authored(span.start, span.end))
}

/// Why the span of the whole access: a property is read as `a.b`, and the node here is the
/// access or the name alone.
pub fn span(node: P<Node>, source: &str) -> Option<SourceSpan> {
    Some(SourceSpan {
        start: super::views::offset(node, source).ok()?,
        end: node.global_end()?,
    })
}

/// The access `read` is the name or the whole of.
fn whole_access(read: P<Node>) -> P<Node> {
    match read.parent() {
        Some(parent)
            if parent.kind() == Kind::PropertyAccessExpression
                && parent.as_property_access_expression().name() == read =>
        {
            parent
        }
        _ => read,
    }
}

/// The names the checker matches two accesses by, as one number. Why it is not the place:
/// `(a as Box).v` and `a.v` name one place, and a test of one narrows nothing of the other. Why
/// the function too: the checker carries no narrowing of a field into or out of one, and a
/// callback lowered in place stands in the same lowered function.
pub fn reference(checker: &mut Checker, read: P<Node>, references: &References) -> u64 {
    let path = access_path(checker, whole_access(read));
    references.number(read, path)
}

/// `reference` of the property `name` of `object`, read by a destructuring pattern.
pub(super) fn property_reference(
    checker: &mut Checker,
    object: P<Node>,
    name: P<tsrs_ast::Symbol>,
    references: &References,
) -> u64 {
    let mut path = access_path(checker, object);
    let this = tsrs_ast::skip_parentheses(object).kind() == Kind::ThisKeyword;
    path.steps.push((name, this));
    references.number(object, path)
}

/// Records, by the span of an assignment, update or `delete` (of the target itself in an array pattern),
/// the reference of its target: the checker
/// follows the store for the reads of that reference. Why none for a property reached through an
/// element: it may name another element at each place it is written. An element itself is told
/// apart by its indices where the store is walked.
fn record_store(checker: &mut Checker, node: P<Node>, source: &str, checked: &mut CheckedSource) {
    if node.kind() == Kind::BinaryExpression
        && let binary = node.as_binary_expression()
        && binary.operator_token().kind() == Kind::EqualsToken
        && binary.left().kind() == Kind::ArrayLiteralExpression
    {
        binary.left().for_each_child(&mut |target| {
            record_target(checker, target, target, source, checked);
            false
        });
        return;
    }
    let target = match node.kind() {
        Kind::BinaryExpression
            if tsrs_ast::is_assignment_operator(
                node.as_binary_expression().operator_token().kind(),
            ) =>
        {
            node.as_binary_expression().left()
        }
        Kind::PrefixUnaryExpression
            if matches!(
                node.as_prefix_unary_expression().operator(),
                Kind::PlusPlusToken | Kind::MinusMinusToken
            ) =>
        {
            node.as_prefix_unary_expression().operand()
        }
        Kind::PostfixUnaryExpression => node.as_postfix_unary_expression().operand(),
        // The checker narrows the property to `undefined`, as after that assignment. Why not a
        // parenthesized operand: it narrows nothing by `delete (o.v)`.
        Kind::DeleteExpression => match node.expression() {
            Some(operand) if operand.kind() == Kind::PropertyAccessExpression => operand,
            _ => return,
        },
        _ => return,
    };
    record_target(checker, node, target, source, checked);
}

fn record_target(
    checker: &mut Checker,
    node: P<Node>,
    target: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
) {
    let path = access_path(checker, target);
    // Why an element store too: its reference names the reads the checker narrows by it. Why
    // not one spelled with a string: that names a field, which every spelling of it reads.
    let element = target.kind() == Kind::ElementAccessExpression
        && target
            .as_element_access_expression()
            .argument_expression()
            .kind()
            != Kind::StringLiteral;
    if (element || !path.indexed)
        && !path.steps.is_empty()
        && let Some(span) = read_span(node, source)
    {
        let reference = checked.reference_numbers.number(node, path);
        checked.store_references.insert(span, reference);
        if node.kind() == Kind::BinaryExpression
            && tsrs_ast::is_logical_or_coalescing_assignment_operator(
                node.as_binary_expression().operator_token().kind(),
            )
            && let Some(domain) = super::literal_reads::evaluated_target_domain(checker, target)
        {
            checked.tests.insert(span, domain);
        }
    }
}

/// The number of each reference asked about, by its names and the function it stands in. Why not a
/// hash of the two: two references with one hash would take each other's narrowings. Why one table
/// for every registration of a program: the facts of a second one, registered for a class or a copy
/// of a loop body, are merged into those of the first, and a reference is the same one there.
#[derive(Clone, Default)]
pub struct References(Rc<std::cell::RefCell<Numbers>>);
type Numbers = HashMap<(Vec<Step>, P<Node>), u64>;

impl References {
    fn number(&self, node: P<Node>, path: Path) -> u64 {
        // Why one count for every program: facts may be merged from a program of another text, and
        // a number must not mean another reference there.
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let mut scope = node;
        while let Some(parent) = scope.parent() {
            scope = parent;
            if tsrs_ast::is_function_like_or_class_static_block_declaration(scope) {
                break;
            }
        }
        *self
            .0
            .borrow_mut()
            .entry((path.steps, scope))
            .or_insert_with(|| NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

/// One name of an access, and whether it is reached through `this`.
type Step = (P<tsrs_ast::Symbol>, bool);

/// The names of `a.b.c`, root first, and whether an element access is on the way.
#[derive(Default)]
struct Path {
    steps: Vec<Step>,
    indexed: bool,
}

fn access_path(checker: &mut Checker, access: P<Node>) -> Path {
    let access = tsrs_ast::skip_parentheses(access);
    match access.kind() {
        Kind::PropertyAccessExpression => {
            let property = access.as_property_access_expression();
            let object = property.expression();
            let mut path = access_path(checker, object);
            let this = object.kind() == Kind::ThisKeyword;
            path.steps.extend(
                checker
                    .symbol_at(property.name())
                    .map(|symbol| (symbol, this)),
            );
            path
        }
        Kind::ElementAccessExpression => {
            let element = access.as_element_access_expression();
            let mut path = access_path(checker, element.expression());
            let key = element.argument_expression();
            // A tuple position named by its number is one place, as a property is.
            if key.kind() == Kind::NumericLiteral {
                let object = checker.type_at(element.expression());
                if let Some(position) = checker.get_property_of_type_exported(object, key.text()) {
                    path.steps.push((position, false));
                    return path;
                }
            }
            path.indexed = true;
            if key.kind() == Kind::StringLiteral {
                let this = element.expression().kind() == Kind::ThisKeyword;
                path.steps
                    .extend(checker.symbol_at(key).map(|symbol| (symbol, this)));
            }
            path
        }
        // Why not `symbol_at`: a shorthand name names the variable, not the property.
        Kind::Identifier => Path {
            steps: super::registration::use_symbol(checker, access)
                .into_iter()
                .map(|symbol| (symbol, false))
                .collect(),
            indexed: false,
        },
        _ => Path::default(),
    }
}
