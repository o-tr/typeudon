use super::*;
use crate::files::GlobalPosition as _;

/// Records the expressions of every function the checker has a type predicate for. Why the
/// inferred ones too: TypeScript infers one from the types of a test as they are narrowed, so it
/// holds only as far as what the test compares with does, which `stale_narrowings` answers.
pub(super) fn collect_values(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) {
    for &node in nodes {
        if !tsrs_ast::is_function_like(node) || node.body().is_none() {
            continue;
        }
        let signature = checker.get_signature_from_declaration_exported(node);
        if checker
            .get_type_predicate_of_signature_exported(signature)
            .is_none()
        {
            continue;
        }
        let mut pending = vec![node];
        while let Some(part) = pending.pop() {
            if tsrs_ast::is_expression_node(part)
                && let Some(start) = part.global_pos()
                && let Some(end) = part.global_end()
            {
                checked.predicate_values.insert(InstanceSpan::authored(
                    tsrs_scanner::skip_trivia(source, start),
                    end,
                ));
            }
            part.for_each_child(&mut |child| {
                pending.push(child);
                false
            });
        }
    }
}

/// Refuses a written `value is T` or `asserts value` that nothing establishes. TypeScript trusts
/// what is written and never looks at the body, so require independent evidence from the
/// body: true means `T` and false means not `T`.
pub(super) fn refuse_unproven(checker: &mut Checker, node: P<Node>) -> Result<()> {
    if node.kind() != Kind::TypePredicate {
        return Ok(());
    }
    let predicate = node.as_type_predicate_node();
    // Before the body test: a `void` function satisfies an `asserts` signature of a function type,
    // an interface or an abstract method, so no check where such a type is given proves it.
    if predicate.asserts_modifier.is_some() {
        typeudon_hir::bail_unsupported!(
            "`asserts` signatures are unsupported because nothing checks that the function throws otherwise; return a boolean and test it where the value is used (`if (!check(value)) {{ throw ... }}`)"
        );
    }
    // An `x is T` in a function type or a method signature has no body to prove it. A function
    // that has the type has to write or infer the same predicate, which is checked here, and
    // tsrs patch 0019 keeps it from being given a type whose predicate names other values.
    let Some(function) = node.parent() else {
        return Ok(());
    };
    if !matches!(
        function.kind(),
        Kind::FunctionDeclaration
            | Kind::FunctionExpression
            | Kind::ArrowFunction
            | Kind::MethodDeclaration
    ) || function.body().is_none()
    {
        return Ok(());
    }
    let proved = body_proves_written(checker, function).is_some();
    typeudon_hir::ensure_supported!(
        proved,
        "nothing proves this type predicate: TypeScript does not check the body against it; write a body from which TypeScript infers it (a single `return` of a `typeof`, `instanceof`, `!== null` or discriminant test), or leave the return type unwritten so that TypeScript infers it, or return a plain boolean and test the value where it is used"
    );
    Ok(())
}

/// The checker infers the predicate or proves the partition at every return.
/// The parameter position also authenticates the slot of the selected signature.
pub(super) fn body_proves_written(checker: &mut Checker, function: P<Node>) -> Option<usize> {
    let node = function.type_node()?;
    if function.body().is_none() || node.kind() != Kind::TypePredicate {
        return None;
    }
    let predicate = node.as_type_predicate_node();
    if predicate.asserts_modifier.is_some() {
        return None;
    }
    let signature = checker.get_signature_from_declaration_exported(function);
    let written = checker.get_type_predicate_of_signature_exported(signature)?;
    let position = written.parameter_index()?;
    let target = written.type_()?;
    if let Some(inferred) = checker.get_type_predicate_from_body_exported(function) {
        let found = inferred.type_()?;
        // Inference indexes declaration parameters, which can include an explicit
        // this parameter. A call signature indexes only actual arguments.
        let tested = function
            .parameters()
            .get(inferred.parameter_index()?)?
            .symbol()?;
        return (signature.parameters().get(position) == Some(&tested)
            && checker.is_type_assignable_to_exported(found, target)
            && checker.is_type_assignable_to_exported(target, found))
        .then_some(position);
    }
    literal_partition(checker, function, signature, position, target)
}

/// Check every completion against the same partition. Like tsrs's single-expression
/// inference, start the negative query *inside* the positive type. A default branch
/// can still have type string from the full domain even when it excludes every member.
fn literal_partition(
    checker: &mut Checker,
    function: P<Node>,
    signature: P<tsrs_checker::Signature>,
    position: usize,
    target: P<Type>,
) -> Option<usize> {
    if !target.is_union()
        || !target
            .types()
            .iter()
            .all(|part| part.flags() == TypeFlags::StringLiteral)
        || tsrs_ast::get_function_flags(Some(function)) != tsrs_ast::FunctionFlags::Normal
        || signature.this_parameter().is_some()
        || signature.has_rest_parameter()
        || function
            .parameters()
            .iter()
            .any(|p| p.initializer().is_some() || !p.name().is_some_and(tsrs_ast::is_identifier))
        || checker.function_has_implicit_return(function)
    {
        return None;
    }
    let parameter = *function.parameters().get(position)?;
    let reference = parameter.name()?;
    let symbol = parameter.symbol()?;
    let input = checker.get_type_of_symbol_exported(symbol);
    if input.flags() != TypeFlags::String || signature.parameters().get(position) != Some(&symbol) {
        return None;
    }

    let mut pending = vec![function.body()?];
    let mut positive = false;
    let mut negative = false;
    while let Some(node) = pending.pop() {
        // The flow question concerns the original argument. No intervening
        // assignment, conversion, call, shadow binding or overriding completion
        // may change what a narrowed type at a return says about that argument.
        if tsrs_ast::is_expression_node(node) {
            if !tested::literal_test_input(checker, node, symbol) {
                return None;
            }
        } else if tsrs_ast::is_declaration(node)
            || tsrs_ast::is_iteration_statement(node, false)
            || tsrs_ast::is_try_statement(node)
            || tsrs_ast::is_throw_statement(node)
            || node.kind() == Kind::WithStatement
        {
            return None;
        }
        if tsrs_ast::is_return_statement(node) {
            let variants::TagLiteral::Boolean(result) =
                held_literal::written_literal(checker, node.expression()?)?
            else {
                return None;
            };
            let reaching = checker.get_flow_type_of_reference_ex(
                reference,
                input,
                if result { input } else { target },
                Some(function),
                Some(node.flow_node()?),
            );
            if result {
                if !checker.is_type_assignable_to_exported(reaching, target) {
                    return None;
                }
                positive = true;
            } else {
                if !reaching.flags().intersects(TypeFlags::Never) {
                    return None;
                }
                negative = true;
            }
        }
        node.for_each_child(&mut |child| {
            pending.push(child);
            false
        });
    }
    (positive && negative).then_some(position)
}

/// A predicate in a function type has no body. Recover the implementation from
/// value flow, then require the exact input and partition of the selected slot.
/// A boolean return or the assignability of the two signatures cannot prove
/// which values a false result excludes.
pub(super) fn held_body(
    checker: &mut Checker,
    calls: &mut super::called_body::CalledBodies,
    all: &[P<Node>],
    callee: P<Node>,
    selected: P<tsrs_checker::Signature>,
    position: usize,
) -> Option<P<Node>> {
    let functions = calls.functions(checker, all, callee)?;
    let &[body] = functions.as_slice() else {
        return None;
    };
    // Value flow follows writes and looks through assertions. Keep the
    // identity proof on initialized, immutable bindings all the way to the
    // implementation, without crossing an unchecked view.
    let mut value = callee;
    let mut seen = HashSet::default();
    while value != body {
        if !tsrs_ast::is_identifier(value) || !seen.insert(value) {
            return None;
        }
        if calls.named(checker, all, value, body) == Some(body) {
            break;
        }
        let (_, initializer) = super::held_literal::constant_at(checker, value)?;
        value = tsrs_ast::skip_parentheses(initializer);
    }
    // A singleton body can still run in different closure environments.
    if super::registration::closure_views::captures_owner(body)
        || super::literal_methods::captures_outer_binding(checker, body, |node| all.contains(node))
    {
        return None;
    }
    let actual = checker.get_signature_from_declaration_exported(body);
    if [actual, selected].iter().any(|signature| {
        !signature.type_parameters().is_empty()
            || signature.this_parameter().is_some()
            || signature.has_rest_parameter()
            || signature.min_argument_count() != signature.parameters().len()
    }) || actual.parameters().len() != selected.parameters().len()
        || (0..actual.parameters().len()).any(|index| {
            checker.get_type_at_position_exported(actual, index)
                != checker.get_type_at_position_exported(selected, index)
        })
    {
        return None;
    }
    let target = checker
        .get_type_predicate_of_signature_exported(selected)?
        .type_()?;
    let inferred = checker.get_type_predicate_from_body_exported(body)?;
    (inferred.parameter_index() == Some(position) && inferred.type_() == Some(target))
        .then_some(body)
}
