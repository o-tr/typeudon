//! Lexical value-return inventory and closed source invocation identity.
use super::*;
use crate::check::shared_writes::flow::whole::{self, Names};

pub fn is_result(declaration: P<Node>) -> bool {
    tsrs_ast::is_function_like(declaration)
        && (declaration.kind() == Kind::FunctionDeclaration
            || declaration.kind() == Kind::MethodDeclaration)
}

/// Complete ordinary method entrances, using the existing source closure
/// authorities. The selected signature must resolve to this very declaration;
/// an overload's declared result or detached method cannot authenticate storage.
pub fn method_calls(
    checker: &mut Checker,
    nodes: &[P<Node>],
    names: &mut Names,
    method: P<Node>,
    mut reaches: impl FnMut(P<Node>) -> bool,
) -> Option<Vec<P<Node>>> {
    let mut calls = if tsrs_ast::has_static_modifier(method) {
        let symbol = checker.symbol_at(method.name()?)?;
        if symbol.declarations() != [method]
            || !method.type_parameters().is_empty()
            || !method.parent()?.type_parameters().is_empty()
            || !method.decorators().is_empty()
            || method.question_token().is_some()
            || method.body().is_none()
            || crate::check::function_timing::suspends(method)
        {
            return None;
        }
        whole::stable_invocation_set(checker, nodes, names, method)?
            .iter()
            .copied()
            .collect::<Vec<_>>()
    } else {
        names.bind_method(checker, nodes, method, &mut reaches)?;
        names.bound_method_calls(method)?.to_vec()
    };
    if tsrs_ast::has_static_modifier(method) {
        for &call in &calls {
            if !reaches(call)
                || call.arguments().len() != method.parameters().len()
                || checker.get_resolved_signature_exported(call).declaration() != Some(method)
            {
                return None;
            }
        }
    }
    calls.sort_by_key(|call| call.global_pos());
    Some(calls)
}

/// Source identity retained by each representation's actual result receipt.
pub fn receipt(
    source: &str,
    method: P<Node>,
    calls: &[P<Node>],
) -> Option<crate::check::type_projection::ClosedMethodResult> {
    let span = |node| crate::check::mixed_reads::span(node, source);
    Some(crate::check::type_projection::ClosedMethodResult {
        class: span(method.parent()?.name()?)?,
        static_method: tsrs_ast::has_static_modifier(method),
        calls: calls
            .iter()
            .map(|&call| span(call))
            .collect::<Option<Vec<_>>>()?,
    })
}

/// A signature-only declaration never authenticates a callable producer.
/// Resolve every direct entrance to the same implementation, retaining the
/// checker-selected result independently of the body's declared storage.
pub(in crate::check) fn overload(
    checker: &mut Checker,
    nodes: &[P<Node>],
    declaration: P<Node>,
) -> Option<(P<Node>, Vec<P<Node>>)> {
    let body = crate::check::called_body::implementation(declaration)?;
    if !body.type_parameters().is_empty()
        || !body.decorators().is_empty()
        || crate::check::function_timing::suspends(body)
        || crate::check::source::is_in_generic(body)
        || body.type_node().is_none()
        || body
            .parameters()
            .iter()
            .any(|p| p.as_parameter_declaration().dot_dot_dot_token().is_some())
    {
        return None;
    }
    let calls = Names::default().overload_result_calls(checker, nodes, body)?;
    let mut targets = crate::check::called_body::CalledBodies::default();
    for &call in &calls {
        let selected = checker.get_resolved_signature_exported(call);
        let signature = selected.declaration()?;
        if signature.body().is_some()
            || !signature.type_parameters().is_empty()
            || crate::check::source::is_in_generic(call)
            || targets.of(checker, nodes, call) != Some(body)
            || checker.get_return_type_of_signature_exported(selected) != checker.type_at(call)
            || call.arguments().len() > body.parameters().len()
            || body.parameters()[call.arguments().len()..]
                .iter()
                .any(|p| p.question_token().is_none() && p.initializer().is_none())
        {
            return None;
        }
    }
    Some((body, calls))
}
