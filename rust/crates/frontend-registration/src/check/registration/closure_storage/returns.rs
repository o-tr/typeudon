//! Authenticated ordinary method result storage, using the existing complete
//! private member-call census and the actual lexical return inventory.
use super::*;
use crate::check::type_projection::ClosedMethodResult;

pub(super) struct Method {
    pub ty: ValueType,
    pub calls: Vec<P<Node>>,
    pub proof: ClosedMethodResult,
}

pub(super) fn method(
    checker: &mut Checker,
    source: &str,
    checked: &CheckedSource,
    method: P<Node>,
    nodes: &[P<Node>],
    names: &mut crate::check::shared_writes::flow::whole::Names,
    overload: Option<&[P<Node>]>,
) -> Option<Method> {
    let site = mixed_reads::span(method.name()?, source)?;
    let signature = checked
        .project_calls
        .method_signatures
        .get(&SourceOffset(site.start))?;
    let crate::check::ReturnKind::Value(ty) = signature.return_kind else {
        return None;
    };
    if !matches!(ty.payload, Some(PayloadKind::View(_)))
        || signature.parameters.len() != method.parameters().len()
    {
        return None;
    }
    let static_method = tsrs_ast::has_static_modifier(method);
    let reaches = |call| {
        let Some(call) = crate::site::Site::of_tsrs_call(source, call) else {
            return false;
        };
        checked
            .project_calls
            .ordinary_method_target(call, static_method)
            == Some(crate::hir::FunctionId(site.start))
    };
    let calls = if let Some(calls) = overload {
        if !calls.iter().copied().all(reaches) {
            return None;
        }
        calls.to_vec()
    } else {
        super::super::closed_results::method_calls(checker, nodes, names, method, reaches)?
    };
    let proof = super::super::closed_results::receipt(source, method, &calls)?;
    Some(Method { ty, calls, proof })
}
