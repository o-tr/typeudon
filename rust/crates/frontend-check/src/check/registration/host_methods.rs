use super::*;

/// The selected declaration and every declaration of the member symbol must be
/// authenticated. A merged declaration must not inherit the capability of the library's.
pub fn authenticated_log_method(
    checker: &mut Checker,
    host: &HostRegistry,
    member: &MemberAccess,
    signature: P<tsrs_checker::Signature>,
) -> Option<crate::hir::LogMethod> {
    let declaration = signature.declaration()?;
    let log_methods = &host.core.log_methods;
    let &(_, method) = log_methods.iter().find(|(seed, _)| *seed == declaration)?;
    member.symbol(checker).filter(|symbol| {
        symbol
            .declarations()
            .iter()
            .all(|declared| log_methods.iter().any(|(seed, _)| seed == declared))
    })?;
    Some(method)
}

/// An exact singleton host call, before normalized member sites are registered.
/// The checked declaration alone does not prove a receiver is the host singleton.
pub(in crate::check) fn early_log_call(
    checker: &mut Checker,
    host: &HostRegistry,
    call: P<Node>,
) -> Option<crate::hir::HostCall> {
    if call.kind() != Kind::CallExpression || in_optional_chain(call) {
        return None;
    }
    if call
        .arguments()
        .iter()
        .any(|argument| argument.kind() == Kind::SpreadElement)
    {
        return None;
    }
    let callee = call.expression()?;
    let member = MemberAccess::checked(callee, checker)?;
    let receiver = member.checked_identifier_receiver(checker)?;
    if !host.host.has_singleton_identity(
        checker,
        receiver,
        &[HostSymbol::Debug, HostSymbol::Console],
    ) {
        return None;
    }
    let signature = checker.get_resolved_signature_exported(call);
    authenticated_log_method(checker, host, &member, signature).map(|method| match method.format {
        crate::hir::LogFormat::Unity => crate::hir::HostCall::DebugLog(method.level),
        crate::hir::LogFormat::Console => crate::hir::HostCall::ConsoleLog(method.level),
    })
}
