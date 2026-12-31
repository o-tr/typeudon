use super::*;
impl Registration<'_> {
    pub(super) fn register_string_op_call(&mut self, call: &ResolvedMemberCall) {
        let member = &call.member;
        let checker = &mut *self.checker;
        let Some(declaration) = call.authenticated_host_singleton_declaration(
            checker,
            &self.host.host,
            &[HostSymbol::SystemStringOps],
        ) else {
            return;
        };
        let Some((_, operation)) = self
            .host
            .core
            .string_op_methods
            .iter()
            .find(|(seed, _)| *seed == declaration)
        else {
            return;
        };
        let arguments = call.node.arguments();
        let arity = match operation {
            crate::hir::StringOp::Length => 1,
            crate::hir::StringOp::CharCodeAt => 2,
            crate::hir::StringOp::Substring | crate::hir::StringOp::Replace => 3,
        };
        if arguments.len() != arity {
            return;
        }
        let text = checker.type_at(arguments[0]);
        if !matches!(text.flags(), TypeFlags::String | TypeFlags::StringLiteral) {
            return;
        }
        for argument in &arguments[1..] {
            let ty = checker.type_at(*argument);
            let admitted = if *operation == crate::hir::StringOp::Replace {
                matches!(ty.flags(), TypeFlags::String | TypeFlags::StringLiteral)
            } else {
                is_udon_int(ty, self.host.core.udon_int)
            };
            if !admitted {
                return;
            }
        }
        if let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) {
            self.checked
                .host_calls
                .string_op_calls
                .insert(site, *operation);
        }
    }
}
