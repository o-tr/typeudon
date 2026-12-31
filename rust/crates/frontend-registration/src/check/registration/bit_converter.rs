use super::*;
impl Registration<'_> {
    pub(super) fn register_bit_converter_call(&mut self, call: &ResolvedMemberCall) {
        let member = &call.member;
        if member.expression().kind() != Kind::Identifier {
            return;
        }
        let checker = &mut *self.checker;
        let Some(receiver) = checker.symbol_at(member.expression()) else {
            return;
        };
        if !self.host.host.has_singleton_identity(
            checker,
            receiver,
            &[HostSymbol::SystemBitConverter],
        ) {
            return;
        }
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        let Some((_, output)) = self
            .host
            .core
            .bit_converter_methods
            .iter()
            .find(|(seed, _)| *seed == declaration)
        else {
            return;
        };
        // Each overload (UdonArray<UdonByte> and Uint8Array) is its own declaration, and all of
        // them must be authenticated host declarations, as for the other overloaded members.
        let bit_converter_methods = &self.host.core.bit_converter_methods;
        if !member.symbol(checker).is_some_and(|symbol| {
            symbol
                .declarations()
                .iter()
                .all(|node| bit_converter_methods.iter().any(|(seed, _)| seed == node))
        }) {
            return;
        }
        let arguments = call.node.arguments();
        if arguments.len() != 2 {
            return;
        }
        let first = checker.type_at(arguments[0]);
        let actual = if nullability::is_null(first) {
            Some(ValueType::NULL)
        } else {
            self.project
                .native_array_targets
                .value_type(checker, first)
                .or_else(|| self.project.typed_array_targets.value_type(first))
        };
        if !actual.is_some_and(|ty| {
            !ty.undefined
                && (ty == ValueType::NULL
                    || ty.payload
                        == ValueType::native_array(crate::hir::NativeArrayKind::Byte).payload
                    || ty.payload
                        == ValueType::typed_array(crate::hir::TypedArrayKind::Uint8).payload)
        }) || !is_udon_int(checker.type_at(arguments[1]), self.host.core.udon_int)
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) {
            self.checked
                .host_calls
                .bit_converter_calls
                .insert(site, *output);
        }
    }
}
