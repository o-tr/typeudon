use super::*;

impl Registration<'_> {
    pub(super) fn register_byte_array_call(&mut self, call: &ResolvedMemberCall) {
        self.register_fixed_array_call(call, HostSymbol::SystemByteArray);
        self.register_fixed_array_call(call, HostSymbol::SystemInt32Array);
        self.register_fixed_array_call(call, HostSymbol::SystemInt64Array);
        self.register_fixed_array_call(call, HostSymbol::SystemBooleanArray);
        self.register_fixed_array_call(call, HostSymbol::SystemSingleArray);
    }
    fn register_fixed_array_call(&mut self, call: &ResolvedMemberCall, host: HostSymbol) {
        let fixed = match host {
            HostSymbol::SystemInt32Array => Some(crate::hir::NativeArrayKind::Int32),
            HostSymbol::SystemInt64Array => Some(crate::hir::NativeArrayKind::Int64),
            HostSymbol::SystemBooleanArray => Some(crate::hir::NativeArrayKind::Boolean),
            HostSymbol::SystemSingleArray => Some(crate::hir::NativeArrayKind::Single),
            _ => None,
        };
        let member = &call.member;
        if member.expression().kind() != Kind::Identifier {
            return;
        }
        let checker = &mut *self.checker;
        let Some(receiver) = checker.symbol_at(member.expression()) else {
            return;
        };
        if !self
            .host
            .host
            .has_singleton_identity(checker, receiver, &[host])
        {
            return;
        }
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        let Some((_, operation, owner)) = self
            .host
            .core
            .byte_array_methods
            .iter()
            .find(|(seed, _, _)| *seed == declaration)
        else {
            return;
        };
        let Some(symbol) = member.symbol(checker) else {
            return;
        };
        if *owner != host
            || !symbol.declarations().contains(&declaration)
            || !symbol.declarations().iter().all(|decl| {
                self.host
                    .core
                    .byte_array_methods
                    .iter()
                    .any(|(seed, op, host)| seed == decl && op == operation && host == owner)
            })
        {
            return;
        }
        let native_byte = fixed.is_none()
            && if *operation == crate::hir::ByteArrayCall::Create {
                self.host.core.native_byte_creates.contains(&declaration)
            } else {
                let parameter_type = checker.type_at(declaration.parameters()[0]);
                self.project
                    .native_array_targets
                    .value_type(checker, parameter_type)
                    .is_some_and(|ty| {
                        ty.payload
                            == Some(crate::hir::PayloadKind::NativeArray(
                                crate::hir::NativeArrayKind::Byte,
                            ))
                    })
            };
        let arguments = call.node.arguments();
        let arity = match operation {
            crate::hir::ByteArrayCall::Get => 2,
            crate::hir::ByteArrayCall::Set => 3,
            crate::hir::ByteArrayCall::Length | crate::hir::ByteArrayCall::Create => 1,
        };
        if arguments.len() != arity {
            return;
        }
        let first = checker.type_at(arguments[0]);
        if *operation == crate::hir::ByteArrayCall::Create {
            if !is_udon_int(first, self.host.core.udon_int) {
                return;
            }
        } else {
            let expected = if let Some(kind) = fixed {
                ValueType::native_array(kind)
            } else if native_byte {
                ValueType::native_array(crate::hir::NativeArrayKind::Byte)
            } else {
                ValueType::typed_array(crate::hir::TypedArrayKind::Uint8)
            };
            let actual = if nullability::is_null(first) {
                Some(ValueType::NULL)
            } else if fixed.is_some() || native_byte {
                self.project.native_array_targets.value_type(checker, first)
            } else {
                self.project.typed_array_targets.value_type(first)
            };
            if !actual.is_some_and(|ty| {
                !ty.undefined && (ty == ValueType::NULL || ty.payload == expected.payload)
            }) {
                return;
            }
        }
        if arity >= 2 && !is_udon_int(checker.type_at(arguments[1]), self.host.core.udon_int) {
            return;
        }
        if arity == 3 {
            let value = checker.type_at(arguments[2]);
            let admitted = if fixed == Some(crate::hir::NativeArrayKind::Boolean) {
                value.flags().intersects(TypeFlags::BooleanLike)
            } else {
                is_udon_int(
                    value,
                    match fixed {
                        Some(crate::hir::NativeArrayKind::Int32) => self.host.core.udon_int,
                        Some(crate::hir::NativeArrayKind::Single) => self.host.core.udon_float,
                        Some(_) => self.host.core.udon_long,
                        None => self.host.core.udon_byte,
                    },
                )
            };
            if !admitted {
                return;
            }
        }
        if let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) {
            let calls = if fixed == Some(crate::hir::NativeArrayKind::Int32) {
                &mut self.checked.host_calls.int32_array_calls
            } else if fixed == Some(crate::hir::NativeArrayKind::Boolean) {
                &mut self.checked.host_calls.boolean_array_calls
            } else if fixed == Some(crate::hir::NativeArrayKind::Single) {
                &mut self.checked.host_calls.single_array_calls
            } else if fixed.is_some() {
                &mut self.checked.host_calls.int64_array_calls
            } else if native_byte {
                &mut self.checked.host_calls.native_byte_array_calls
            } else {
                &mut self.checked.host_calls.byte_array_calls
            };
            calls.insert(site, *operation);
        }
    }
}

impl Registration<'_> {
    pub(super) fn register_min_int64_call(&mut self, call: &ResolvedMemberCall) {
        let member = &call.member;
        let checker = &mut *self.checker;
        if member.expression().kind() != Kind::Identifier {
            return;
        }
        let Some(receiver) = checker.symbol_at(member.expression()) else {
            return;
        };
        if !self
            .host
            .host
            .has_singleton_identity(checker, receiver, &[HostSymbol::SystemMath])
        {
            return;
        }
        let Some(declaration) = self.host.core.min_int64_method else {
            return;
        };
        if call.signature.declaration() != Some(declaration)
            || !member
                .symbol(checker)
                .is_some_and(|symbol| symbol.declarations() == [declaration])
            || call.node.arguments().len() != 2
            || !call
                .node
                .arguments()
                .iter()
                .all(|argument| is_udon_int(checker.type_at(*argument), self.host.core.udon_long))
        {
            return;
        }
        if let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) {
            self.checked.host_calls.min_int64_calls.insert(site);
        }
    }
}
