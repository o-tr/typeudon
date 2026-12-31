use super::*;
use crate::hir::{NativeCallContract, NativeConstructor, NativeMember};
use typeudon_externs::{KnownExtern, KnownNativeGetter};

impl Emitter<'_> {
    pub(super) fn native_slot(&mut self, kind: NativeKind) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__native_{}", slot.0),
            ty: kind.udon_type().into(),
            initializer: None,
        });
        slot
    }

    pub(super) fn native_payload(value: Value, kind: NativeKind) -> Result<SlotId> {
        ensure!(
            value.ty.present() == ValueType::native(kind),
            "native operation requires its actual receiver kind"
        );
        Ok(value.slot())
    }

    fn token_constructor(&mut self, parameter: &str, input: SlotId, output: SlotId) {
        let owner = NativeKind::Token.udon_type();
        self.abi_extern(
            &typeudon_externs::signature(owner, "ctor", &[parameter], owner),
            &[input],
            output,
        );
    }

    pub(super) fn native_construct(
        &mut self,
        constructor: NativeConstructor,
        arguments: &[Value],
    ) -> Result<Value> {
        if let NativeConstructor::External(member) = constructor {
            return self.external_construct(member, arguments);
        }
        let kind = match constructor {
            NativeConstructor::External(_) => unreachable!("handled above"),
            NativeConstructor::Vector3 => NativeKind::Vector3,
            NativeConstructor::Vector2 => NativeKind::Vector2,
            NativeConstructor::List => NativeKind::List,
            NativeConstructor::Dictionary => NativeKind::Dictionary,
            NativeConstructor::Token(_)
            | NativeConstructor::TokenEnum(_)
            | NativeConstructor::TokenNative(_)
            | NativeConstructor::TokenNull => NativeKind::Token,
        };
        let result = self.allocate(ValueType::native(kind));
        let output = result.slot();
        match constructor {
            NativeConstructor::External(_) => unreachable!("handled above"),
            NativeConstructor::Vector3 => {
                if let Some(initializer) = self.constant_vector(arguments, 3) {
                    // Like UdonSharp, a Vector3 of constants is a heap constant; no
                    // extern runs. Operators build new objects, so it is never written.
                    let bits = initializer
                        .split(',')
                        .map(|part| u32::from_str_radix(part, 16))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.slots
                        .known_vectors
                        .insert(output, bits.try_into().expect("three components"));
                    self.buffer.heap[output.0].initializer = Some(initializer);
                    return Ok(result);
                }
                ensure!(
                    arguments.len() == 3,
                    "Vector3 requires three Single components"
                );
                let mut inputs = Vec::with_capacity(3);
                for argument in arguments {
                    let value = argument.plain()?;
                    ensure!(
                        value.kind == ScalarKind::Single,
                        "Vector3 components must be actual Single values"
                    );
                    inputs.push(value.slot);
                }
                self.abi_extern(KnownExtern::Vector3Ctor.signature(), &inputs, output);
            }
            NativeConstructor::Vector2 => {
                if let Some(initializer) = self.constant_vector(arguments, 2) {
                    // Like a Vector3 of constants, a heap constant that is never written.
                    let bits = initializer
                        .split(',')
                        .map(|part| u32::from_str_radix(part, 16))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.slots
                        .known_vectors
                        .insert(output, [bits[0], bits[1], 0]);
                    self.buffer.heap[output.0].initializer = Some(initializer);
                    return Ok(result);
                }
                ensure!(
                    arguments.len() == 2,
                    "Vector2 requires two Single components"
                );
                let mut inputs = Vec::with_capacity(2);
                for argument in arguments {
                    let value = argument.plain()?;
                    ensure!(
                        value.kind == ScalarKind::Single,
                        "Vector2 components must be actual Single values"
                    );
                    inputs.push(value.slot);
                }
                self.abi_extern(KnownExtern::Vector2Ctor.signature(), &inputs, output);
            }
            NativeConstructor::List | NativeConstructor::Dictionary => {
                ensure!(
                    arguments.is_empty(),
                    "native container requires no arguments"
                );
                self.abi_extern(
                    &typeudon_externs::signature(kind.udon_type(), "ctor", &[], kind.udon_type()),
                    &[],
                    output,
                );
            }
            NativeConstructor::TokenNull => {
                ensure!(arguments.is_empty(), "DataToken() takes no arguments");
                // Why not a parameterless constructor: the data-tokens page lists only constructors that
                // take a value. The String constructor given a null string is used instead, based on
                // a public-API check; this is not a guarantee of TokenType.Null in every runtime.
                let null = SlotId(self.buffer.heap.len());
                self.buffer.heap.push(HeapSlot {
                    kind: SlotKind::Internal,
                    symbol: format!("__null_string_{}", null.0),
                    ty: "SystemString".into(),
                    initializer: None,
                });
                self.abi_extern(
                    KnownExtern::DataTokenCtorString.signature(),
                    &[null],
                    output,
                );
            }
            NativeConstructor::TokenEnum(domain) => {
                let [argument] = arguments else {
                    bail!("DataToken requires one enum argument")
                };
                let input = self.enum_argument(*argument, domain)?;
                self.token_constructor(domain.udon, input, output);
            }
            NativeConstructor::TokenNative(expected) => {
                let [argument] = arguments else {
                    bail!("DataToken requires one native argument")
                };
                let input = Self::native_payload(*argument, expected)?;
                self.token_constructor(expected.udon_type(), input, output);
            }
            NativeConstructor::Token(expected) => {
                let [argument] = arguments else {
                    bail!("DataToken requires one scalar argument")
                };
                let actual = argument.plain()?;
                let Some(value) = self.prepare_selected_scalar_argument(actual, expected)? else {
                    bail!("DataToken payload does not match its overload");
                };
                self.token_constructor(expected.udon_type(), value.slot, output);
            }
        }
        self.slots.fresh_results.insert(output);
        Ok(result)
    }

    /// The heap initializer for `new Vector3(x, y, z)` or `new Vector2(x, y)` when all components are known
    /// Single constants other than NaN (whose bit pattern is not specified).
    pub(super) fn constant_vector(&self, arguments: &[Value], components: usize) -> Option<String> {
        let mut parts = Vec::with_capacity(components);
        for argument in arguments {
            let value = argument.plain().ok()?;
            let bits = *self.slots.known_singles.get(&value.slot)?;
            if f32::from_bits(bits).is_nan() {
                return None;
            }
            parts.push(format!("{bits:08x}"));
        }
        (parts.len() == components).then(|| parts.join(","))
    }

    pub(super) fn native_member(&mut self, operation: NativeMember, value: Value) -> Result<Value> {
        if let NativeMember::External(member) = operation {
            return self.external_read(member, Some(value));
        }
        let ty = operation
            .read_type()
            .context("native member is not a getter")?;
        let (receiver, signature, enum_getter) =
            if let Some(getter) = KnownNativeGetter::of(operation) {
                let known = getter.known();
                let enum_getter = matches!(
                    known,
                    KnownExtern::DataTokenGetTokenType | KnownExtern::DataTokenGetError
                )
                .then_some(known);
                (getter.receiver(), known.signature().to_owned(), enum_getter)
            } else {
                match operation {
                    NativeMember::TokenDictionary => (
                        NativeKind::Token,
                        typeudon_externs::signature(
                            "VRCSDK3DataDataToken",
                            "get_DataDictionary",
                            &[],
                            "VRCSDK3DataDataDictionary",
                        ),
                        None,
                    ),
                    NativeMember::TokenList => (
                        NativeKind::Token,
                        typeudon_externs::signature(
                            "VRCSDK3DataDataToken",
                            "get_DataList",
                            &[],
                            "VRCSDK3DataDataList",
                        ),
                        None,
                    ),
                    _ => bail!("native member is not a getter"),
                }
            };
        let receiver = Self::native_payload(value, receiver)?;
        if let Some(getter) = enum_getter {
            let (integer, cell) = self.token_enum_getter(getter, &[receiver])?;
            let number = self.int32_number(integer);
            if self.async_jobs.is_none() {
                self.proof.enum_views.insert(
                    number.slot,
                    slot_views::EnumView {
                        cell,
                        start: self.buffer.code.len(),
                        private: true,
                    },
                );
            }
            return Ok(number.into());
        }
        if matches!(
            operation,
            NativeMember::Vector3Normalized | NativeMember::Vector2Normalized
        ) {
            if let Some(folded) = self.fold_native(&signature, &[receiver], ty) {
                return Ok(folded);
            }
            let result = self.allocate(ty);
            self.abi_extern(&signature, &[receiver], result.slot());
            return Ok(result);
        }
        // A reference the host may answer as null has its presence judged after the call.
        if ty.null {
            let result = self.allocate(ty);
            let payload = result
                .payload
                .context("a nullable getter holds a payload")?;
            self.abi_extern(&signature, &[receiver], payload);
            self.set_extern_result_presence(result);
            return Ok(result);
        }
        let Some(PayloadKind::Scalar(kind)) = ty.payload else {
            bail!("native getter answers a type with no cell");
        };
        let result = self.temporary(kind);
        self.abi_extern(&signature, &[receiver], result.slot);
        self.slots.fresh_results.insert(result.slot);
        Ok(result.into())
    }

    pub(super) fn native_call(
        &mut self,
        operation: NativeMember,
        receiver_value: Value,
        arguments: &[Value],
    ) -> Result<Option<Value>> {
        if let NativeMember::External(member) = operation {
            return self.external_call(member, Some(receiver_value), arguments);
        }
        let contract = NativeCallContract::for_member(operation)?;
        let receiver = Self::native_payload(receiver_value, contract.receiver)?;
        let mut inputs = vec![receiver];
        for (argument, expected) in arguments.iter().zip(contract.arguments) {
            let value = *argument;
            ensure!(
                value.ty == *expected,
                "native argument requires its actual declared payload kind"
            );
            inputs.push(value.slot());
        }
        if let Some(ty) = contract.result {
            if let Some(folded) = self.fold_native(contract.signature, &inputs, ty) {
                return Ok(Some(folded));
            }
            let result = self.allocate(ty);
            self.abi_extern(contract.signature, &inputs, result.slot());
            self.slots.fresh_results.insert(result.slot());
            return Ok(Some(result));
        }
        for input in inputs {
            self.push(input);
        }
        self.buffer.code.push(Instruction::Extern(
            contract.signature.into(),
            contract.arguments.len() + 1,
        ));
        Ok(None)
    }
}
