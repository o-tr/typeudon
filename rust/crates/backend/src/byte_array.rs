use super::*;

impl Emitter<'_> {
    pub(super) fn byte_array_call(
        &mut self,
        operation: ByteArrayCall,
        arguments: &[Value],
        carrier: FixedArrayCarrier,
    ) -> Result<Option<Value>> {
        let array_type = match carrier {
            FixedArrayCarrier::Uint8 => ValueType::typed_array(TypedArrayKind::Uint8),
            FixedArrayCarrier::Byte => ValueType::native_array(NativeArrayKind::Byte),
            FixedArrayCarrier::Int32 => ValueType::native_array(NativeArrayKind::Int32),
            FixedArrayCarrier::Int64 => ValueType::native_array(NativeArrayKind::Int64),
            FixedArrayCarrier::Boolean => ValueType::native_array(NativeArrayKind::Boolean),
            FixedArrayCarrier::Single => ValueType::native_array(NativeArrayKind::Single),
        };
        let (element, prefix) = match carrier {
            FixedArrayCarrier::Int32 => (ScalarKind::UdonInt, "SystemInt32Array"),
            FixedArrayCarrier::Int64 => (ScalarKind::UdonLong, "SystemInt64Array"),
            FixedArrayCarrier::Boolean => (ScalarKind::Boolean, "SystemBooleanArray"),
            FixedArrayCarrier::Single => (ScalarKind::Single, "SystemSingleArray"),
            FixedArrayCarrier::Uint8 | FixedArrayCarrier::Byte => {
                (ScalarKind::UdonByte, "SystemByteArray")
            }
        };
        if operation == ByteArrayCall::Create {
            let length = arguments[0].plain()?;
            ensure!(
                length.kind == ScalarKind::UdonInt,
                "native array creation requires an actual UdonInt length"
            );
            let value = self.allocate(array_type);
            self.abi_extern(
                &typeudon_externs::signature(prefix, "ctor", &["SystemInt32"], prefix),
                &[length.slot],
                value.slot(),
            );
            return Ok(Some(value));
        }
        let array = self.native_array_argument(arguments[0], array_type)?;
        let ty = element.udon_type();
        let (kind, method) = match operation {
            ByteArrayCall::Create => unreachable!(),
            ByteArrayCall::Set => (
                element,
                typeudon_externs::signature(prefix, "Set", &["SystemInt32", ty], "SystemVoid"),
            ),
            ByteArrayCall::Get => (
                element,
                typeudon_externs::signature(prefix, "Get", &["SystemInt32"], ty),
            ),
            ByteArrayCall::Length => (
                ScalarKind::UdonInt,
                typeudon_externs::signature(prefix, "get_Length", &[], "SystemInt32"),
            ),
        };
        let mut inputs = vec![array];
        if operation != ByteArrayCall::Length {
            let index = arguments[1].plain()?;
            ensure!(
                index.kind == ScalarKind::UdonInt,
                "native array access requires an actual UdonInt index"
            );
            inputs.push(index.slot);
        }
        if operation == ByteArrayCall::Set {
            let value = arguments[2].plain()?;
            ensure!(
                value.kind == element,
                "native array store requires an matching native element value"
            );
            inputs.push(value.slot);
            self.abi_void(&method, &inputs);
            return Ok(None);
        }
        let result = self.temporary(kind);
        self.abi_extern(&method, &inputs, result.slot);
        Ok(Some(result.into()))
    }
    pub(super) fn native_array_argument(
        &mut self,
        value: Value,
        expected: ValueType,
    ) -> Result<SlotId> {
        ensure!(
            !value.ty.undefined
                && (value.ty == ValueType::NULL || value.ty.payload == expected.payload),
            "native array access requires a matching native array or null"
        );
        // A canonical native reference carries its null in the cell itself.
        if nullable::canonical_native_reference(value.ty) {
            return Ok(value.slot());
        }
        Ok(self.null_tested_argument(value, |this| this.allocate(expected).slot()))
    }
}

impl Emitter<'_> {
    pub(super) fn bit_converter_call(
        &mut self,
        output: ScalarKind,
        arguments: &[Value],
    ) -> Result<ScalarValue> {
        // A Uint8Array and a UdonArray<UdonByte> are both a SystemByteArray, so the extern takes
        // either storage as it is, without a copy.
        let expected =
            if arguments[0].ty.payload == ValueType::typed_array(TypedArrayKind::Uint8).payload {
                ValueType::typed_array(TypedArrayKind::Uint8)
            } else {
                ValueType::native_array(NativeArrayKind::Byte)
            };
        let array = self.native_array_argument(arguments[0], expected)?;
        let index = arguments[1].plain()?;
        ensure!(
            index.kind == ScalarKind::UdonInt,
            "BitConverter requires an actual Int32 index"
        );
        let method = match output {
            ScalarKind::UdonInt => "ToInt32",
            ScalarKind::UdonUInt => "ToUInt32",
            ScalarKind::UdonULong => "ToUInt64",
            _ => unreachable!("authenticated BitConverter output"),
        };
        let result = self.temporary(output);
        self.abi_extern(
            &typeudon_externs::signature(
                "SystemBitConverter",
                method,
                &["SystemByteArray", "SystemInt32"],
                output.udon_type(),
            ),
            &[array, index.slot],
            result.slot,
        );
        Ok(result)
    }
}
