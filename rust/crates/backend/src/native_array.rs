use super::*;

#[derive(Clone, Copy)]
pub(super) struct NativeArrayPlace {
    array: SlotId,
    kind: NativeArrayKind,
    index: Option<integer::Int32Value>,
}

impl Emitter<'_> {
    pub(super) fn native_array_slot(&mut self, kind: NativeArrayKind) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__native_array_{}", slot.0),
            ty: format!("{}Array", kind.element().udon_type()).into(),
            initializer: None,
        });
        slot
    }
    fn native_array_receiver(&self, value: Value) -> Result<(SlotId, NativeArrayKind)> {
        receivers::PresentCarrier::UdonArray.require_present(value.ty)?;
        let Some(PayloadKind::NativeArray(kind)) = value.ty.payload else {
            bail!("actual UdonArray carrier required");
        };
        Ok((value.slot(), kind))
    }
    pub(super) fn native_array_construct(
        &mut self,
        kind: NativeArrayKind,
        arguments: &[Value],
        range: Option<integer_range::Range>,
        hole_free: bool,
    ) -> Result<Value> {
        if kind.copy_source_type().is_some()
            && arguments.len() == 1
            && matches!(arguments[0].ty.payload, Some(PayloadKind::Array(_)))
        {
            return self.copy_array_to_native(arguments[0], kind, hole_free);
        }
        ensure!(
            arguments.len() == 1,
            "UdonArray factory requires one length"
        );
        let length = arguments[0].plain()?;
        ensure!(
            length.kind == ScalarKind::Number,
            "UdonArray length requires Number"
        );
        let known = self
            .proof
            .known_numbers
            .get(&length.slot)
            .map(|bits| f64::from_bits(*bits));
        super::typed_array::refuse_unsupported_length(known, range)?;
        let (length, minimum) =
            if let Some(length) = typed_array_contract::constant_udon_array_length(known)? {
                (self.int32_literal(length), length as usize)
            } else if range.is_some_and(integer_range::Range::array_length) {
                (self.bounded_int32(length), range.unwrap().min as usize)
            } else if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::NativeArrayLength);
                (self.int32_literal(0), 0)
            } else {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::UdonarrayLengthRequiresAProvedNonnegativeInt32,
                    format_args!("UdonArray length requires a proved nonnegative Int32 integer"),
                ));
            };
        let mut value = self.allocate(ValueType::native_array(kind));
        value.array_bounds = ArrayBounds::length(minimum);
        let array_type = format!("{}Array", kind.element().udon_type());
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "ctor", &["SystemInt32"], &array_type),
            &[length.0],
            value.slot(),
        );
        Ok(value)
    }
    pub(super) fn native_array_length(&mut self, value: Value) -> Result<ScalarValue> {
        let length = self.native_array_length_int32(value)?;
        Ok(self.int32_temporary_number(length))
    }
    pub(super) fn native_array_length_int32(
        &mut self,
        value: Value,
    ) -> Result<integer::Int32Value> {
        let (array, kind) = self.native_array_receiver(value)?;
        let length = self.int32_temporary();
        self.abi_extern(
            &typeudon_externs::signature(
                &format!("{}Array", kind.element().udon_type()),
                "get_Length",
                &[],
                "SystemInt32",
            ),
            &[array],
            length.0,
        );
        Ok(length)
    }
    pub(super) fn native_array_place(
        &mut self,
        value: Value,
        array_expression: &Expr,
        index_expression: &Expr,
    ) -> Result<NativeArrayPlace> {
        let (array, kind) = self.native_array_receiver(value)?;
        let index = self.expression(index_expression)?.plain()?;
        ensure!(
            index.kind == ScalarKind::Number,
            "UdonArray index requires Number"
        );
        let minimum = value.array_bounds.minimum_len();
        let in_bounds = |bits: &u64| {
            let n = f64::from_bits(*bits);
            n.is_finite() && n.fract() == 0.0 && n >= 0.0 && n < minimum as f64
        };
        let proved = self.fixed_index_inside(array_expression, index_expression, minimum)
            || self
                .proof
                .known_numbers
                .get(&index.slot)
                .is_some_and(in_bounds)
            || self
                .proof
                .finite_numbers
                .get(&index.slot)
                .is_some_and(|numbers| !numbers.is_empty() && numbers.iter().all(in_bounds));
        let index = if proved {
            Some(self.bounded_int32(index))
        } else if self.mode.validating || self.mode.unreachable {
            self.defer_reachable(ProofRule::NativeArrayIndex);
            None
        } else {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::UdonarrayIndexingRequiresAProvedInBounds,
                format_args!("UdonArray indexing requires a proved in-bounds integer"),
            ));
        };
        Ok(NativeArrayPlace { array, kind, index })
    }
    pub(super) fn read_native_array(&mut self, place: NativeArrayPlace) -> Value {
        let value = self.allocate(ValueType::plain(place.kind.element()));
        if let Some(index) = place.index {
            let element = place.kind.element().udon_type();
            self.abi_extern(
                &typeudon_externs::signature(
                    &format!("{}Array", element),
                    "Get",
                    &["SystemInt32"],
                    element,
                ),
                &[place.array, index.0],
                value.slot(),
            );
        }
        value
    }
    pub(super) fn store_native_array(
        &mut self,
        place: NativeArrayPlace,
        value: Value,
    ) -> Result<()> {
        ensure!(
            value.ty == ValueType::plain(place.kind.element()),
            "UdonArray store requires its exact present scalar element type"
        );
        if let Some(index) = place.index {
            let element = place.kind.element().udon_type();
            self.abi_void(
                &typeudon_externs::signature(
                    &format!("{}Array", element),
                    "Set",
                    &["SystemInt32", element],
                    "SystemVoid",
                ),
                &[place.array, index.0, value.slot()],
            );
        }
        Ok(())
    }
}
