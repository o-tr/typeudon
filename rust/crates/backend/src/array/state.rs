use super::*;

/// The descriptor's third cell always owns slot state. Legacy other layouts
/// keep Boolean occupancy; tagged record and List views share the semantic value
/// tag independently of occupancy. Native zero is a hole, while occupied
/// slots store the existing semantic nullable tag plus one.
pub(super) fn slot_state_kind(element: ArrayElementKind) -> ArrayElementKind {
    if element.has_slot_state_tags() {
        ArrayElementKind::Int32Number
    } else {
        ArrayElementKind::Scalar(ScalarKind::Boolean)
    }
}

impl Emitter<'_> {
    fn read_slot_state(
        &mut self,
        backing: ArrayBacking,
        index: integer::Int32Value,
    ) -> integer::Int32Value {
        let state = self.int32_temporary();
        self.abi_extern(
            KnownExtern::Int32ArrayGet.signature(),
            &[backing.slot, index.0],
            state.0,
        );
        state
    }

    pub(super) fn read_slot_occupied(
        &mut self,
        backing: ArrayBacking,
        index: integer::Int32Value,
        result: SlotId,
    ) {
        if backing.element == ArrayElementKind::Int32Number {
            let state = self.read_slot_state(backing, index);
            let hole = self.int32_literal(0);
            self.abi_extern(
                KnownExtern::IntGreater.signature(),
                &[state.0, hole.0],
                result,
            );
        } else {
            self.abi_extern(
                KnownExtern::BooleanArrayGet.signature(),
                &[backing.slot, index.0],
                result,
            );
        }
    }

    pub(super) fn write_slot_occupancy(
        &mut self,
        backing: ArrayBacking,
        index: integer::Int32Value,
        occupied: bool,
    ) {
        if backing.element == ArrayElementKind::Int32Number {
            let state = self.int32_literal(i32::from(occupied));
            self.abi_void(
                KnownExtern::Int32ArraySet.signature(),
                &[backing.slot, index.0, state.0],
            );
        } else {
            let value = self.literal(ScalarKind::Boolean, occupied.to_string());
            self.abi_void(
                KnownExtern::BooleanArraySet.signature(),
                &[backing.slot, index.0, value.slot],
            );
        }
    }

    /// Write the semantic tag using the actual logical element domain.
    pub(super) fn store_slot_value_state(
        &mut self,
        storage: ArrayStorage,
        element: ArrayElement,
        value: Value,
    ) -> Result<()> {
        let semantic = self.tag(value);
        let state = self.stored_slot_state(element.array.element, value, semantic);
        self.abi_void(
            KnownExtern::Int32ArraySet.signature(),
            &[storage.flags().slot, element.index.0, state.0],
        );
        // Absence clears the payload to avoid retaining an old reference. The
        // semantic distinction is exclusively in the slot-state backing.
        let null = self.null_array_element(element.array.element);
        match value.payload {
            None => self.store_payload_cell(storage.payload, element, null),
            Some(payload) if value.ty.nullable() => {
                let present = self.tag_literal(0);
                let has_value = self.tags_equal(semantic, present);
                let absent = self.label();
                let end = self.label();
                self.push(has_value.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(absent));
                self.store_payload_cell(storage.payload, element, payload);
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&absent);
                self.store_payload_cell(storage.payload, element, null);
                self.mark(&end);
            }
            Some(payload) => self.store_payload_cell(storage.payload, element, payload),
        }
        Ok(())
    }

    /// The narrower logical domain still stores an undefined as its old hole,
    /// not as an occupied value. A literal tag does not need a runtime sum.
    fn stored_slot_state(
        &mut self,
        kind: ArrayElementKind,
        value: Value,
        semantic: SlotId,
    ) -> integer::Int32Value {
        let explicit = kind.stores_undefined();
        if value.tag.is_none() {
            return self.int32_literal(if value.ty.null {
                2
            } else if value.ty.undefined {
                if explicit { 3 } else { 0 }
            } else {
                1
            });
        }
        let one = self.int32_literal(1);
        let state = self.int32_temporary();
        self.abi_extern(KnownExtern::IntAdd.signature(), &[semantic, one.0], state.0);
        if !explicit && value.ty.undefined {
            let undefined = self.tag_literal(2);
            let missing = self.tags_equal(semantic, undefined);
            let end = self.label();
            self.push(missing.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            let hole = self.int32_literal(0);
            self.copy(hole.0, state.0);
            self.mark(&end);
        }
        state
    }

    /// Read the value from its state without interpreting either absence as a
    /// record. A hole/undefined branch exists only for a result admitting it.
    pub(super) fn load_slot_value_state(
        &mut self,
        element: ArrayElement,
        result: Value,
    ) -> Result<()> {
        let backing = self.array_presence(element.array)?;
        let state = self.read_slot_state(backing, element.index);
        let value_tag = self.int32_literal(1);
        let has_value = self.tags_equal(state.0, value_tag.0);
        let absent = self.label();
        let end = self.label();
        self.push(has_value.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        let loaded = self.load_array_element(element);
        self.copy_value(loaded, result)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        if result.ty.null && result.ty.undefined {
            let undefined = self.label();
            let null_tag = self.int32_literal(2);
            let is_null = self.tags_equal(state.0, null_tag.0);
            self.push(is_null.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(undefined));
            self.copy_value(Value::absent(ValueType::NULL), result)?;
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&undefined);
            self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        } else if result.ty.null {
            self.copy_value(Value::absent(ValueType::NULL), result)?;
        } else if result.ty.undefined {
            self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        }
        self.mark(&end);
        Ok(())
    }
}
