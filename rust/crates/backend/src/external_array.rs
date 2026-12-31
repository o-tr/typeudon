use super::*;
use typeudon_externs::KnownExtern;

#[derive(Clone, Copy)]
pub(super) struct ExternalArrayPlace {
    array: SlotId,
    element: InspectorElement,
    index: integer::Int32Value,
}

fn array_type(element: InspectorElement) -> String {
    format!("{}Array", element.udon())
}

impl Emitter<'_> {
    pub(super) fn external_array_slot(&mut self, element: InspectorElement) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__external_array_{}", slot.0),
            ty: array_type(element).into(),
            initializer: None,
        });
        slot
    }
    /// Evaluates the operand of an index, `length` or for-of. Admission already refused every
    /// read of an external array field outside such a position.
    pub(super) fn array_operand(&mut self, operand: &Expr) -> Result<Value> {
        let value = self.expression(operand)?;
        Ok(self.with_row_facts(operand, value))
    }
    /// What a row of a grid that nothing else reaches promises: the length its literal gave it,
    /// and no hole unless something stores into a row by index.
    pub(super) fn with_row_facts(&self, operand: &Expr, mut value: Value) -> Value {
        if let Some(length) = self.facts.grid_rows.row_variable_length(operand.id) {
            if self.facts.grid_rows.row_variable_hole_free(operand.id) {
                value.array_density = ArrayDensity::Dense;
            }
            value.array_bounds = ArrayBounds::length(length);
        }
        // Why no density: the type is taken after the authored program was checked, where an
        // element read has lost its `undefined`, so it proves the width and not the elements.
        if let Some(&length) = self.program.tuple_rows.get(&operand.id) {
            value.array_bounds = ArrayBounds::length(length);
        }
        value
    }
    fn external_array_receiver(value: Value) -> Result<(SlotId, InspectorElement)> {
        let Some(PayloadKind::ExternalArray(element, _)) = value.ty.payload else {
            bail!("actual external array carrier required");
        };
        receivers::PresentCarrier::ExternalArray.require_present(value.ty)?;
        Ok((value.slot(), element))
    }
    pub(super) fn external_array_length_int32(
        &mut self,
        value: Value,
    ) -> Result<integer::Int32Value> {
        let (array, element) = Self::external_array_receiver(value)?;
        let length = self.int32_temporary();
        // Why a null test: the heap cannot hold an empty array, so a field whose default is `[]`
        // stays null until the Inspector assigns it, and Node reads that default as length 0.
        // Every read goes through the length (a loop guard, for-of, indexOf), so this one test
        // makes the whole carrier null-safe.
        let zero = self.int32_literal(0);
        self.copy(zero.0, length.0);
        let null = self.null_object();
        let absent = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[array, null],
            absent.slot,
        );
        let present = self.label();
        let end = self.label();
        self.push(absent.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&present);
        self.abi_extern(
            &typeudon_externs::signature(&array_type(element), "get_Length", &[], "SystemInt32"),
            &[array],
            length.0,
        );
        self.mark(&end);
        Ok(length)
    }
    pub(super) fn external_array_length(&mut self, value: Value) -> Result<ScalarValue> {
        let length = self.external_array_length_int32(value)?;
        Ok(self.int32_number(length))
    }
    /// The place of a read whose index is proven inside the array. Any other would be
    /// `undefined` in JavaScript and a fault in Udon.
    pub(super) fn external_array_place(
        &mut self,
        value: Value,
        index_expression: &Expr,
    ) -> Result<ExternalArrayPlace> {
        let (array, element) = Self::external_array_receiver(value)?;
        let index = self.expression(index_expression)?.plain()?;
        ensure!(
            index.kind == ScalarKind::Number,
            "external array index requires Number"
        );
        let index = self.bounded_int32(index);
        Ok(ExternalArrayPlace {
            array,
            element,
            index,
        })
    }
    /// `array[index]` where no loop bounds the index. JavaScript answers the element for an integer
    /// below the length and `undefined` for anything else (a negative, a fraction, `NaN`, a
    /// number past the end), where the Udon array faults, so the index is checked first and the
    /// result is an element that may be absent. An element the Inspector left empty is `null`, as
    /// for a loop-bounded read.
    pub(super) fn read_external_array_unguarded(
        &mut self,
        value: Value,
        index_expression: &Expr,
    ) -> Result<Value> {
        let (array, element) = Self::external_array_receiver(value)?;
        let index = self.expression(index_expression)?.plain()?;
        ensure!(
            index.kind == ScalarKind::Number,
            "external array index requires Number"
        );
        let length = self.external_array_length(value)?;
        let result = self.allocate(ValueType {
            null: true,
            undefined: true,
            ..element.value_type()
        });
        let tag = result
            .tag
            .context("an external element that may be absent carries a tag")?;
        let outside = self.out_of_range_label();
        let end = self.label();
        let index = integer::ElementIndex::Number {
            index,
            length: Some(length),
            whole: false,
        };
        let whole_index = self.require_element_index(index, false, outside)?;
        self.external_array_element(array, element, whole_index, result);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&outside);
        // The payload is cleared too: a slot is reused by the next read, and an element used
        // without the presence test must fault on the null as it would on `undefined`, not run on
        // the element the last read left behind.
        let payload = result
            .payload
            .context("an external element has a payload")?;
        let null = self.null_object();
        self.copy(null, payload);
        let undefined = self.tag_literal(2);
        self.copy(undefined, tag);
        self.mark(&end);
        Ok(result)
    }
    /// `array[index]` on a fixed `UdonArray<T>`: Node throws for an index that is not a whole
    /// number inside the array, and the Udon `Get` faults for an index outside it. A fraction or a
    /// number that does not survive the conversion to Int32 would otherwise be truncated or
    /// wrapped to an element, so it is replaced by -1, which the `Get` faults on.
    pub(super) fn read_external_array_faulting(
        &mut self,
        value: Value,
        index_expression: &Expr,
    ) -> Result<Value> {
        let (array, element) = Self::external_array_receiver(value)?;
        let index = self.expression(index_expression)?.plain()?;
        ensure!(
            index.kind == ScalarKind::Number,
            "external array index requires Number"
        );
        let slot = self.heap_cell("index", "SystemInt32");
        let bad = self.out_of_range_label();
        let keep = self.label();
        // Why no bound of either side: the `Get` faults outside the array by itself, so only a
        // fraction has to be sent there.
        let index = integer::ElementIndex::Number {
            index,
            length: None,
            whole: false,
        };
        let whole_index = self.require_element_index(index, true, bad)?;
        self.copy(whole_index.0, slot);
        self.buffer.code.push(Instruction::Jump(keep));
        self.mark(&bad);
        let fault = self.int32_literal(-1);
        self.copy(fault.0, slot);
        self.mark(&keep);
        let result = self.allocate(element.value_type());
        self.external_array_element(array, element, integer::Int32Value(slot), result);
        Ok(result)
    }
    pub(super) fn read_external_array(&mut self, place: ExternalArrayPlace) -> Value {
        let value = self.allocate(place.element.value_type());
        self.external_array_element(place.array, place.element, place.index, value);
        value
    }
    pub(super) fn external_array_element(
        &mut self,
        array: SlotId,
        element: InspectorElement,
        index: integer::Int32Value,
        destination: Value,
    ) {
        self.abi_extern(
            &typeudon_externs::signature(
                &array_type(element),
                "Get",
                &["SystemInt32"],
                element.udon(),
            ),
            &[array, index.0],
            destination.slot(),
        );
        // The element extern returns what `udon()` names, so a behaviour element lands in a slot of
        // the event receiver interface: the destination's declared type is checked against
        // the extern's return type, which is not the behaviour class the slot was allocated as.
        self.buffer.heap[destination.slot().0].ty = element.udon().into();
        // An object element that may be empty carries its presence; a string element has none.
        self.set_extern_result_presence(destination);
    }
    /// Scan an Inspector array using the same element contract as admission. The
    /// evaluated receiver and needle still have to satisfy it.
    pub(super) fn external_array_index_of(
        &mut self,
        array: Value,
        needle: Value,
    ) -> Result<ScalarValue> {
        let (slot, element) = Self::external_array_receiver(array)?;
        let needle_kind = element
            .index_of_needle_kind()
            .context("indexOf of a host array requires a string element")?;
        let needle = needle.plain()?;
        ensure!(
            needle.kind == needle_kind,
            "indexOf of a string array requires a string needle"
        );
        let length = self.external_array_length_int32(array)?;
        let order = element_search::SearchOrder::Up {
            first: self.int32_literal(0),
            end: length,
        };
        let found = self.search_elements(order, |this, index, differ| {
            let item = this.allocate(element.value_type());
            this.external_array_element(slot, element, index, item);
            this.require_same_element(item.plain()?.into(), needle.into(), false, differ)
        })?;
        Ok(self.int32_temporary_number(found))
    }
}
