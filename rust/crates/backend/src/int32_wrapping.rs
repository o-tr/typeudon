use super::*;

impl Emitter<'_> {
    /// The Int32 cell of a Number parameter that the body moves and reads only as a `ToInt32`
    /// operand: the argument is converted once at entry, with the wrap `ToInt32` makes, and
    /// the writes and reads are Int32 operations.
    pub(super) fn int32_wrapping_parameter_cell(
        &mut self,
        parameter: &Parameter,
        value: Value,
    ) -> Result<Option<StoragePlace>> {
        if !self.optimize_number_inputs
            || value.ty != ValueType::plain(ScalarKind::Number)
            || !self.facts.assigned_locals.contains(&parameter.binding)
            || !self.facts.storage.parameter(parameter.binding).bits
        {
            return Ok(None);
        }
        let cell = self.allocate(ValueType::plain(ScalarKind::UdonInt));
        let start = self.coerce_int32(value.plain()?)?;
        self.copy(start.0, cell.slot());
        self.slots.declared_local_slots.extend(cell.payload);
        self.census("int32_wrapping_local", "parameter", "Int32Bits");
        self.int32_counters.insert(parameter.binding);
        Ok(Some(StoragePlace {
            value: cell,
            mutable: true,
            stable_reference: false,
            known_number: None,
        }))
    }
}
