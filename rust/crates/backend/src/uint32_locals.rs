use super::*;
use typeudon_externs::KnownExtern;

impl<'a> Emitter<'a> {
    /// A reassigned `let` Number local whose start and every write are proven UInt32 and whose
    /// value comes from a cell somewhere: it lives in a UInt32 cell, and each read is a Double
    /// view that remembers the cell, so an unsigned shift or a mask of it never converts back.
    /// Why not every such local: a write that is not a cell pays a `ToUInt32` and each read a
    /// `ToDouble`, which a plain Double local avoids.
    pub(super) fn uint32_local_plan(&self, declaration: &Declaration) -> bool {
        self.optimize_number_inputs
            && declaration.binding.mutable
            && self.facts.storage.local(declaration.binding.id).uint32
    }

    /// The UInt32 cell holding the value of a Number the range proof keeps in `0..=u32::MAX`.
    pub(super) fn uint32_cell_of(&mut self, number: ScalarValue) -> integer::UInt32Value {
        if let Some(source) = self.uint32_source(number) {
            return source;
        }
        let cell = integer::UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
        self.abi_extern(
            KnownExtern::ConvertToUInt32Double.signature(),
            &[number.slot],
            cell.0,
        );
        cell
    }

    pub(super) fn uint32_local_declare(&mut self, declaration: &Declaration) -> Result<()> {
        self.census("uint32_local_plan", "local", "UInt32");
        let cell = self.allocate(ValueType::plain(ScalarKind::UdonUInt));
        let value = self.expression(&declaration.initializer)?;
        let start = self.uint32_cell_of(value.present().plain()?);
        self.copy(start.0, cell.slot());
        self.slots.declared_local_slots.extend(cell.payload);
        let scope = self.control.reserving_scope(declaration.binding.id);
        ensure!(
            scope.contains_key(&declaration.binding.id),
            "declaration requires reserved lexical binding"
        );
        scope.insert(
            declaration.binding.id,
            Some(StoragePlace {
                value: cell,
                mutable: true,
                stable_reference: false,
                known_number: None,
            }),
        );
        self.uint32_locals.insert(declaration.binding.id);
        Ok(())
    }

    /// The Double view of a UInt32 local, which remembers the cell it was read into until the end
    /// of the statement.
    pub(super) fn uint32_local_read(&mut self, binding: BindingId) -> Result<ScalarValue> {
        let slot = self.lookup(binding)?.value.slot();
        let value = self.read_integer_cell(slot, "SystemUInt32");
        let number = self.uint32_number(integer::UInt32Value(value));
        self.proof.safe_integer_numbers.insert(number.slot);
        Ok(number)
    }

    /// `local = value`: the new value's cell is copied in.
    pub(super) fn uint32_local_store(&mut self, binding: BindingId, value: &Expr) -> Result<()> {
        let slot = self.lookup(binding)?.value.slot();
        let value = self.expression(value)?;
        let source = self.uint32_cell_of(value.present().plain()?);
        self.copy(source.0, slot);
        Ok(())
    }

    pub(super) fn uint32_local_assign(
        &mut self,
        binding: BindingId,
        value: &Expr,
    ) -> Result<ScalarValue> {
        self.uint32_local_store(binding, value)?;
        self.uint32_local_read(binding)
    }
}
