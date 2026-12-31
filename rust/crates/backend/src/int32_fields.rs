//! The program-owned singleton Number fields and modules kept in an Int32 heap cell.
//!
//! The range solve reads these fields as the fields of one object (`analysis::behaviour_object`),
//! so numeric storage chooses their carrier like that of any object field.

use super::*;
use analysis::numeric_storage::Carrier;
use typeudon_externs::KnownExtern;
use typeudon_hir::literals::{NegativeZero, int32_value};

impl Emitter<'_> {
    /// Gives `field`, whose Double is `value`, an Int32 cell when every store of it is an exact
    /// Int32. Why not an exported field: the host reads and writes it by its declared type.
    pub(super) fn hold_field_in_int32(
        &mut self,
        facts: &ProgramFacts,
        field: &Field,
        value: Value,
    ) {
        let FieldInitializer::ScalarLiteral(ScalarKind::Number, literal) = &field.initializer
        else {
            return;
        };
        if field.host_writable() || field.ty != ValueType::plain(ScalarKind::Number) {
            return;
        }
        // A Number literal is written as the bits of its Double.
        let Ok(start) = u64::from_str_radix(literal, 16).map(f64::from_bits) else {
            return;
        };
        if self.hold_singleton_in_int32(facts, field.identity, start, value) {
            self.census("numeric_storage", "behaviour_field", "Int32");
        }
    }

    /// A module binding has the same heap-cell lifetime as the singleton field.
    /// Use its authenticated projection, never the declared Number type alone.
    pub(super) fn hold_module_in_int32(&mut self, declaration: &Declaration, value: Value) {
        let facts = self.facts;
        let Some(field) = facts.storage.module_field(declaration.binding.id) else {
            return;
        };
        if self.hold_singleton_in_int32(
            facts,
            field.identity,
            f64::from_bits(field.initial_bits),
            value,
        ) {
            self.census("numeric_storage", "module_field", "Int32");
        }
    }

    /// The one carrier/price gate and backing cell for program-owned storage.
    fn hold_singleton_in_int32(
        &mut self,
        facts: &ProgramFacts,
        field: FieldId,
        start: f64,
        value: Value,
    ) -> bool {
        // The ordinary field path already used this mode gate: without
        // number-input optimization, the physical backing adds live views.
        if !self.optimize_number_inputs
            || self.field_cell(facts, analysis::behaviour_object::SHAPE, field) != Carrier::Int32
            || !facts
                .storage
                .behaviour_sites(field)
                .is_some_and(|sites| self.conversion_prices().int32_over_double(&sites, false) < 0)
            || int32_value(start, NegativeZero::Zero).is_none()
        {
            return false;
        }
        let cell = self.int32_literal(start as i32);
        Arc::make_mut(&mut self.storage.int32_fields).insert(value.slot(), cell.0);
        true
    }

    pub(super) fn int32_field_cell(&self, place: &StoragePlace) -> Option<SlotId> {
        self.storage
            .int32_fields
            .get(&place.value.payload?)
            .copied()
    }

    /// Whether a store to `target` is a store to a field held in an Int32 cell.
    pub(super) fn int32_target(&self, target: &LValue) -> bool {
        match target {
            LValue::Slot(place) => self.int32_field_cell(place).is_some(),
            LValue::ObjectField(place) => self.int32_field(*place),
            _ => false,
        }
    }

    /// Reads the field into `value`, whose readers that want an Int32 take the copy of the cell.
    pub(super) fn load_int32_field(&mut self, cell: SlotId, value: Value) {
        let copy = self.int32_temporary().0;
        self.copy(cell, copy);
        // A suspension can expose a change of the field before the copy is read.
        if !self.slicing {
            self.slots.snapshot_slots.insert(copy);
        }
        self.abi_extern(KnownExtern::IntToDouble.signature(), &[copy], value.slot());
        self.proof.safe_integer_numbers.insert(value.slot());
        self.slots.views.record_int32(value.slot(), copy);
    }

    pub(super) fn store_int32_field(&mut self, cell: SlotId, value: Value) -> Result<()> {
        // The analysis showed every store an integer in range that is never `-0`.
        let value = self.bounded_int32(value.plain()?);
        self.copy(value.0, cell);
        Ok(())
    }
}
