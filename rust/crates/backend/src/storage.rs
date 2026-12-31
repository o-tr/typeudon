use super::*;

impl Emitter<'_> {
    pub(super) fn label(&mut self) -> LabelId {
        let label = LabelId(self.buffer.labels);
        self.buffer.labels += 1;
        label
    }
    /// A label for a path the emitter creates to handle a value outside its required range.
    /// The layout pass moves its block after the main path.
    pub(super) fn out_of_range_label(&mut self) -> LabelId {
        let label = self.label();
        self.buffer.out_of_range_labels.insert(label);
        label
    }
    pub(super) fn mark(&mut self, label: &LabelId) {
        self.buffer.code.push(Instruction::Label(*label));
    }
    pub(super) fn literal(&mut self, kind: ScalarKind, initializer: String) -> ScalarValue {
        let initializer = if kind == ScalarKind::String {
            escape_string_initializer(initializer)
        } else {
            initializer
        };
        self.push_literal(kind, initializer)
    }
    /// A literal slot whose initializer is already in the form `render_artifact` decodes.
    pub(super) fn push_literal(&mut self, kind: ScalarKind, initializer: String) -> ScalarValue {
        let prefix = match kind {
            ScalarKind::Boolean => "bool",
            ScalarKind::UdonByte => "byte",
            ScalarKind::Number => "number",
            ScalarKind::Single => "single",
            ScalarKind::UdonInt => "udon_int",
            ScalarKind::UdonLong => "udon_long",
            ScalarKind::UdonUInt => "udon_uint",
            ScalarKind::UdonULong => "udon_ulong",
            ScalarKind::BigInt => "bigint",
            ScalarKind::String => "message",
        };
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__{prefix}_{}", slot.0),
            ty: kind.udon_type().into(),
            initializer: Some(initializer),
        });
        ScalarValue { slot, kind }
    }

    pub(super) fn temporary(&mut self, kind: ScalarKind) -> ScalarValue {
        self.literal(kind, kind.default_initializer())
    }

    /// An uninitialized cell of a host type that has no scalar kind of its own.
    pub(super) fn heap_cell(&mut self, prefix: &str, ty: &str) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__{prefix}_{}", slot.0),
            ty: ty.into(),
            initializer: None,
        });
        slot
    }

    pub(super) fn push(&mut self, slot: SlotId) {
        self.buffer.code.push(Instruction::Push(slot));
    }

    /// Drops everything known about a slot's value, for a slot that is about to be overwritten.
    pub(super) fn forget_constants(&mut self, slot: SlotId) {
        self.proof.known_numbers.remove(&slot);
        self.proof.enum_views.remove(&slot);
        self.proof.finite_numbers.remove(&slot);
        self.proof.safe_integer_numbers.remove(&slot);
        self.proof.values.remove(&slot);
        self.slots.known_vectors.remove(&slot);
    }

    pub(super) fn copy(&mut self, source: SlotId, destination: SlotId) {
        let source = self.null_for(source, destination);
        self.forget_descriptor_alias(destination);
        let enum_view = self.proof.enum_views.get(&source).copied();
        self.forget_constants(destination);
        if let Some(view) = enum_view
            && self.buffer.heap[destination.0].ty == SlotType::DOUBLE
        {
            self.proof.enum_views.insert(
                destination,
                slot_views::EnumView {
                    private: false,
                    ..view
                },
            );
        }
        self.push(source);
        self.push(destination);
        self.buffer.code.push(Instruction::Copy);
    }

    /// `source`, or for the null of no type a null of the type of `destination`. Why: a copy
    /// takes the source's type along, so the destination would hold an object, which an element
    /// store into an array of its declared type refuses.
    fn null_for(&mut self, source: SlotId, destination: SlotId) -> SlotId {
        let ty = &self.buffer.heap[destination.0].ty;
        // Why not a number or a boolean: no null of one exists, and its default would read as a
        // present value.
        if !self.slots.null_objects.contains(&source)
            || *ty == SlotType::OBJECT
            || ty.is_arithmetic()
        {
            return source;
        }
        if let Some(&null) = self.slots.typed_nulls.get(ty) {
            return null;
        }
        let ty = ty.clone();
        let null = self.heap_cell("typed_null", &ty.name());
        self.slots.typed_nulls.insert(ty, null);
        null
    }

    pub(super) fn snapshot(&mut self, place: StoragePlace) -> Result<Value> {
        self.refresh_serialized_presence(place.value);
        self.set_external_presence(place.value);
        let mut value = self.allocate(place.value.ty);
        value.array_density = place.value.array_density;
        if !place.mutable || place.stable_reference {
            value.array_bounds = place.value.array_bounds;
        }
        match self.int32_field_cell(&place) {
            Some(cell) => self.load_int32_field(cell, value),
            None => self.copy_value(place.value, value)?,
        }
        self.private_enum_copy(place.value, value);
        if let (Some(source), Some(copy)) = (place.value.payload, value.payload) {
            self.alias_descriptor_shadow(source, copy);
        }
        // The copy holds the same array, so it has the length the source was read with.
        if let (Some(source), Some(copy)) = (place.value.payload, value.payload)
            && let Some(length) = self.typed_array_lengths.get(&source).copied()
        {
            self.typed_array_lengths.insert(copy, length);
        }
        // Why the copy knows the box too: a cell with a record is written once, so the copy of it is
        // the same box for as long as the copy is read.
        if let (Some(source), Some(copy)) = (place.value.payload, value.payload)
            && let Some(known) = self.slots.known_boxes.get(&source).cloned()
        {
            self.slots.known_boxes.insert(copy, known);
        }
        if let (Some(source), Some(copy)) = (place.value.payload, value.payload)
            && self.slots.joined_number_arms.contains(&source)
        {
            self.slots.joined_number_arms.insert(copy);
        }
        self.slots.snapshot_slots.extend(value.payload);
        self.slots.snapshot_slots.extend(value.tag);
        if let (Some(bits), Some(slot)) = (place.known_number, value.payload) {
            self.proof.known_numbers.insert(slot, bits);
        }
        Ok(value)
    }

    pub(super) fn extern_value(
        &mut self,
        signature: &str,
        inputs: &[ScalarValue],
        kind: ScalarKind,
    ) -> ScalarValue {
        let slots: Vec<SlotId> = inputs.iter().map(|input| input.slot).collect();
        if let Some(folded) = self.fold_extern(signature, &slots)
            && folded.kind == kind
        {
            return folded;
        }
        let result = self.temporary(kind);
        self.slots.coalescible_results.insert(result.slot);
        self.buffer
            .extern_inputs
            .insert(signature.to_owned(), inputs.len());
        for input in inputs {
            self.push(input.slot);
        }
        self.push(result.slot);
        self.buffer
            .code
            .push(Instruction::Extern(signature.into(), inputs.len() + 1));
        result
    }
    /// A module binding's actual storage is absent until its initializer publishes the slot.
    /// Reads and writes share the same lookup and live source refusal.
    pub(super) fn initialized_module_place(&self, id: BindingId) -> Result<StoragePlace> {
        self.storage
            .modules
            .get(&id)
            .copied()
            .flatten()
            .ok_or_else(|| crate::refusals::RuleId::ModuleBindingRequiresInitialization.error())
    }

    pub(super) fn lookup(&self, id: BindingId) -> Result<StoragePlace> {
        self.control
            .scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(&id))
            .copied()
            .flatten()
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "binding {:?} used before initialization or outside scope",
                    id
                )
            })
    }
}
