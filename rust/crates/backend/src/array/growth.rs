use super::*;
use typeudon_externs::KnownExtern;

/// The most items one `push` appends for which `Emitter::add_items` is exact.
const MAX_CHEAP_ITEMS: usize = 56;

impl Emitter<'_> {
    /// `length + count` as an Int32 sum. Why no Double sum and checked conversion as in
    /// `extended_length`: a logical length is only ever set after a backing array that large
    /// exists, and .NET documents at most 2,147,483,591 elements for an array of single-byte
    /// elements (the widest limit of any backing here), so adding at most 56 cannot leave Int32.
    fn add_items(
        &mut self,
        length: integer::Int32Value,
        count: integer::Int32Value,
    ) -> integer::Int32Value {
        let sum = self.int32_temporary();
        self.abi_extern(KnownExtern::IntAdd.signature(), &[length.0, count.0], sum.0);
        sum
    }
    fn extended_length(
        &mut self,
        length: integer::Int32Value,
        count: integer::Int32Value,
    ) -> integer::Int32Value {
        let length = self.int32_number(length);
        let count = self.int32_number(count);
        self.checked_length_sum(length, count)
    }
    fn checked_length_sum(
        &mut self,
        length: ScalarValue,
        count: ScalarValue,
    ) -> integer::Int32Value {
        let required = self.extern_value(
            KnownExtern::DoubleAddition.signature(),
            &[length, count],
            ScalarKind::Number,
        );
        // The checked conversion preserves the target's physical Int32 storage
        // limit without wrapping. Allocation failures remain native VM failures.
        let result = self.int32_temporary();
        self.abi_extern(
            KnownExtern::DoubleToInt.signature(),
            &[required.slot],
            result.0,
        );
        result
    }
    /// Makes backing arrays in `result` of at least `required` elements holding the first
    /// `length` of `current`; `capacity` is the size of the old ones. The descriptor is left to
    /// the caller: a shared routine that stored into it would be a store the loop around a call of
    /// it cannot see.
    fn grow_array_storage(
        &mut self,
        current: ArrayStorage,
        result: ArrayStorage,
        length: integer::Int32Value,
        required: integer::Int32Value,
        capacity: integer::Int32Value,
    ) {
        // Why the capacity is clamped before it is doubled: the sum of two clamped values is at
        // most `i32::MAX - 1`, so no Double is needed to keep it from wrapping, and a capacity
        // that large is outgrown by `required`, which the last step takes.
        let largest_half = self.int32_literal((i32::MAX - 1) / 2);
        let half = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntMin.signature(),
            &[capacity.0, largest_half.0],
            half.0,
        );
        let doubled = self.add_items(half, half);
        let minimum = self.int32_literal(4);
        let larger = self.int32_temporary();
        self.abi_extern(
            KnownExtern::MathfMax.signature(),
            &[doubled.0, minimum.0],
            larger.0,
        );
        let chosen = self.int32_temporary();
        self.abi_extern(
            KnownExtern::MathfMax.signature(),
            &[larger.0, required.0],
            chosen.0,
        );
        self.abi_extern(
            &typeudon_externs::signature(
                &result.payload.udon_type(),
                "ctor",
                &["SystemInt32"],
                &result.payload.udon_type(),
            ),
            &[chosen.0],
            result.payload.slot,
        );
        let zero = self.int32_literal(0);
        self.copy_backing_range(current.payload, result.payload, None, zero, length);
        if let Some((current, result)) = current.presence.zip(result.presence) {
            self.abi_extern(
                &typeudon_externs::signature(
                    &result.udon_type(),
                    "ctor",
                    &["SystemInt32"],
                    &result.udon_type(),
                ),
                &[chosen.0],
                result.slot,
            );
            self.copy_backing_range(current, result, None, zero, length);
        }
    }
    /// Growth is rare and large, so every growing site of one element kind shares a single copy
    /// of it, reached through the same address-and-jump convention as the shared initializer.
    fn call_grow_routine(
        &mut self,
        array: ArrayDescriptor,
        current: ArrayStorage,
        result: ArrayStorage,
        length: integer::Int32Value,
        required: integer::Int32Value,
        capacity: integer::Int32Value,
    ) {
        let lean =
            self.presence_is_dynamic(array) || self.presence_free(array.element, array.density);
        let index = match self
            .buffer
            .routines
            .iter()
            .position(|routine| routine.element == array.element && routine.lean == lean)
        {
            Some(index) => index,
            None => {
                let length = self.int32_temporary();
                let required = self.int32_temporary();
                let capacity = self.int32_temporary();
                let current = ArrayStorage {
                    payload: self.backing_slot(array.element),
                    presence: (!lean).then(|| self.backing_slot(slot_state_kind(array.element))),
                };
                let result = ArrayStorage {
                    payload: self.backing_slot(array.element),
                    presence: (!lean).then(|| self.backing_slot(slot_state_kind(array.element))),
                };
                let label = self.label();
                let return_address = self.address_slot();
                let start = self.buffer.code.len();
                self.grow_array_storage(current, result, length, required, capacity);
                let code = self.buffer.code.drain(start..).collect();
                self.buffer.routines.push(OutlinedRoutine {
                    element: array.element,
                    lean,
                    label,
                    return_address,
                    code,
                    slots: [
                        length.0,
                        required.0,
                        capacity.0,
                        current.payload.slot,
                        current.presence.map_or(length.0, |presence| presence.slot),
                        result.payload.slot,
                        result.presence.map_or(length.0, |presence| presence.slot),
                    ],
                });
                self.buffer.routines.len() - 1
            }
        };
        let [
            routine_length,
            routine_required,
            routine_capacity,
            from_payload,
            from_presence,
            to_payload,
            to_presence,
        ] = self.buffer.routines[index].slots;
        let (label, return_address) = {
            let routine = &self.buffer.routines[index];
            (routine.label, routine.return_address)
        };
        self.copy(length.0, routine_length);
        self.copy(required.0, routine_required);
        self.copy(capacity.0, routine_capacity);
        self.copy(current.payload.slot, from_payload);
        if let Some(presence) = current.presence {
            self.copy(presence.slot, from_presence);
        }
        let continuation = self.label();
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: continuation,
        });
        self.copy(address, return_address);
        self.buffer.code.push(Instruction::Jump(label));
        self.mark(&continuation);
        self.copy(to_payload, result.payload.slot);
        self.set_descriptor_cell(array, 0, result.payload.slot);
        if let Some(presence) = result.presence {
            self.copy(to_presence, presence.slot);
            self.set_descriptor_cell(array, 2, presence.slot);
        }
    }
    fn ensure_array_capacity(
        &mut self,
        array: ArrayDescriptor,
        length: integer::Int32Value,
        required: integer::Int32Value,
    ) -> Result<ArrayStorage> {
        let dynamic = self.presence_is_dynamic(array);
        let current = if dynamic {
            self.array_storage_without_presence(array)
        } else {
            self.array_storage(array)?
        };
        let capacity = self.int32_temporary();
        self.abi_extern(
            &typeudon_externs::signature(
                &current.payload.udon_type(),
                "get_Length",
                &[],
                "SystemInt32",
            ),
            &[current.payload.slot],
            capacity.0,
        );
        let enough = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[capacity.0, required.0],
            enough.slot,
        );
        // Why the new backing arrays are written back into the cells that held the old ones: the
        // storage that follows the check is then the same cells on both paths, so a loop that
        // pushes keeps them in those cells and no copy joins the two paths.
        let grow = self.label();
        let end = self.label();
        self.push(enough.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(grow));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&grow);
        if self.mode.outlined && self.optimize_number_inputs && !self.sliced() {
            self.call_grow_routine(array, current, current, length, required, capacity);
        } else {
            let fresh = ArrayStorage {
                payload: self.backing_slot(array.element),
                presence: current.presence.map(|cell| self.backing_slot(cell.element)),
            };
            self.grow_array_storage(current, fresh, length, required, capacity);
            self.set_descriptor_cell(array, 0, fresh.payload.slot);
            self.copy(fresh.payload.slot, current.payload.slot);
            if let (Some(fresh), Some(current)) = (fresh.presence, current.presence) {
                self.set_descriptor_cell(array, 2, fresh.slot);
                self.copy(fresh.slot, current.slot);
            }
        }
        if dynamic {
            self.grow_dynamic_presence(array, current.payload, length);
        }
        self.mark(&end);
        Ok(current)
    }
    /// Gives the flags of an array of unknown layout the capacity its grown elements have. Why
    /// only where the array keeps flags: the cell is null for a flag-free one, which has none to
    /// grow.
    fn grow_dynamic_presence(
        &mut self,
        array: ArrayDescriptor,
        grown: ArrayBacking,
        length: integer::Int32Value,
    ) {
        let cell = self.descriptor_presence(array);
        let null = self.null_object();
        let flag_free = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cell.slot, null],
            flag_free.slot,
        );
        let end = self.label();
        let flagged = self.label();
        self.push(flag_free.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(flagged));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&flagged);
        let capacity = self.int32_temporary();
        self.abi_extern(
            &typeudon_externs::signature(&grown.udon_type(), "get_Length", &[], "SystemInt32"),
            &[grown.slot],
            capacity.0,
        );
        let fresh = self.backing_slot(ArrayElementKind::Scalar(ScalarKind::Boolean));
        self.abi_extern(
            KnownExtern::BooleanArrayCtor.signature(),
            &[capacity.0],
            fresh.slot,
        );
        let zero = self.int32_literal(0);
        self.copy_backing_range(cell, fresh, Some(zero), zero, length);
        self.set_descriptor_cell(array, 2, fresh.slot);
        self.mark(&end);
    }
    /// Copies `length` cells of `source` starting at `source_start` (or 0) into `destination`
    /// starting at `offset`, in one `SystemArray.Copy`. The payload of a cell whose presence flag is
    /// false is never read, so it is copied along with the rest instead of being skipped cell by
    /// cell. The destination is a fresh array, the unused tail of the one it extends, or `unshift`'s
    /// overlapping shift within the same backing, which `SystemArray.Copy` copies through a
    /// temporary.
    pub(super) fn copy_backing_range(
        &mut self,
        source: ArrayBacking,
        destination: ArrayBacking,
        source_start: Option<integer::Int32Value>,
        offset: integer::Int32Value,
        length: integer::Int32Value,
    ) {
        let start = source_start.unwrap_or_else(|| self.int32_literal(0));
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[source.slot, start.0, destination.slot, offset.0, length.0],
        );
    }
    /// Converts the first `length` Singles of `source` into `destination` from `offset` on. Why
    /// not the block copy of `copy_backing_range`: it names no conversion between element types.
    fn widen_backing_range(
        &mut self,
        source: ArrayBacking,
        destination: ArrayBacking,
        offset: integer::Int32Value,
        length: integer::Int32Value,
    ) -> Result<()> {
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        self.copy(zero.0, index.0);
        let head = self.label();
        let end = self.label();
        self.mark(&head);
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let element = self.temporary(ScalarKind::Single);
        self.abi_extern(
            &typeudon_externs::signature(
                "SystemSingleArray",
                "Get",
                &["SystemInt32"],
                "SystemSingle",
            ),
            &[source.slot, index.0],
            element.slot,
        );
        let widened = self.widen_single(element);
        let target = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[offset.0, index.0],
            target.0,
        );
        self.abi_void(
            &typeudon_externs::signature(
                "SystemDoubleArray",
                "Set",
                &["SystemInt32", "SystemDouble"],
                "SystemVoid",
            ),
            &[destination.slot, target.0, widened.slot],
        );
        let one = self.int32_literal(1);
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        Ok(())
    }
    pub(super) fn extend_sparse_array(
        &mut self,
        array: ArrayDescriptor,
        index: integer::Int32Value,
    ) -> Result<()> {
        let length = self.array_logical_length(array);
        // Why `index >= length` and not `index + 1 > length`: the sum is formed in a Double and
        // converted back with a check, which a write inside the length need not pay for.
        let grows = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[index.0, length.0],
            grows.slot,
        );
        let end = self.label();
        self.push(grows.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let original = self.int32_number(index);
        self.grow_to_index(array, length, index, original)?;
        self.mark(&end);
        Ok(())
    }
    /// `original` is the exact Double view of `index`. Use it directly
    /// for the checked successor so neither Int32 addition nor an extra
    /// round trip through Double is needed.
    pub(super) fn grow_to_index(
        &mut self,
        array: ArrayDescriptor,
        length: integer::Int32Value,
        index: integer::Int32Value,
        original: ScalarValue,
    ) -> Result<()> {
        let one = self.number_literal(1.0);
        let required = self.checked_length_sum(original, one);
        self.record_growth(length, index);
        self.ensure_array_capacity(array, length, required)?;
        self.set_descriptor_cell(array, 1, required.0);
        Ok(())
    }
    /// Records a store at `index` that leaves positions between `length` and itself empty.
    /// Why any array and not only the ones whose reads ask: a copy takes the holes with it.
    fn record_growth(&mut self, length: integer::Int32Value, index: integer::Int32Value) {
        let Some(grown) = self.grown_cell else {
            return;
        };
        let beyond = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreater.signature(),
            &[index.0, length.0],
            beyond.slot,
        );
        let appends = self.label();
        self.push(beyond.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(appends));
        let grew = self.literal(ScalarKind::Boolean, "true".into());
        self.copy(grew.slot, grown);
        self.mark(&appends);
    }
    pub(super) fn append_array_values(
        &mut self,
        array: ArrayDescriptor,
        values: &[Value],
    ) -> Result<integer::Int32Value> {
        let length = self.array_logical_length(array);
        if values.is_empty() {
            return Ok(length);
        }
        let count = self.int32_literal(
            i32::try_from(values.len()).context("too many items for an Int32 count or index")?,
        );
        let required = if values.len() <= MAX_CHEAP_ITEMS {
            self.add_items(length, count)
        } else {
            self.extended_length(length, count)
        };
        let storage = self.ensure_array_capacity(array, length, required)?;
        for (offset, value) in values.iter().enumerate() {
            let index = if offset == 0 {
                length
            } else {
                let offset = self.int32_literal(
                    i32::try_from(offset).context("too many items for an Int32 count or index")?,
                );
                let index = self.int32_temporary();
                self.abi_extern(
                    KnownExtern::IntAdd.signature(),
                    &[length.0, offset.0],
                    index.0,
                );
                index
            };
            self.store_array_element_into(
                ArrayElement {
                    array,
                    index,
                    proven_present: false,
                    inside: false,
                    appends: false,
                },
                Some(storage),
                *value,
            )?;
        }
        self.set_descriptor_cell(array, 1, required.0);
        Ok(required)
    }
    /// `array.unshift(...items)`: the existing elements and their presence flags move up by the
    /// number of items, which are stored in front in the order given; the new length is returned.
    pub(crate) fn array_unshift(
        &mut self,
        receiver: Value,
        values: &[Value],
    ) -> Result<ScalarValue> {
        let array = ArrayDescriptor::from_value(receiver)?;
        let values = &self.widen_all(values, array.element)?;
        let admitted = array.admitted();
        for value in values {
            if let Some(failure) = store_fit::array_failure(value.ty, admitted) {
                match failure {
                    store_fit::ArrayFailure::NumberForSingle => {
                        super::super::nullable::reject_number_for_single(admitted, value.ty)?;
                    }
                    store_fit::ArrayFailure::WidthSubtyping => {
                        return Err(crate::refusals::width_subtyping(
                            crate::refusals::RuleId::WidthSubtyping,
                            value.ty,
                            admitted,
                        ));
                    }
                    store_fit::ArrayFailure::DoesNotFit => {
                        return Err(store_fit::StoreMismatch::ArrayUnshift.error());
                    }
                }
            }
        }
        let length = self.array_logical_length(array);
        if values.is_empty() {
            return Ok(self.int32_number(length));
        }
        let count = self.int32_literal(
            i32::try_from(values.len()).context("too many items for an Int32 count or index")?,
        );
        let required = self.extended_length(length, count);
        self.ensure_array_capacity(array, length, required)?;
        let zero = self.int32_literal(0);
        self.with_present_backings(array, |this, backing| {
            this.copy_backing_range(backing, backing, Some(zero), count, length);
        })?;
        for (position, value) in values.iter().enumerate() {
            let index = self.int32_literal(
                i32::try_from(position).context("too many items for an Int32 count or index")?,
            );
            self.store_array_element(
                ArrayElement {
                    array,
                    index,
                    proven_present: false,
                    inside: false,
                    appends: false,
                },
                *value,
            )?;
        }
        self.set_descriptor_cell(array, 1, required.0);
        Ok(self.int32_number(required))
    }
    /// Appends the flags of a source of unknown layout: its own where it keeps them, and all set
    /// where it keeps none, which is to say every position inside its length is present.
    fn spread_dynamic_presence(
        &mut self,
        source: ArrayDescriptor,
        backing: ArrayBacking,
        length: integer::Int32Value,
        source_length: integer::Int32Value,
    ) {
        let cell = self.descriptor_presence(source);
        let null = self.null_object();
        let flag_free = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cell.slot, null],
            flag_free.slot,
        );
        let end = self.label();
        let flagged = self.label();
        self.push(flag_free.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(flagged));
        self.mark_existing_range(backing, length, source_length);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&flagged);
        self.copy_backing_range(cell, backing, None, length, source_length);
        self.mark(&end);
    }
    /// Appends a source to a destination whose layout is known at run time only. The destination
    /// keeps flags once a source that has them is appended, and keeps them for every position
    /// before it, which were present.
    fn spread_into_dynamic(
        &mut self,
        source: ArrayDescriptor,
        static_cell: Option<ArrayBacking>,
        destination: ArrayDescriptor,
        payload: ArrayBacking,
        (length, source_length): (integer::Int32Value, integer::Int32Value),
    ) {
        let null = self.null_object();
        let end = self.label();
        let flagged = self.label();
        let source_cell = match static_cell {
            Some(cell) => Some(cell),
            None if self.presence_is_dynamic(source) => Some(self.descriptor_presence(source)),
            None => None,
        };
        let Some(source_cell) = source_cell else {
            // A flag-free source has an element at every position.
            self.mark_dynamic_range(destination, length, source_length);
            return;
        };
        if static_cell.is_none() {
            let flag_free = self.temporary(ScalarKind::Boolean);
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[source_cell.slot, null],
                flag_free.slot,
            );
            self.push(flag_free.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(flagged));
            self.mark_dynamic_range(destination, length, source_length);
            self.buffer.code.push(Instruction::Jump(end));
        }
        self.mark(&flagged);
        let cell = self.descriptor_presence(destination);
        let missing = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cell.slot, null],
            missing.slot,
        );
        let present = self.label();
        self.push(missing.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        let capacity = self.int32_temporary();
        self.abi_extern(
            &typeudon_externs::signature(&payload.udon_type(), "get_Length", &[], "SystemInt32"),
            &[payload.slot],
            capacity.0,
        );
        let created = self.backing_slot(ArrayElementKind::Scalar(ScalarKind::Boolean));
        self.abi_extern(
            KnownExtern::BooleanArrayCtor.signature(),
            &[capacity.0],
            created.slot,
        );
        self.mark_all_present(created.slot, length);
        self.set_descriptor_cell(destination, 2, created.slot);
        self.mark(&present);
        let cell = self.descriptor_presence(destination);
        self.copy_backing_range(source_cell, cell, None, length, source_length);
        self.mark(&end);
    }
    /// Marks a range present in the flags of a destination of unknown layout where it keeps any.
    pub(super) fn mark_dynamic_range(
        &mut self,
        destination: ArrayDescriptor,
        start: integer::Int32Value,
        count: integer::Int32Value,
    ) {
        let cell = self.descriptor_presence(destination);
        let null = self.null_object();
        let flag_free = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cell.slot, null],
            flag_free.slot,
        );
        let end = self.label();
        let flagged = self.label();
        self.push(flag_free.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(flagged));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&flagged);
        self.mark_existing_range(cell, start, count);
        self.mark(&end);
    }
    pub(super) fn append_array_spread(
        &mut self,
        source: ArrayDescriptor,
        destination: ArrayDescriptor,
    ) -> Result<()> {
        let source_length = self.array_logical_length(source);
        let length = self.array_logical_length(destination);
        let required = self.extended_length(length, source_length);
        let backing = self.ensure_array_capacity(destination, length, required)?;
        let dynamic = self.presence_is_dynamic(source);
        let source_array = source;
        let source = if dynamic {
            self.array_storage_without_presence(source)
        } else {
            self.array_storage(source)?
        };
        if source_array.element == destination.element
            || source_array
                .element
                .tagged_slot_view_into(destination.element)
        {
            self.copy_backing_range(source.payload, backing.payload, None, length, source_length);
        } else if source_array.element.widens_into(destination.element) {
            self.widen_backing_range(source.payload, backing.payload, length, source_length)?;
        } else if let Some(to) = store_fit::mixed_adaptation(
            store_fit::array_admitted_type(source_array.element, ArrayDensity::Dense),
            destination.element.value_type(),
        )
        .filter(|to| !to.nullable())
        {
            // A block copy cannot create the tag and payload pair. The spread has
            // proved every scalar present, so box it before the next operand runs.
            // Why a source of nullable elements is refused below: each is read here as present.
            self.each_index(source_length, |this, index| {
                let element = ArrayElement {
                    array: source_array,
                    index,
                    proven_present: true,
                    inside: true,
                    appends: false,
                };
                let value = this.load_array_element(element);
                let boxed = this.mixed_box(value, to)?;
                let target = this.int32_temporary();
                this.abi_extern(
                    KnownExtern::IntAdd.signature(),
                    &[length.0, index.0],
                    target.0,
                );
                this.store_present_payload(
                    ArrayElement {
                        array: destination,
                        index: target,
                        ..element
                    },
                    Some(backing),
                    boxed,
                )
            })?;
        } else {
            let rule = crate::refusals::RuleId::ArraySpreadElementKind;
            return Err(crate::refusals::reject(
                rule,
                format_args!("{}", rule.rule().text),
            ));
        }
        match (source.presence, backing.presence) {
            _ if self.presence_is_dynamic(destination) => self.spread_into_dynamic(
                source_array,
                (!dynamic).then_some(source.presence).flatten(),
                destination,
                backing.payload,
                (length, source_length),
            ),
            _ if dynamic => match backing.presence {
                Some(backing) => {
                    self.spread_dynamic_presence(source_array, backing, length, source_length)
                }
                // A source that keeps flags may have absent elements, which the
                // result must have a representation for.
                None => return self.lean_violation(),
            },
            (Some(source), Some(backing)) => {
                self.copy_backing_range(source, backing, None, length, source_length);
            }
            // Why: a flag-free source has an element at every position, which the flags of the
            // destination, all unset past its length, must say.
            (None, Some(backing)) => self.mark_existing_range(backing, length, source_length),
            (Some(_), None) if !self.mode.validating => return self.lean_violation(),
            _ => {}
        }
        self.set_descriptor_cell(destination, 1, required.0);
        Ok(())
    }
}
