use super::*;
use crate::slice::IndexMode;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    pub(crate) fn array_splice(&mut self, receiver: Value, arguments: &[Value]) -> Result<Value> {
        let array = ArrayDescriptor::from_value(receiver)?;
        let inserted = &self.widen_all(arguments.get(2..).unwrap_or_default(), array.element)?;
        let admitted = array.admitted();
        for value in inserted {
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
                        return Err(store_fit::StoreMismatch::ArraySplice.error());
                    }
                }
            }
        }
        // Argument evaluation is complete before the length is read. Rebuilding
        // only the indexed storage preserves aliases and non-index properties.
        let length = self.array_length(array);
        let zero = self.number_literal(0.0);
        let start = self.index_endpoint(
            arguments.first().copied(),
            zero,
            length,
            IndexMode::Relative,
        )?;
        let remaining = self.scalar_binary(BinaryOperator::Subtraction, length, start)?;
        let count = if arguments.len() == 1 {
            remaining
        } else {
            self.index_endpoint(
                arguments.get(1).copied(),
                zero,
                remaining,
                IndexMode::Clamped,
            )?
        };
        let inserted_count = self.number_literal(f64::from(
            i32::try_from(inserted.len()).context("too many items for an Int32 count or index")?,
        ));
        let retained = self.scalar_binary(BinaryOperator::Subtraction, length, count)?;
        let new_length = self.scalar_binary(BinaryOperator::Addition, retained, inserted_count)?;
        // Match push's checked physical allocation limit; this value is not
        // yet a proven Int32 and must never wrap on an oversized allocation.
        let checked_length = self.int32_temporary();
        self.abi_extern(
            KnownExtern::DoubleToInt.signature(),
            &[new_length.slot],
            checked_length.0,
        );
        let new_length = checked_length;
        let tail_start = self.scalar_binary(BinaryOperator::Addition, start, count)?;
        let tail_count = self.scalar_binary(BinaryOperator::Subtraction, length, tail_start)?;
        let tail_offset = self.scalar_binary(BinaryOperator::Addition, start, inserted_count)?;
        let start = self.bounded_int32(start);
        let count = self.bounded_int32(count);
        let tail_start = self.bounded_int32(tail_start);
        let tail_count = self.bounded_int32(tail_count);
        let tail_offset = self.bounded_int32(tail_offset);
        let zero = self.int32_literal(0);

        let mut removed = self.allocate(ValueType::array(array.element));
        removed.array_density = array.density;
        let removed_array = ArrayDescriptor::from_value(removed)?;
        self.initialize_array(removed_array, count);
        let mut replacement = self.allocate(ValueType::array(array.element));
        replacement.array_density = array.density;
        let replacement_array = ArrayDescriptor::from_value(replacement)?;
        self.initialize_array(replacement_array, new_length);
        let dynamic = self.presence_is_dynamic(array);
        let (source, removed_storage, replacement_storage) = if dynamic {
            (
                self.array_storage_without_presence(array),
                self.array_storage_without_presence(removed_array),
                self.array_storage_without_presence(replacement_array),
            )
        } else {
            (
                self.array_storage(array)?,
                self.array_storage(removed_array)?,
                self.array_storage(replacement_array)?,
            )
        };
        if dynamic {
            self.copy_dynamic_presence(array, removed_array, (start, zero, count), count);
            self.copy_dynamic_presence(array, replacement_array, (zero, zero, start), new_length);
            self.copy_dynamic_presence(
                array,
                replacement_array,
                (tail_start, tail_offset, tail_count),
                new_length,
            );
        }
        self.splice_copy(source, removed_storage, start, zero, count);
        self.splice_copy(source, replacement_storage, zero, zero, start);
        self.splice_copy(
            source,
            replacement_storage,
            tail_start,
            tail_offset,
            tail_count,
        );
        for (offset, value) in inserted.iter().enumerate() {
            let offset = self.int32_literal(
                i32::try_from(offset).context("too many items for an Int32 count or index")?,
            );
            let index = self.int32_temporary();
            self.abi_extern(
                KnownExtern::IntAdd.signature(),
                &[start.0, offset.0],
                index.0,
            );
            self.store_array_element(
                ArrayElement {
                    array: replacement_array,
                    index,
                    proven_present: false,
                    inside: false,
                    appends: false,
                },
                *value,
            )?;
        }
        self.set_descriptor_cell(array, 0, replacement_storage.payload.slot);
        if let Some(presence) = replacement_storage.presence {
            self.set_descriptor_cell(array, 2, presence.slot);
        } else if dynamic {
            let presence = self.descriptor_presence(replacement_array);
            self.set_descriptor_cell(array, 2, presence.slot);
        }
        self.set_descriptor_cell(array, 1, new_length.0);
        Ok(removed)
    }

    fn splice_copy(
        &mut self,
        source: ArrayStorage,
        target: ArrayStorage,
        start: integer::Int32Value,
        offset: integer::Int32Value,
        count: integer::Int32Value,
    ) {
        self.copy_backing_range(source.payload, target.payload, Some(start), offset, count);
        if let Some((source, target)) = source.presence.zip(target.presence) {
            self.copy_backing_range(source, target, Some(start), offset, count);
        }
    }
}

impl Emitter<'_> {
    /// `xs.splice(start)` whose result is unused: the removed elements are dead, so the array
    /// keeps its backing storage and only its length drops to `start`. Why only an array without a
    /// presence cell: a flag left set above the length would make a later hole look present.
    /// `None` leaves the call to `array_splice`.
    pub(crate) fn array_truncate(&mut self, receiver: Value, start: Value) -> Result<Option<()>> {
        let array = ArrayDescriptor::from_value(receiver)?;
        // Why not for an array of unknown layout: it may keep flags, which the splice settles.
        if self.presence_is_dynamic(array) || self.array_presence_cell(array)?.is_some() {
            return Ok(None);
        }
        // Why the zero start directly: `splice(0)` (and the `xs.length = 0` this lowering shares)
        // drops every element, so the clamped endpoint is zero without reading the length or
        // asking `index_endpoint` to convert a literal it already knows.
        let zero_start = start.ty == ValueType::UNDEFINED
            || (start.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
                && !start.ty.null
                && self
                    .proof
                    .known_numbers
                    .get(&start.slot())
                    .is_some_and(|bits| f64::from_bits(*bits) == 0.0));
        if zero_start {
            let zero = self.int32_literal(0);
            self.set_descriptor_cell(array, 1, zero.0);
            return Ok(Some(()));
        }
        let length = self.array_length(array);
        let zero = self.number_literal(0.0);
        let new_length = self.index_endpoint(Some(start), zero, length, IndexMode::Relative)?;
        let bounded = self.bounded_int32(new_length);
        self.set_descriptor_cell(array, 1, bounded.0);
        Ok(Some(()))
    }
}
