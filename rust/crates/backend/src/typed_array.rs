use super::*;
use typeudon_analysis::fault_contracts;
use typeudon_externs::KnownExtern;
use typeudon_externs::{Class, Element, ExternId, Ty};
use typeudon_hir::literals::{NegativeZero, int32_value};

fn array_type(kind: hir::TypedArrayKind) -> &'static str {
    match kind {
        hir::TypedArrayKind::Uint8 => "SystemByteArray",
        hir::TypedArrayKind::Int32 => "SystemInt32Array",
        hir::TypedArrayKind::Uint16 => "SystemUInt16Array",
        hir::TypedArrayKind::Uint32 => "SystemUInt32Array",
        hir::TypedArrayKind::Uint16Wide => "SystemInt32Array",
        hir::TypedArrayKind::Int8 => "SystemInt32Array",
        hir::TypedArrayKind::Uint8Clamped => "SystemByteArray",
        hir::TypedArrayKind::Float32 => "SystemSingleArray",
        hir::TypedArrayKind::Float64 => "SystemDoubleArray",
    }
}

fn element_type(kind: hir::TypedArrayKind) -> &'static str {
    match kind {
        hir::TypedArrayKind::Uint8 => "SystemByte",
        hir::TypedArrayKind::Int32 => "SystemInt32",
        hir::TypedArrayKind::Uint16 => "SystemUInt16",
        hir::TypedArrayKind::Uint32 => "SystemUInt32",
        hir::TypedArrayKind::Uint16Wide => "SystemInt32",
        hir::TypedArrayKind::Int8 => "SystemInt32",
        hir::TypedArrayKind::Uint8Clamped => "SystemByte",
        hir::TypedArrayKind::Float32 => "SystemSingle",
        hir::TypedArrayKind::Float64 => "SystemDouble",
    }
}

/// The number of values of an unsigned element kind that `byte_coalesce` narrows.
fn narrow_modulus(kind: hir::TypedArrayKind) -> f64 {
    unsigned_modulus(kind).unwrap_or(256.0)
}
/// The modulus of ToUint8, ToUint16 or ToUint32, the unsigned kinds that wrap a Number by remainder.
fn unsigned_modulus(kind: hir::TypedArrayKind) -> Option<f64> {
    match kind {
        hir::TypedArrayKind::Uint8 => Some(256.0),
        hir::TypedArrayKind::Uint16 | hir::TypedArrayKind::Uint16Wide => Some(65536.0),
        hir::TypedArrayKind::Uint32 => Some(4294967296.0),
        hir::TypedArrayKind::Int32
        | hir::TypedArrayKind::Int8
        | hir::TypedArrayKind::Uint8Clamped
        | hir::TypedArrayKind::Float32
        | hir::TypedArrayKind::Float64 => None,
    }
}

/// Refuses a length known at compile time that would make an array longer than the longest
/// supported one. Why none above `i32::MAX`: no array is made there, the allocation error that
/// Node raises for such a length is raised at run time.
pub(super) fn refuse_unsupported_length(
    known: Option<f64>,
    range: Option<integer_range::Range>,
) -> Result<()> {
    let longest = typeudon_analysis::integer_ranges::LONGEST_ARRAY;
    let beyond = i64::from(longest) + 1..=i64::from(i32::MAX);
    let known_beyond = known.is_some_and(|n| beyond.contains(&(n.trunc() as i64)));
    if known_beyond || range.is_some_and(|range| beyond.contains(&range.min)) {
        return Err(crate::refusals::reject(
            crate::refusals::RuleId::AnArrayLongerThanSupported,
            format_args!("an array of more than {longest} elements is not supported"),
        ));
    }
    Ok(())
}

fn element_ty(kind: hir::TypedArrayKind) -> Ty {
    Ty::from_heap_name(element_type(kind)).expect("a typed array element is a System scalar")
}

fn element_class(kind: hir::TypedArrayKind) -> Element {
    match element_ty(kind) {
        Ty::Scalar(scalar) => Element::Scalar(scalar),
        _ => unreachable!("a typed array element is a System scalar"),
    }
}

fn constructor_signature(kind: hir::TypedArrayKind) -> String {
    ExternId::array_new(element_class(kind)).signature()
}

pub(super) fn length_signature(kind: hir::TypedArrayKind) -> String {
    ExternId::new(
        Class::Array(element_class(kind)),
        "get_Length",
        &[],
        Ty::INT32,
    )
    .signature()
}

#[derive(Clone, Copy)]
pub(super) struct TypedArrayPlace {
    kind: hir::TypedArrayKind,
    array: SlotId,
    index: ScalarValue,
    /// The index is never a finite fraction, so the bounds tests leave only integers.
    integral: bool,
    /// The index is never below zero, so only the length test can reject it.
    nonnegative: bool,
    /// The index is proven inside the array, so no test is left.
    inside: bool,
    /// The array's length, already a Number.
    length: Option<ScalarValue>,
    /// The same length as an Int32 cell, kept only for an index the range proof keeps in Int32.
    int32_length: Option<SlotId>,
    /// Carried by the place because the store receives only the evaluated value, while the range
    /// is known for the value's expression.
    pub(super) stored: Option<integer_range::Range>,
}

impl Emitter<'_> {
    pub(super) fn typed_array_slot(&mut self, kind: hir::TypedArrayKind) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__typed_array_{}", slot.0),
            ty: array_type(kind).into(),
            initializer: None,
        });
        slot
    }
    /// `element ?? fallback` where the element is a byte read and the fallback an integer a byte
    /// holds: the merge is a Byte cell, and its Double view is remembered so that a store into a
    /// byte array can store the cell. Why not `int32_coalesce`: the cell would have to be widened
    /// to Int32 and narrowed again by a copy that only moves a byte.
    pub(super) fn byte_coalesce(
        &mut self,
        left: Value,
        right: Value,
        right_code: &[Instruction],
    ) -> Result<Option<Value>> {
        let Some((payload, element, kind)) = self.mode.byte_element.take() else {
            return Ok(None);
        };
        let numbers = ValueType::plain(ScalarKind::Number);
        // Why only copies into the fallback's own slot are dropped: they materialize the constant,
        // which nothing reads once the merge below holds it as a cell. A copy into another slot
        // is a write (`y = 7` as the fallback) that must still run, and other code carries labels
        // and relocations.
        let own = right.plain().ok().map(|number| number.slot);
        let copies_only = right_code.len().is_multiple_of(3)
            && right_code.chunks(3).all(|copy| {
                matches!(
                    copy,
                    [Instruction::Push(_), Instruction::Push(destination), Instruction::Copy]
                        if Some(*destination) == own
                )
            });
        if !copies_only || left.payload != Some(payload) || left.ty.present() != numbers {
            return Ok(None);
        }
        let Some(fallback) = right
            .plain()
            .ok()
            .and_then(|number| self.known_number(number))
            .filter(|number| {
                number.fract() == 0.0
                    && (0.0..narrow_modulus(kind)).contains(number)
                    && number.is_sign_positive()
            })
        else {
            return Ok(None);
        };
        let cell = self.element_slot(kind);
        let fallback_cell = self.element_slot(kind);
        self.buffer.heap[fallback_cell.0].initializer = Some((fallback as u32).to_string());
        let use_right = self.out_of_range_label();
        let end = self.label();
        let present = self.is_present(left);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(use_right));
        self.copy(element, cell);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&use_right);
        self.copy(fallback_cell, cell);
        self.mark(&end);
        let number = self.temporary(ScalarKind::Number);
        self.abi_extern(
            &ExternId::convert(Ty::DOUBLE, element_ty(kind)).signature(),
            &[cell],
            number.slot,
        );
        // Why no `byte_copy` for Uint32: its Int32 view would be `Convert.ToInt32(UInt32)`, which
        // throws above `i32::MAX`.
        if kind == hir::TypedArrayKind::Uint32 {
            self.slots.views.record_uint32(number.slot, cell);
        } else {
            self.mode.byte_copy.push((number.slot, cell, kind));
        }
        Ok(Some(number.into()))
    }
    /// Registers the Int32 view of the Double that `byte_coalesce` made, at the first consumer that
    /// reads an Int32. Why not at the merge: a consumer of the Double would then pay a widening and
    /// a conversion where one conversion was enough.
    pub(super) fn byte_int32_view(&mut self, number: ScalarValue) {
        let Some(&(double, cell, kind)) = self
            .mode
            .byte_copy
            .iter()
            .rev()
            .find(|(double, ..)| *double == number.slot)
        else {
            return;
        };
        if self.slots.views.int32_cell(double).is_some() {
            return;
        }
        // Why the cell itself: an element of the Int32 backing is already an Int32, and a cell
        // is written once per read, so no widening is left to do.
        if kind == hir::TypedArrayKind::Uint16Wide {
            self.slots.views.record_int32(double, cell);
            return;
        }
        let widened = self.int32_temporary();
        self.abi_extern(
            &ExternId::convert(Ty::INT32, element_ty(kind)).signature(),
            &[cell],
            widened.0,
        );
        self.slots.views.record_int32(double, widened.0);
    }
    fn element_slot(&mut self, kind: hir::TypedArrayKind) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__element_{}", slot.0),
            ty: element_type(kind).into(),
            initializer: Some(
                match kind {
                    hir::TypedArrayKind::Float32 => "00000000",
                    hir::TypedArrayKind::Float64 => "0000000000000000",
                    _ => "0",
                }
                .into(),
            ),
        });
        slot
    }
    fn typed_array_kind(value: Value) -> Result<hir::TypedArrayKind> {
        receivers::PresentCarrier::TypedArray.require_present(value.ty)?;
        let Some(PayloadKind::TypedArray(kind)) = value.ty.payload else {
            bail!("typed array receiver requires a typed array");
        };
        Ok(kind)
    }
    pub(super) fn typed_array_receiver(&self, value: Value) -> Result<SlotId> {
        Self::typed_array_kind(value)?;
        value
            .payload
            .ok_or_else(|| anyhow::anyhow!("typed array payload missing"))
    }
    pub(super) fn typed_array_construct(
        &mut self,
        kind: hir::TypedArrayKind,
        arguments: &[Value],
        range: Option<integer_range::Range>,
    ) -> Result<Value> {
        ensure!(
            arguments.len() == 1,
            "typed array requires one length argument"
        );
        let length = arguments[0].plain()?;
        ensure!(
            length.kind == ScalarKind::Number,
            "typed array length requires Number"
        );
        let known = self
            .proof
            .known_numbers
            .get(&length.slot)
            .map(|bits| f64::from_bits(*bits));
        refuse_unsupported_length(known, range)?;
        let (length, minimum) = if let Some(n) = known
            .and_then(|n| int32_value(n.trunc(), NegativeZero::Zero))
            .filter(|n| *n >= 0)
        {
            (self.int32_literal(n), n as usize)
        } else if known.is_some_and(f64::is_nan) {
            (self.int32_literal(0), 0)
        } else if range.is_some_and(integer_range::Range::array_length) {
            (self.bounded_int32(length), range.unwrap().min as usize)
        } else if self.mode.validating || self.mode.unreachable {
            (self.int32_literal(0), 0)
        } else {
            (self.runtime_typed_array_length(length)?, 0)
        };
        let mut value = self.allocate(ValueType::typed_array(kind));
        value.array_bounds = ArrayBounds::length(minimum);
        self.abi_extern(&constructor_signature(kind), &[length.0], value.slot());
        Ok(value)
    }
    /// `new Uint16Array([a, b])` and `Uint16Array.of(a, b)`: an array of exactly the arguments,
    /// each stored as an element store converts it, in source order.
    pub(super) fn typed_array_literal(
        &mut self,
        kind: hir::TypedArrayKind,
        arguments: &[Value],
    ) -> Result<Value> {
        let length = i32::try_from(arguments.len())?;
        let length_slot = self.int32_literal(length);
        let mut value = self.allocate(ValueType::typed_array(kind));
        value.array_bounds = ArrayBounds::length(arguments.len());
        self.abi_extern(&constructor_signature(kind), &[length_slot.0], value.slot());
        for (index, argument) in arguments.iter().enumerate() {
            let input = self.numeric_operand(*argument)?;
            let element = self.stored_element(kind, input, None)?;
            let index = self.int32_literal(index as i32);
            self.store_element(kind, value.slot(), index, element);
        }
        Ok(value)
    }
    pub(super) fn typed_array_length(&mut self, value: Value) -> Result<ScalarValue> {
        if let Some(length) = self.entry_length(value) {
            return Ok(length);
        }
        let length = self.typed_array_length_int32(value)?;
        Ok(self.int32_temporary_number(length))
    }
    /// The length a parameter array had at entry, as the Double that remembers its Int32 cell.
    fn entry_length(&mut self, value: Value) -> Option<ScalarValue> {
        let (cell, number) = *self.typed_array_lengths.get(&value.payload?)?;
        self.slots.views.record_int32(number.slot, cell);
        Some(number)
    }
    /// Reads the length of a typed array parameter once, so the reads and bounds tests in its body
    /// reuse it: a typed array never changes length, and the caller guarantees the parameter is
    /// not assigned. Returns what to put back when the function ends.
    pub(super) fn typed_array_length_entry(
        &mut self,
        storage: Value,
    ) -> Result<Option<EntryLength>> {
        let (Some(slot), true) = (storage.payload, self.optimize_number_inputs) else {
            return Ok(None);
        };
        if !present_typed_array(storage) {
            return Ok(None);
        }
        let before = self.buffer.code.len();
        let length = self.typed_array_length_int32(storage)?;
        // Why it cannot fault: the array is present, and the length of a typed array is read
        // without any other condition. Nothing then keeps the read when no body reads the length.
        if let Some(Instruction::Extern(signature, _)) = self.buffer.code[before..].last_mut() {
            *signature = std::mem::take(signature).proven_infallible();
        }
        let number = self.int32_temporary_number(length);
        let previous = self.typed_array_lengths.insert(slot, (length.0, number));
        Ok(Some((slot, previous)))
    }
    pub(super) fn typed_array_slice(
        &mut self,
        source: Value,
        arguments: &[Value],
        decided: &slice::Decided,
    ) -> Result<Value> {
        let kind = Self::typed_array_kind(source)?;
        typed_array_contract::require_typed_array_capability(kind)?;
        let source_slot = self.typed_array_receiver(source)?;
        let length = self.typed_array_length(source)?;
        let (start, count) = self.slice_bounds(length, arguments, decided)?;
        let result = self.allocate(ValueType::typed_array(kind));
        let destination = result.payload.context("missing typed-array slice slot")?;
        self.abi_extern(&constructor_signature(kind), &[count.0], destination);
        let zero = self.int32_literal(0);
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[source_slot, start.0, destination, zero.0, count.0],
        );
        Ok(result)
    }
    /// `target.set(source.subarray(begin, end), offset)`. The `RangeError` the specification
    /// requires for a negative offset or a source that does not fit is raised before any byte moves,
    /// and `SystemArray.Copy` moves the bytes as `memmove` does when both are one array.
    /// Whether the range analysis made every operand of `typed_array_set` a proven Int32, so that
    /// the copy needs no clamp and no `RangeError` test.
    pub(super) fn set_takes_fast_path(&self, arguments: &[Value], proven: &[bool]) -> bool {
        let operand_proven = |index: usize| {
            proven.get(index).copied().unwrap_or(false)
                && arguments[index].ty == ValueType::plain(ScalarKind::Number)
        };
        (1..3).all(|index| arguments[index].ty == ValueType::UNDEFINED || operand_proven(index))
            && (arguments[3].ty == ValueType::UNDEFINED || operand_proven(3))
    }
    /// With `count_given`, `arguments[2]` is the number of elements instead of the end of the range.
    pub(super) fn typed_array_set(
        &mut self,
        target: Value,
        arguments: &[Value],
        proven: &[bool],
        fits: bool,
        in_room: bool,
        count_given: bool,
    ) -> Result<()> {
        ensure!(
            fault_contracts::host_takes(HostCall::TypedArraySet, arguments.len()),
            "typed array set takes a source, a begin, an end and an offset"
        );
        let kind = Self::typed_array_kind(target)?;
        typed_array_contract::require_same_typed_array_source(target.ty, arguments[0].ty)?;
        typed_array_contract::require_typed_array_capability(kind)?;
        let target_slot = self.typed_array_receiver(target)?;
        let source_slot = self.typed_array_receiver(arguments[0])?;
        let operand_proven = |index: usize| {
            proven.get(index).copied().unwrap_or(false)
                && arguments[index].ty == ValueType::plain(ScalarKind::Number)
        };
        let bounds_proven = (1..3)
            .all(|index| arguments[index].ty == ValueType::UNDEFINED || operand_proven(index));
        if fits && bounds_proven && (arguments[3].ty == ValueType::UNDEFINED || operand_proven(3)) {
            // The analysis proved the range inside the source and the offset leaving room for it
            // in the target, so no clamp and no `RangeError` is left to test.
            let int32 = |value: integer::Int32Value| ScalarValue {
                slot: value.0,
                kind: ScalarKind::UdonInt,
            };
            let bound = |this: &mut Self, value: Value, default: integer::Int32Value| {
                if value.ty == ValueType::UNDEFINED {
                    Ok::<_, anyhow::Error>(default)
                } else {
                    Ok(this.bounded_int32(value.plain()?))
                }
            };
            let zero = self.int32_literal(0);
            let start = bound(self, arguments[1], zero)?;
            let offset;
            let count = if count_given {
                let count = self.bounded_int32(arguments[2].plain()?);
                offset = bound(self, arguments[3], zero)?;
                int32(count)
            } else {
                let source_length = self.typed_array_length_int32(arguments[0])?;
                let end = bound(self, arguments[2], source_length)?;
                offset = bound(self, arguments[3], zero)?;
                self.scalar_binary(BinaryOperator::Subtraction, int32(end), int32(start))?
            };
            self.abi_void(
                KnownExtern::ArrayCopyOffsets.signature(),
                &[source_slot, start.0, target_slot, offset.0, count.slot],
            );
            return Ok(());
        }
        let (start, count) = if bounds_proven {
            let source_length = self.typed_array_length_int32(arguments[0])?;
            self.nonnegative_slice_bounds(source_length, &arguments[1..3], &Default::default())?
        } else {
            let source_length = self.typed_array_length(arguments[0])?;
            self.slice_bounds(source_length, &arguments[1..3], &Default::default())?
        };
        let offset = if operand_proven(3) {
            self.bounded_int32(arguments[3].plain()?)
        } else {
            self.typed_array_set_offset(arguments[3])?
        };
        if in_room
            && bounds_proven
            && (arguments[3].ty == ValueType::UNDEFINED || operand_proven(3))
        {
            // The analysis proved the offset and the count the clamp leaves fit the target, so
            // the copy has no `RangeError` to test; the clamp above is the only part of the
            // range that was not already proved.
            self.abi_void(
                KnownExtern::ArrayCopyOffsets.signature(),
                &[source_slot, start.0, target_slot, offset.0, count.0],
            );
            return Ok(());
        }
        let target_length = self.typed_array_length_int32(target)?;
        let int32 = |value: integer::Int32Value| ScalarValue {
            slot: value.0,
            kind: ScalarKind::UdonInt,
        };
        let room = self.scalar_binary(
            BinaryOperator::Subtraction,
            int32(target_length),
            int32(count),
        )?;
        let fits = self.scalar_binary(BinaryOperator::LessEqualThan, int32(offset), room)?;
        let invalid = self.out_of_range_label();
        let done = self.label();
        self.push(fits.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[source_slot, start.0, target_slot, offset.0, count.0],
        );
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&invalid);
        self.typed_array_set_range_error()?;
        self.mark(&done);
        Ok(())
    }
    /// `slice_bounds` for a begin and an end that are each `undefined`, a constant or a proven
    /// non-negative Int32 number: nothing is left to normalise at run time but the clamp to the
    /// range, and the whole computation stays in Int32.
    pub(super) fn nonnegative_slice_bounds(
        &mut self,
        length: integer::Int32Value,
        values: &[Value],
        decided: &slice::Decided,
    ) -> Result<(integer::Int32Value, integer::Int32Value)> {
        let int32 = |value: integer::Int32Value| ScalarValue {
            slot: value.0,
            kind: ScalarKind::UdonInt,
        };
        let zero = self.int32_literal(0);
        let start =
            self.clamped_endpoint(values.first().copied(), zero, length, decided.inside(0))?;
        let end =
            self.clamped_endpoint(values.get(1).copied(), length, length, decided.inside(1))?;
        let count = self.scalar_binary(BinaryOperator::Subtraction, int32(end), int32(start))?;
        if decided.ordered || self.ordered_endpoints(values) {
            return Ok((start, integer::Int32Value(count.slot)));
        }
        let negative = self.scalar_binary(BinaryOperator::LessThan, count, int32(zero))?;
        let nonnegative = self.label();
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(nonnegative));
        self.copy(zero.0, count.slot);
        self.mark(&nonnegative);
        Ok((start, integer::Int32Value(count.slot)))
    }
    /// Whether the clamped end cannot be before the clamped start, whatever the length is: the
    /// start is 0, the end is the length, or two constants counted from one side are in order.
    fn ordered_endpoints(&self, values: &[Value]) -> bool {
        let omitted = |value: &Value| value.ty == ValueType::UNDEFINED;
        let Some(start) = values.first().filter(|start| !omitted(start)) else {
            return true;
        };
        let start = self.constant_position(*start);
        let Some(end) = values.get(1).filter(|end| !omitted(end)) else {
            return true;
        };
        start == Some(0)
            || matches!((start, self.constant_position(*end)), (Some(start), Some(end))
                if (start < 0) == (end < 0) && start <= end)
    }
    fn typed_array_set_range_error(&mut self) -> Result<()> {
        let message = self.literal(ScalarKind::String, "offset is out of bounds".into());
        let error = self.language_error("RangeError", message);
        self.capture_exception(error)?;
        self.raise()
    }
    /// ToIntegerOrInfinity of the offset, with `undefined` as 0. A negative offset or one past
    /// Int32 cannot fit in any array, so both are the `RangeError` of an offset out of bounds.
    fn typed_array_set_offset(&mut self, value: Value) -> Result<integer::Int32Value> {
        let zero = self.number_literal(0.0);
        if value.ty == ValueType::UNDEFINED {
            return Ok(self.bounded_int32(zero));
        }
        ensure!(
            value.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number)) && !value.ty.null,
            "typed array set offset requires an actual number or undefined"
        );
        let index = self.temporary(ScalarKind::Number);
        self.copy(zero.slot, index.slot);
        let ready = self.label();
        let invalid = self.out_of_range_label();
        if value.ty.undefined {
            let present = self.is_present(value);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(ready));
        }
        let input = value.present().plain()?;
        let integer = self.integer_or_infinity(input)?;
        self.copy(integer.slot, index.slot);
        let nonnegative = self.scalar_binary(BinaryOperator::GreaterEqualThan, index, zero)?;
        self.push(nonnegative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        let maximum = self.number_literal(f64::from(i32::MAX));
        let bounded = self.scalar_binary(BinaryOperator::LessEqualThan, index, maximum)?;
        self.push(bounded.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        self.buffer.code.push(Instruction::Jump(ready));
        self.mark(&invalid);
        self.typed_array_set_range_error()?;
        self.mark(&ready);
        Ok(self.bounded_int32(index))
    }
    pub(super) fn typed_array_length_int32(&mut self, value: Value) -> Result<integer::Int32Value> {
        if let Some((cell, _)) = value
            .payload
            .and_then(|payload| self.typed_array_lengths.get(&payload))
        {
            return Ok(integer::Int32Value(*cell));
        }
        let array = self.typed_array_receiver(value)?;
        let length = self.int32_temporary();
        self.abi_extern(
            &length_signature(Self::typed_array_kind(value)?),
            &[array],
            length.0,
        );
        Ok(length)
    }
    pub(super) fn typed_array_place(
        &mut self,
        value: Value,
        array_expression: &Expr,
        expression: &Expr,
    ) -> Result<TypedArrayPlace> {
        // When the array operand is a field read that loaded `value` last, the field's length cell
        // holds that array's length. The copy keeps it if the index or a stored value assigns the
        // field before the access, which still uses the array read first.
        // Why the relation is not gated on `optimize_number_inputs`: a `number[]` read is proved by
        // it in every mode, so a program accepted with `--optimize true` is accepted without.
        let inside = self.relation_inside(array_expression, expression)
            || self.within_known_length(array_expression, expression);
        let loaded = self.mode.loaded_typed_array_length.take();
        let entry = if inside {
            None
        } else {
            self.entry_length(value)
        };
        let int32_index = self.int32_fits(expression);
        let mut int32_length = None;
        let length = loaded
            .filter(|_| !inside)
            .filter(|(array, _)| {
                value.payload == Some(*array)
                    && matches!(
                        array_expression.kind,
                        ExprKind::Get {
                            target: FieldTarget::Object { .. },
                            ..
                        }
                    )
            })
            .map(|(_, (cell, int32_cell))| {
                let length = self.temporary(ScalarKind::Number);
                self.copy(cell, length.slot);
                if int32_index {
                    let copy = self.int32_temporary();
                    self.copy(int32_cell, copy.0);
                    int32_length = Some(copy.0);
                }
                length
            })
            .or(entry);
        let kind = Self::typed_array_kind(value)?;
        let array = self.typed_array_receiver(value)?;
        let index = self.expression(expression)?;
        // Nullish keys name ordinary properties, unlike numeric NaN indices.
        ensure!(
            index.ty == ValueType::plain(ScalarKind::Number),
            "typed array indices require a present Number"
        );
        let range = self
            .facts
            .integer_ranges
            .get(expression.id)
            .filter(|range| self.optimize_number_inputs && range.matches_type(index.ty));
        let integral = range.is_some();
        let nonnegative = range.is_some_and(|range| range.min >= 0);
        let index = index.plain()?;
        Ok(TypedArrayPlace {
            kind,
            array,
            index,
            integral: integral || inside,
            nonnegative: nonnegative || inside,
            inside,
            length,
            int32_length,
            stored: None,
        })
    }
    /// Whether the analyses put the index of a typed array read inside the array.
    fn within_known_length(&self, array: &Expr, index: &Expr) -> bool {
        // Why not gated on `optimize_number_inputs`: the expression type of the read claims the
        // same proof in every mode.
        self.facts
            .element_presence(self.program.arrays_may_shrink)
            .typed_index_inside(array, index)
    }
    fn valid_typed_array_index(
        &mut self,
        place: TypedArrayPlace,
        invalid: LabelId,
    ) -> Result<integer::Int32Value> {
        // An index that is already an Int32 cell meets the Int32 length without a conversion of
        // either.
        if !place.inside
            && let (Some(length), Some(index)) =
                (place.int32_length, self.int32_source(place.index))
        {
            let index = integer::ElementIndex::Int32 {
                index: integer::Int32Value(index.slot),
                length: Some(integer::Int32Value(length)),
            };
            return self.require_element_index(index, place.nonnegative, invalid);
        }
        let length = (!place.inside).then(|| match place.length {
            Some(length) => length,
            None => {
                let length = self.int32_temporary();
                self.abi_extern(&length_signature(place.kind), &[place.array], length.0);
                self.int32_temporary_number(length)
            }
        });
        let index = integer::ElementIndex::Number {
            index: place.index,
            length,
            whole: place.integral,
        };
        self.require_element_index(index, place.nonnegative, invalid)
    }
    pub(super) fn read_typed_array(&mut self, place: TypedArrayPlace) -> Result<Value> {
        // An index proved inside the array reads an element, never `undefined`, so the value has
        // the element's type and may be stored where the declared type excludes `undefined`.
        let value = self.allocate(ValueType {
            undefined: !place.inside,
            ..ValueType::plain(ScalarKind::Number)
        });
        if !place.inside {
            // A shared invocation may follow an in-bounds read with an absent read.
            self.copy_value(Value::absent(ValueType::UNDEFINED), value)?;
        }
        let done = self.label();
        let index = self.valid_typed_array_index(place, done)?;
        let element = self.element_slot(place.kind);
        self.abi_extern(
            &ExternId::array_get(element_class(place.kind)).signature(),
            &[place.array, index.0],
            element,
        );
        let number = self.temporary(ScalarKind::Number);
        self.abi_extern(
            &ExternId::convert(Ty::DOUBLE, element_ty(place.kind)).signature(),
            &[element],
            number.slot,
        );
        self.copy_value(number.into(), value)?;
        self.mark(&done);
        // An `Int32Array` element is its own Int32 view.
        if place.inside
            && place.kind == hir::TypedArrayKind::Int32
            && let Ok(plain) = value.plain()
        {
            self.slots.views.record_int32(plain.slot, element);
        }
        // An element read inside the array is never absent, so no `??` follows to narrow it:
        // the Int32 consumer of the Number widens the element cell instead.
        // Why an element that may be absent is recorded as well: its payload is written only where
        // the element was read, and a consumer asks for the Int32 only after the presence test, so
        // a comparison against an Int32 view reads the element cell instead of the Double.
        if matches!(
            place.kind,
            hir::TypedArrayKind::Uint8
                | hir::TypedArrayKind::Uint16
                | hir::TypedArrayKind::Uint16Wide
        ) && let Some(payload) = value.payload
        {
            self.mode.byte_copy.push((payload, element, place.kind));
        }
        if place.inside
            && place.kind == hir::TypedArrayKind::Uint32
            && let Ok(plain) = value.plain()
        {
            self.slots.views.record_uint32(plain.slot, element);
        }
        if matches!(
            place.kind,
            hir::TypedArrayKind::Uint8
                | hir::TypedArrayKind::Uint16
                | hir::TypedArrayKind::Uint16Wide
                | hir::TypedArrayKind::Uint32
        ) && let Some(payload) = value.payload
        {
            self.mode.byte_element = Some((payload, element, place.kind));
        }
        Ok(value)
    }
    /// The element at an index the caller has already tested against the length, as a Number.
    pub(super) fn typed_array_element_in_bounds(
        &mut self,
        array: Value,
        index: integer::Int32Value,
    ) -> Result<ScalarValue> {
        let kind = Self::typed_array_kind(array)?;
        let receiver = self.typed_array_receiver(array)?;
        let element = self.element_slot(kind);
        self.abi_extern(
            &ExternId::array_get(element_class(kind)).signature(),
            &[receiver, index.0],
            element,
        );
        let number = self.temporary(ScalarKind::Number);
        self.abi_extern(
            &ExternId::convert(Ty::DOUBLE, element_ty(kind)).signature(),
            &[element],
            number.slot,
        );
        if kind == hir::TypedArrayKind::Int32 {
            self.slots.views.record_int32(number.slot, element);
        }
        Ok(number)
    }
    pub(super) fn store_typed_array(&mut self, place: TypedArrayPlace, value: Value) -> Result<()> {
        let input = self.numeric_operand(value)?;
        let copied = self
            .mode
            .byte_copy
            .iter()
            .rev()
            .find(|(number, ..)| *number == input.slot)
            .filter(|(.., kind)| *kind == place.kind)
            .map(|&(_, cell, _)| cell);
        let element = match copied {
            Some(cell) => cell,
            None => self.stored_element(place.kind, input, place.stored)?,
        };
        let done = self.label();
        let index = self.valid_typed_array_index(place, done)?;
        self.store_element(place.kind, place.array, index, element);
        self.mark(&done);
        Ok(())
    }
    /// The element the class stores for a Number: ToUint8, ToUint16 or ToInt32 of it.
    fn stored_element(
        &mut self,
        kind: hir::TypedArrayKind,
        input: ScalarValue,
        range: Option<integer_range::Range>,
    ) -> Result<SlotId> {
        match kind {
            hir::TypedArrayKind::Float64 => return Ok(input.slot),
            hir::TypedArrayKind::Float32 => {
                let element = self.element_slot(kind);
                self.abi_extern(
                    KnownExtern::ConvertToSingle.signature(),
                    &[input.slot],
                    element,
                );
                return Ok(element);
            }
            hir::TypedArrayKind::Int8 => return self.stored_int8_element(input),
            hir::TypedArrayKind::Uint8Clamped => return self.stored_clamped_element(input),
            _ => {}
        }
        let Some(modulus) = unsigned_modulus(kind) else {
            return Ok(self.coerce_int32(input)?.0);
        };
        if kind == hir::TypedArrayKind::Uint16Wide {
            return self.stored_wide_element(input, range);
        }
        // A UInt32 cell is the ToUint32 of the Number it views, so it is the element itself.
        if kind == hir::TypedArrayKind::Uint32
            && let Some(source) = self.uint32_source(input)
        {
            return Ok(source.0);
        }
        // An exact Int32 wraps modulo a power of two by a mask, which is ToUint8 or ToUint16 of
        // it, so the Double remainder has nothing left to do. Why a range outside the class takes
        // the mask: the Int32 overload of the conversion throws there.
        self.byte_int32_view(input);
        // Why ToUint32 skips the mask of an Int32 source: the mask 2^32 - 1 does not fit an Int32
        // cell, and the Int32 overload of the conversion throws on a negative value, so only a
        // proved range reaches it.
        let wide = kind == hir::TypedArrayKind::Uint32;
        let in_class = range.is_some_and(|range| range.min >= 0 && range.max < modulus as i64);
        if let Some(source) = self.int32_source(input).filter(|_| !wide || in_class) {
            let proved = in_class;
            let narrowed = if proved {
                integer::Int32Value(source.slot)
            } else {
                let mask = self.int32_literal(modulus as i32 - 1);
                self.int32_op("LogicalAnd", integer::Int32Value(source.slot), mask)
            };
            let element = self.element_slot(kind);
            self.abi_extern(
                &ExternId::convert(element_ty(kind), Ty::INT32).signature(),
                &[narrowed.0],
                element,
            );
            return Ok(element);
        }
        // The unsigned conversion of an integer inside the class's range is that integer, so the
        // wrap would only rewrite it; the conversion extern takes it exactly.
        let proved = range.is_some_and(|range| range.min >= 0 && range.max < modulus as i64);
        let number = if proved {
            input
        } else {
            self.modulo_unsigned(input, modulus)?
        };
        let element = self.element_slot(kind);
        // Why only a proved range takes the Int32 source: the Int32 overload throws outside the
        // byte range where the Double one is wrapped first, so the range proof is what makes the
        // two agree.
        if proved
            && kind == hir::TypedArrayKind::Uint8
            && let Some(source) = self.int32_source(number)
        {
            self.abi_extern(
                KnownExtern::ConvertToByte.signature(),
                &[source.slot],
                element,
            );
            return Ok(element);
        }
        self.abi_extern(
            &ExternId::convert(element_ty(kind), Ty::DOUBLE).signature(),
            &[number.slot],
            element,
        );
        Ok(element)
    }
    /// ToInt8 of a Number, held in an Int32 backing: the value wrapped modulo 256 into
    /// -128..=127, which is an exact integer.
    fn stored_int8_element(&mut self, input: ScalarValue) -> Result<SlotId> {
        let wrapped = self.modulo_unsigned(input, 256.0)?;
        let shift = self.number_literal(128.0);
        let modulus = self.number_literal(256.0);
        let shifted = self.scalar_binary(BinaryOperator::Addition, wrapped, shift)?;
        let folded = self.scalar_binary(BinaryOperator::Remainder, shifted, modulus)?;
        let signed = self.scalar_binary(BinaryOperator::Subtraction, folded, shift)?;
        Ok(self.bounded_int32(signed).0)
    }
    /// ToUint8Clamp of a Number: NaN is 0, the rest is clamped into 0..=255 and rounded half to
    /// even.
    fn stored_clamped_element(&mut self, input: ScalarValue) -> Result<SlotId> {
        let zero = self.number_literal(0.0);
        let top = self.number_literal(255.0);
        let clamped = self.temporary(ScalarKind::Number);
        self.copy(zero.slot, clamped.slot);
        let done = self.label();
        let above = self.out_of_range_label();
        // NaN compares false with everything, so it is the only value that skips both tests.
        let positive = self.scalar_binary(BinaryOperator::GreaterThan, input, zero)?;
        self.push(positive.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let below_top = self.scalar_binary(BinaryOperator::LessThan, input, top)?;
        self.push(below_top.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(above));
        // Round half to even: the floor, plus one when the fraction is above a half, or is a half
        // and the floor is odd.
        let floor = self.extern_value(
            KnownExtern::MathFloor.signature(),
            &[input],
            ScalarKind::Number,
        );
        self.copy(floor.slot, clamped.slot);
        let fraction = self.scalar_binary(BinaryOperator::Subtraction, input, floor)?;
        let half = self.number_literal(0.5);
        let up = self.label();
        let rounded = self.label();
        let above_half = self.scalar_binary(BinaryOperator::GreaterThan, fraction, half)?;
        self.push(above_half.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(up));
        let one = self.number_literal(1.0);
        let next = self.scalar_binary(BinaryOperator::Addition, floor, one)?;
        self.copy(next.slot, clamped.slot);
        self.buffer.code.push(Instruction::Jump(rounded));
        self.mark(&up);
        let at_half = self.scalar_binary(BinaryOperator::StrictEquality, fraction, half)?;
        self.push(at_half.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(rounded));
        let two = self.number_literal(2.0);
        let parity = self.scalar_binary(BinaryOperator::Remainder, floor, two)?;
        let odd = self.scalar_binary(BinaryOperator::StrictEquality, parity, one)?;
        self.push(odd.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(rounded));
        let bumped = self.scalar_binary(BinaryOperator::Addition, floor, one)?;
        self.copy(bumped.slot, clamped.slot);
        self.mark(&rounded);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&above);
        self.copy(top.slot, clamped.slot);
        self.mark(&done);
        let element = self.element_slot(hir::TypedArrayKind::Uint8Clamped);
        self.abi_extern(
            KnownExtern::DoubleToByte.signature(),
            &[clamped.slot],
            element,
        );
        Ok(element)
    }
    /// The Int32 backing's element for a Number: ToUint16 of it, which is the Int32 itself once the
    /// range proof or a mask keeps it in 0..=65535, so no conversion extern runs.
    fn stored_wide_element(
        &mut self,
        input: ScalarValue,
        range: Option<integer_range::Range>,
    ) -> Result<SlotId> {
        let in_class = range.is_some_and(|range| range.min >= 0 && range.max <= 65535);
        self.byte_int32_view(input);
        if let Some(source) = self.int32_source(input) {
            if in_class {
                return Ok(source.slot);
            }
            let mask = self.int32_literal(65535);
            return Ok(self
                .int32_op("LogicalAnd", integer::Int32Value(source.slot), mask)
                .0);
        }
        let number = if in_class {
            input
        } else {
            self.modulo_unsigned(input, 65536.0)?
        };
        // Why no ToInt32 rule: the value is an integer in 0..=65535 by the range or the wrap.
        Ok(self.bounded_int32(number).0)
    }
    /// `bytes.fill(value, start, end)`: the byte is stored once and each copy doubles the filled
    /// run, so a long fill costs log2(count) copies. The result is the receiver.
    pub(super) fn typed_array_fill(
        &mut self,
        target: Value,
        arguments: &[Value],
        decided: &slice::Decided,
    ) -> Result<Value> {
        ensure!(
            fault_contracts::host_takes(HostCall::ArrayFill, arguments.len()),
            "typed array fill takes a value, a start and an optional end"
        );
        let kind = Self::typed_array_kind(target)?;
        typed_array_contract::require_typed_array_capability(kind)?;
        let array = self.typed_array_receiver(target)?;
        let input = self.numeric_operand(arguments[0])?;
        let length = self.typed_array_length(target)?;
        let (start, count) = self.slice_bounds(length, &arguments[1..], &decided.after(1))?;
        let element = self.stored_element(kind, input, None)?;
        let end = self.label();
        let zero = self.int32_literal(0);
        let any = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreater.signature(),
            &[count.0, zero.0],
            any.slot,
        );
        self.push(any.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.store_element(kind, array, start, element);
        let filled = self.int32_temporary();
        let one = self.int32_literal(1);
        self.copy(one.0, filled.0);
        let head = self.label();
        self.mark(&head);
        let more = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[filled.0, count.0],
            more.slot,
        );
        self.push(more.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let remaining = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[count.0, filled.0],
            remaining.0,
        );
        let chunk = self.int32_temporary();
        self.copy(filled.0, chunk.0);
        let fits = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::Int32LessThanOrEqual.signature(),
            &[chunk.0, remaining.0],
            fits.slot,
        );
        let whole = self.label();
        let copy = self.label();
        self.push(fits.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(whole));
        self.buffer.code.push(Instruction::Jump(copy));
        self.mark(&whole);
        self.copy(remaining.0, chunk.0);
        self.mark(&copy);
        let destination = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[start.0, filled.0],
            destination.0,
        );
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[array, start.0, array, destination.0, chunk.0],
        );
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[filled.0, chunk.0],
            filled.0,
        );
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        Ok(target)
    }
    fn store_element(
        &mut self,
        kind: hir::TypedArrayKind,
        array: SlotId,
        index: integer::Int32Value,
        element: SlotId,
    ) {
        self.push(array);
        self.push(index.0);
        self.push(element);
        self.buffer.code.push(Instruction::Extern(
            ExternId::array_set(element_class(kind)).signature().into(),
            3,
        ));
    }
}

impl Emitter<'_> {
    fn runtime_typed_array_length(&mut self, input: ScalarValue) -> Result<integer::Int32Value> {
        let zero = self.number_literal(0.0);
        let index = self.temporary(ScalarKind::Number);
        self.copy(zero.slot, index.slot);
        let ready = self.label();
        let invalid = self.out_of_range_label();
        let resource = self.out_of_range_label();
        let is_number = self.scalar_binary(BinaryOperator::StrictEquality, input, input)?;
        self.push(is_number.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(ready));
        let truncated = self.extern_value(
            KnownExtern::Truncate.signature(),
            &[input],
            ScalarKind::Number,
        );
        self.copy(truncated.slot, index.slot);
        let nonnegative = self.scalar_binary(BinaryOperator::GreaterEqualThan, index, zero)?;
        self.push(nonnegative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        let safe_maximum = self.number_literal(typeudon_semantics::js_value::MAX_SAFE_INTEGER);
        let safe = self.scalar_binary(BinaryOperator::LessEqualThan, index, safe_maximum)?;
        self.push(safe.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        // Separate implementation resource ceiling from ECMAScript ToIndex.
        let maximum = self.number_literal(f64::from(i32::MAX));
        let bounded = self.scalar_binary(BinaryOperator::LessEqualThan, index, maximum)?;
        self.push(bounded.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(resource));
        self.buffer.code.push(Instruction::Jump(ready));
        for (label, reason) in [(invalid, 1), (resource, 2)] {
            self.mark(&label);
            let error = self.allocation_error(input, reason);
            self.capture_exception(error)?;
            self.raise()?;
        }
        self.mark(&ready);
        let length = self.bounded_int32(index);
        Ok(length)
    }
}

/// What a length cell replaced: the array's slot and the entry it had before, to put back.
pub(super) type EntryLength = (SlotId, Option<(SlotId, ScalarValue)>);

/// Whether a value is a typed array that is never absent, the only one whose length is cached.
/// Why not `typed_array_kind(storage)?`: an absent or optional array reaches here as an ordinary
/// parameter and must only go without a cached length, not fail the compile.
pub(super) fn present_typed_array(storage: Value) -> bool {
    matches!(storage.ty.payload, Some(PayloadKind::TypedArray(kind)) if storage.ty == ValueType::typed_array(kind))
}
