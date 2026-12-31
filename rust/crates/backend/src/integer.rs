use super::*;
use crate::fold::Const;
use analysis::integer_ranges::UnsignedFill;
use analysis::numeric_demand::Demand;
use typeudon_externs::KnownExtern;
use typeudon_hir::literals::{NegativeZero, int32_value};

// These are CLR ABI values, distinct from JavaScript's f64 Number values.
#[derive(Clone, Copy)]
pub(super) struct Int32Value(pub(super) SlotId);
#[derive(Clone, Copy)]
pub(super) struct UInt32Value(pub(super) SlotId);

/// An index that only a run-time test can show to name an element. A `length` of `None` is an
/// index already shown below it.
pub(super) enum ElementIndex {
    /// An Int32 cell, which is a whole number: met with the Int32 length as it is.
    Int32 {
        index: Int32Value,
        length: Option<Int32Value>,
    },
    /// A Number with a Number length. `whole` where a fraction is excluded already.
    Number {
        index: ScalarValue,
        length: Option<ScalarValue>,
        whole: bool,
    },
}

impl Emitter<'_> {
    /// A host enum cannot round-trip through an Object[] frame. Keep the getter
    /// and its IConvertible read in one slice: only the Int32 may outlive it.
    pub(super) fn enum_getter(
        &mut self,
        ty: &str,
        getter: &str,
        inputs: &[SlotId],
        initial: Option<i32>,
    ) -> (Int32Value, SlotId) {
        let start = self.async_jobs.is_some().then(|| self.label());
        if let Some(start) = start {
            self.mark(&start);
        }
        let cell = self.enum_cell(ty, initial);
        self.abi_extern(getter, inputs, cell);
        let integer = self.int32_temporary();
        self.abi_extern(
            KnownExtern::ConvertToInt32Object.signature(),
            &[cell],
            integer.0,
        );
        if let Some(start) = start {
            let end = self.label();
            self.mark(&end);
            self.call.atomic_regions.push((start, end));
        }
        (integer, cell)
    }

    /// The measured DataToken enum getters share the same selected typed Int32 readback.
    /// Zero is a valid private cell initializer for these enums, overwritten by the getter
    /// before conversion. It is not an observable or inferred native default.
    pub(super) fn token_enum_getter(
        &mut self,
        getter: KnownExtern,
        inputs: &[SlotId],
    ) -> Result<(Int32Value, SlotId)> {
        let result = getter
            .id()
            .value_result()
            .context("enum getter has no ABI result")?;
        Ok(self.enum_getter(&result.heap_name(), getter.signature(), inputs, Some(0)))
    }

    pub(super) fn integer_slot(&mut self, ty: &str, value: String) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__integer_{}", slot.0),
            ty: ty.into(),
            initializer: Some(value),
        });
        slot
    }
    pub(super) fn int32_temporary(&mut self) -> Int32Value {
        self.int32_literal(0)
    }
    /// An Int32 heap constant that is only ever read, remembered so a call taking it can fold.
    /// `int32_literal` cells may be written afterwards and so are not remembered.
    pub(super) fn int32_constant(&mut self, value: i32) -> Int32Value {
        Int32Value(self.constant_scalar(Const::I32(value)).slot)
    }
    pub(super) fn int32_literal(&mut self, value: i32) -> Int32Value {
        Int32Value(self.integer_slot("SystemInt32", value.to_string()))
    }
    pub(super) fn abi_extern(&mut self, signature: &str, inputs: &[SlotId], output: SlotId) {
        if self.fold_into_output(signature, inputs, output) {
            return;
        }
        self.buffer
            .extern_inputs
            .insert(signature.to_owned(), inputs.len());
        self.forget_constants(output);
        for input in inputs {
            self.push(*input);
        }
        self.push(output);
        self.buffer
            .code
            .push(Instruction::Extern(signature.into(), inputs.len() + 1));
    }
    /// `abi_extern` of a read at a fixed index of the descriptor of a present object or array,
    /// whose layout holds the index: it faults only when the receiver is absent at run time.
    pub(super) fn abi_descriptor_get(&mut self, receiver: SlotId, index: SlotId, output: SlotId) {
        let before = self.buffer.code.len();
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[receiver, index],
            output,
        );
        if let [.., Instruction::Extern(signature, _)] = &mut self.buffer.code[before..] {
            *signature = std::mem::take(signature).proven_in_range();
        }
    }
    /// `abi_extern` of a read of the object array `receiver` at `index`, of a field or an element
    /// whose type excludes `null` and `undefined`: what it returns is a reference that is there,
    /// which `Signature::proven_present` tells the passes that move the read.
    pub(super) fn abi_present_get(&mut self, receiver: SlotId, index: SlotId, output: SlotId) {
        let before = self.buffer.code.len();
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[receiver, index],
            output,
        );
        if let [.., Instruction::Extern(signature, _)] = &mut self.buffer.code[before..] {
            *signature = std::mem::take(signature).proven_present();
        }
    }
    /// `abi_extern` of an Int32 sum the range proof keeps zero or more: the instruction passes
    /// read the cell as non-negative after it, which they cannot tell from the operands.
    pub(super) fn abi_non_negative_sum(&mut self, inputs: &[SlotId], output: SlotId) {
        let before = self.buffer.code.len();
        self.abi_extern(KnownExtern::IntAdd.signature(), inputs, output);
        if let [.., Instruction::Extern(signature, _)] = &mut self.buffer.code[before..] {
            *signature = std::mem::take(signature).proven_non_negative();
        }
    }
    /// An extern that writes `output` through a by-reference parameter and answers `flag`. Both
    /// operands follow the inputs, so the passes that read operand roles from `extern_inputs` see
    /// two outputs.
    pub(super) fn abi_by_reference(
        &mut self,
        signature: &str,
        inputs: &[SlotId],
        output: SlotId,
        flag: SlotId,
    ) {
        self.buffer
            .extern_inputs
            .insert(signature.to_owned(), inputs.len());
        self.forget_constants(output);
        self.forget_constants(flag);
        for input in inputs {
            self.push(*input);
        }
        self.push(output);
        self.push(flag);
        self.buffer
            .code
            .push(Instruction::Extern(signature.into(), inputs.len() + 2));
    }
    pub(super) fn abi_void(&mut self, signature: &str, inputs: &[SlotId]) {
        self.buffer
            .extern_inputs
            .insert(signature.to_owned(), inputs.len());
        for input in inputs {
            self.push(*input);
        }
        self.buffer
            .code
            .push(Instruction::Extern(signature.into(), inputs.len()));
    }
    // Caller must supply a finite, integral value within the Int32 range.
    /// The cell of an integer local, copied: the value a read of the local yields. Reading it is
    /// the last point at which a later operand has not yet written the local, so no consumer of the
    /// value or of its Double view has to know whether one does. The copy goes where nothing does
    /// (`instruction::copies`).
    pub(super) fn read_integer_cell(&mut self, cell: SlotId, ty: &str) -> SlotId {
        let copy = self.integer_slot(ty, "0".to_owned());
        self.slots.snapshot_slots.insert(copy);
        self.copy(cell, copy);
        copy
    }
    /// Jumps to `invalid` unless the Number `value` is a whole number from `low` to `high`. A
    /// fraction, `NaN` and an infinity fail here, before a conversion would round or fault.
    pub(super) fn require_whole(
        &mut self,
        value: ScalarValue,
        low: f64,
        high: f64,
        invalid: LabelId,
    ) -> Result<()> {
        let truncated = self.extern_value(
            KnownExtern::Truncate.signature(),
            &[value],
            ScalarKind::Number,
        );
        let whole = self.scalar_binary(BinaryOperator::StrictEquality, value, truncated)?;
        self.push(whole.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        for (operator, limit) in [
            (BinaryOperator::GreaterEqualThan, low),
            (BinaryOperator::LessEqualThan, high),
        ] {
            let limit = self.number_literal(limit);
            let holds = self.scalar_binary(operator, value, limit)?;
            self.push(holds.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(invalid));
        }
        Ok(())
    }
    pub(super) fn bounded_int32(&mut self, value: ScalarValue) -> Int32Value {
        self.byte_int32_view(value);
        if let Some(source) = self.int32_source(value) {
            return Int32Value(source.slot);
        }
        // Why not the extern table: Convert.ToInt32(Double) rounds, so the table does not fold it,
        // but an integral value inside the Int32 range converts without any rounding rule.
        if let Some(Const::F64(number)) = self.slot_constant(value.slot)
            && let Some(number) = int32_value(number, NegativeZero::Zero)
        {
            return self.int32_constant(number);
        }
        if let Some(folded) = self.fold_extern(KnownExtern::DoubleToInt.signature(), &[value.slot])
        {
            return Int32Value(folded.slot);
        }
        let result = self.int32_temporary();
        self.abi_extern(
            KnownExtern::DoubleToInt.signature(),
            &[value.slot],
            result.0,
        );
        result
    }
    /// Jumps to `outside` unless the index names an element: not below zero (unless
    /// `nonnegative` says so already), below the length and a whole number. Returns the Int32.
    /// `NaN` fails whichever comparison runs first, and only an index that passed is converted.
    pub(super) fn require_element_index(
        &mut self,
        index: ElementIndex,
        nonnegative: bool,
        outside: LabelId,
    ) -> Result<Int32Value> {
        self.require_index_or_property(index, nonnegative, outside, false)
    }
    pub(super) fn truncate_index(&mut self, index: ScalarValue) -> ScalarValue {
        self.extern_value(
            KnownExtern::Truncate.signature(),
            &[index],
            ScalarKind::Number,
        )
    }
    pub(super) fn require_index_or_property(
        &mut self,
        index: ElementIndex,
        nonnegative: bool,
        outside: LabelId,
        has_properties: bool,
    ) -> Result<Int32Value> {
        match index {
            ElementIndex::Int32 { index, length } => {
                if !nonnegative {
                    let zero = self.int32_literal(0);
                    self.require_int32_compare(
                        KnownExtern::IntGreaterEqual,
                        [index, zero],
                        outside,
                    );
                }
                if let Some(length) = length {
                    self.require_int32_compare(KnownExtern::IntLess, [index, length], outside);
                }
                Ok(index)
            }
            ElementIndex::Number {
                index,
                length,
                whole,
            } => {
                // The property and element paths may rejoin at a store of
                // this key. Truncate is total even on NaN and infinities, so
                // both paths can share it. For an ordinary miss leave it
                // behind the bounds tests. Int32 conversion always waits.
                let truncated = (has_properties && !whole).then(|| self.truncate_index(index));
                if !nonnegative {
                    let zero = self.number_literal(0.0);
                    let nonnegative =
                        self.scalar_binary(BinaryOperator::GreaterEqualThan, index, zero)?;
                    self.push(nonnegative.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(outside));
                }
                if let Some(length) = length {
                    let below = self.scalar_binary(BinaryOperator::LessThan, index, length)?;
                    self.push(below.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(outside));
                }
                if !whole {
                    let truncated = truncated.unwrap_or_else(|| self.truncate_index(index));
                    let integral =
                        self.scalar_binary(BinaryOperator::StrictEquality, index, truncated)?;
                    self.push(integral.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(outside));
                }
                Ok(self.bounded_int32(index))
            }
        }
    }
    fn require_int32_compare(
        &mut self,
        comparison: KnownExtern,
        operands: [Int32Value; 2],
        outside: LabelId,
    ) {
        let holds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            comparison.signature(),
            &operands.map(|operand| operand.0),
            holds.slot,
        );
        self.push(holds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(outside));
    }
    /// `bounded_int32` of a number the analysis showed to be inside Int32 wherever this runs: the
    /// conversion cannot fault, which lets it go when nothing reads it.
    pub(super) fn proven_bounded_int32(&mut self, value: ScalarValue) -> Int32Value {
        let before = self.buffer.code.len();
        let result = self.bounded_int32(value);
        self.mark_narrowing_infallible(before);
        result
    }
    /// Marks the Double to Int32 conversions emitted from `before` on as unable to fault.
    pub(super) fn mark_narrowing_infallible(&mut self, before: usize) {
        for instruction in &mut self.buffer.code[before..] {
            match instruction {
                Instruction::Extern(signature, _)
                    if signature.known() == Some(KnownExtern::DoubleToInt) =>
                {
                    *signature = std::mem::take(signature).proven_infallible();
                }
                Instruction::Extern(..)
                | Instruction::Label(_)
                | Instruction::Push(_)
                | Instruction::Copy
                | Instruction::Jump(_)
                | Instruction::JumpIfFalse(_)
                | Instruction::JumpIndirect(_)
                | Instruction::Return
                | Instruction::SaveFrame(_)
                | Instruction::RestoreFrame(_) => {}
            }
        }
    }
    pub(super) fn int32_number(&mut self, value: Int32Value) -> ScalarValue {
        // Why a constant is folded: a Double that is a known number lets an ordering against it
        // compare the Int32 directly (`int32_comparison`), which a runtime conversion hides.
        if !self.no_fold
            && let Some(Const::I32(number)) = self.slot_constant(value.0)
        {
            let literal = self.number_literal(f64::from(number));
            self.proof.safe_integer_numbers.insert(literal.slot);
            return literal;
        }
        let result = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::IntToDouble.signature(),
            &[value.0],
            result.slot,
        );
        self.proof.safe_integer_numbers.insert(result.slot);
        result
    }
    /// The Double view of an Int32 that was just computed into a fresh temporary, so that an
    /// ordering against another such view can compare the Int32 values directly.
    pub(super) fn int32_temporary_number(&mut self, value: Int32Value) -> ScalarValue {
        let number = self.int32_number(value);
        self.slots.views.record_int32(number.slot, value.0);
        number
    }
    /// The Double view of a UInt32 cell, which remembers the cell so that an unsigned shift, a mask
    /// or an equality reads the cell instead of converting the Double back.
    pub(super) fn uint32_number(&mut self, value: UInt32Value) -> ScalarValue {
        let result = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ConvertToDoubleUInt32.signature(),
            &[value.0],
            result.slot,
        );
        self.slots.views.record_uint32(result.slot, value.0);
        result
    }
    /// The UInt32 cell behind a Double that was produced from it, valid within one statement.
    pub(super) fn uint32_source(&self, number: ScalarValue) -> Option<UInt32Value> {
        self.slots.views.uint32_cell(number.slot).map(UInt32Value)
    }
    /// The Number view of a `>>>` result. A count of at least 1 leaves 31 bits, so the result is
    /// an Int32 that `Convert.ToInt32` takes exactly; a consumer that wants Int32 then reads the
    /// cell instead of converting a Double back.
    fn unsigned_shift_number(
        &mut self,
        result: UInt32Value,
        count_range: Option<integer_range::Range>,
    ) -> ScalarValue {
        if count_range.is_some_and(|range| {
            range.kind == integer_range::IntegerKind::Number && range.min >= 1 && range.max <= 31
        }) {
            let narrowed = self.uint32_to_int32(result);
            return self.int32_temporary_number(narrowed);
        }
        self.uint32_number(result)
    }
    /// `Convert.ToInt32` of a UInt32 cell, for a value the caller knows is at most `i32::MAX`
    /// (the conversion throws above it).
    pub(super) fn uint32_to_int32(&mut self, value: UInt32Value) -> Int32Value {
        let result = self.int32_temporary();
        self.abi_extern(
            KnownExtern::ConvertToInt32UInt32.signature(),
            &[value.0],
            result.0,
        );
        result
    }
    /// The value of a Number slot that holds a compile-time constant, or is an exact view of an
    /// Int32 cell that does, as a parameter that the call passed as a constant is.
    pub(super) fn known_number(&self, value: ScalarValue) -> Option<f64> {
        if let Some(bits) = self.proof.known_numbers.get(&value.slot) {
            return Some(f64::from_bits(*bits));
        }
        match self.slot_constant(self.int32_source(value)?.slot)? {
            Const::I32(number) => Some(f64::from(number)),
            _ => None,
        }
    }
    /// `==` and `!=` of a UInt32 view against another view or an integer constant inside UInt32.
    /// Why the Double view is exact: the cell holds an integer that is never `-0`.
    pub(super) fn uint32_equality(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Option<ScalarValue> {
        use BinaryOperator as Op;
        let method = match operator {
            Op::Equality | Op::StrictEquality => "Equality",
            Op::Inequality | Op::StrictInequality => "Inequality",
            _ => return None,
        };
        if left.kind != ScalarKind::Number || right.kind != ScalarKind::Number {
            return None;
        }
        let operand = |emitter: &mut Self, value: ScalarValue| {
            emitter.uint32_source(value).or_else(|| {
                let number = emitter.known_number(value)?;
                let integer = u32::try_from(number as i64)
                    .ok()
                    .filter(|_| number.fract() == 0.0 && (0.0..4294967296.0).contains(&number))?;
                Some(UInt32Value(
                    emitter.integer_slot("SystemUInt32", integer.to_string()),
                ))
            })
        };
        if self.uint32_source(left).is_none() && self.uint32_source(right).is_none() {
            return None;
        }
        let (left, right) = (operand(self, left)?, operand(self, right)?);
        Some(self.extern_value(
            &ids::operator(method, "UInt32", "UInt32", "Boolean"),
            &[
                ScalarValue {
                    slot: left.0,
                    kind: ScalarKind::UdonUInt,
                },
                ScalarValue {
                    slot: right.0,
                    kind: ScalarKind::UdonUInt,
                },
            ],
            ScalarKind::Boolean,
        ))
    }
    pub(super) fn int32_op(
        &mut self,
        method: &str,
        left: Int32Value,
        right: Int32Value,
    ) -> Int32Value {
        let signature = ids::operator(method, "Int32", "Int32", "Int32");
        // Why the folded constant is the result itself: folding into a fresh temporary copies the
        // value in and forgets that it is constant, so the next operation of a chain cannot fold.
        if let Some(folded) = self.fold_extern(&signature, &[left.0, right.0])
            && self.buffer.heap[folded.slot.0].ty == SlotType::INT32
        {
            return Int32Value(folded.slot);
        }
        let result = self.int32_temporary();
        self.abi_extern(
            &ids::operator(method, "Int32", "Int32", "Int32"),
            &[left.0, right.0],
            result.0,
        );
        result
    }
    pub(super) fn number_literal(&mut self, value: f64) -> ScalarValue {
        let result = self.literal(ScalarKind::Number, format!("{:016x}", value.to_bits()));
        self.proof
            .known_numbers
            .insert(result.slot, value.to_bits());
        result
    }
    pub(super) fn number_op(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        if let Some(result) = self.uint32_equality(operator, left, right) {
            return Ok(result);
        }
        if let Some(result) = self.int32_comparison(operator, left, right)? {
            return Ok(result);
        }
        let (signature, kind) = binary_signature(operator, left.kind, right.kind)?;
        let result = self.extern_value(&signature, &[left, right], kind);
        if !self.no_fold
            && left.kind == ScalarKind::Number
            && right.kind == ScalarKind::Number
            && let (Some(left), Some(right)) = (
                self.proof.known_numbers.get(&left.slot),
                self.proof.known_numbers.get(&right.slot),
            )
        {
            let left = f64::from_bits(*left);
            let right = f64::from_bits(*right);
            let known = typeudon_hir::constant::basic_number_arithmetic(operator, left, right);
            if let Some(value) = known {
                self.proof
                    .known_numbers
                    .insert(result.slot, value.to_bits());
            }
        }
        Ok(result)
    }
    pub(super) fn modulo_uint32(&mut self, input: ScalarValue) -> Result<ScalarValue> {
        self.modulo_unsigned(input, 4294967296.0)
    }
    /// ToUint8, ToUint16 and ToUint32 of a Number, by their modulus: `NaN` and the infinities give
    /// 0, every other number is truncated and wrapped into `0..modulus`.
    pub(super) fn modulo_unsigned(
        &mut self,
        input: ScalarValue,
        modulus: f64,
    ) -> Result<ScalarValue> {
        ensure!(
            input.kind == ScalarKind::Number,
            "bitwise operators require actual numbers"
        );
        let zero = self.number_literal(0.0);
        let result = self.temporary(ScalarKind::Number);
        self.copy(zero.slot, result.slot);
        let done = self.label();
        let finite = self.is_finite_number(input)?;
        self.push(finite.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let integer = self.extern_value(
            KnownExtern::Truncate.signature(),
            &[input],
            ScalarKind::Number,
        );
        self.integral_modulo(integer, modulus, result)?;
        self.mark(&done);
        Ok(result)
    }
    /// The modulo step alone. Not `modulo_unsigned`: its finiteness test and truncation would be
    /// spent on a value the caller has already proven to be a finite integer.
    fn integral_modulo(
        &mut self,
        integer: ScalarValue,
        modulus: f64,
        result: ScalarValue,
    ) -> Result<()> {
        let zero = self.number_literal(0.0);
        let modulus = self.number_literal(modulus);
        let remainder = self.number_op(BinaryOperator::Remainder, integer, modulus)?;
        self.copy(remainder.slot, result.slot);
        let negative = self.number_op(BinaryOperator::LessThan, remainder, zero)?;
        let done = self.label();
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let adjusted = self.number_op(BinaryOperator::Addition, remainder, modulus)?;
        self.copy(adjusted.slot, result.slot);
        self.mark(&done);
        Ok(())
    }
    /// `Convert.ToInt32` cannot take a Double in [0, 2^32) as it is: it throws above
    /// Int32.MaxValue, so the upper half is first moved down by 2^32, which is its ToInt32.
    fn wrap_uint32_to_int32(&mut self, unsigned: ScalarValue) -> Result<Int32Value> {
        let midpoint = self.number_literal(2147483648.0);
        let high = self.number_op(BinaryOperator::GreaterEqualThan, unsigned, midpoint)?;
        let done = self.label();
        self.push(high.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let modulus = self.number_literal(4294967296.0);
        let signed = self.number_op(BinaryOperator::Subtraction, unsigned, modulus)?;
        self.copy(signed.slot, unsigned.slot);
        self.mark(&done);
        Ok(self.bounded_int32(unsigned))
    }
    pub(super) fn coerce_int32(&mut self, input: ScalarValue) -> Result<Int32Value> {
        self.byte_int32_view(input);
        // A Double made from an Int32 cell is that integer, which ToInt32 leaves as it is.
        if let Some(source) = self.int32_source(input) {
            return Ok(Int32Value(source.slot));
        }
        if self.slot_constant(input.slot).is_some() {
            let result = self.modulo_uint32(input)?;
            return self.wrap_uint32_to_int32(result);
        }
        // A Double already inside the Int32 range needs only its truncation: the comparisons are
        // false for NaN, which takes the modular path, as does every value outside the range.
        let result = self.int32_temporary();
        let wrapped = self.out_of_range_label();
        let done = self.label();
        let lowest = self.number_literal(f64::from(i32::MIN));
        let highest = self.number_literal(f64::from(i32::MAX));
        for (operator, bound) in [
            (BinaryOperator::GreaterEqualThan, lowest),
            (BinaryOperator::LessEqualThan, highest),
        ] {
            let inside = self.number_op(operator, input, bound)?;
            self.push(inside.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(wrapped));
        }
        let integer = self.extern_value(
            KnownExtern::Truncate.signature(),
            &[input],
            ScalarKind::Number,
        );
        self.abi_extern(
            KnownExtern::DoubleToInt.signature(),
            &[integer.slot],
            result.0,
        );
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&wrapped);
        let modulo = self.modulo_uint32(input)?;
        let slow = self.wrap_uint32_to_int32(modulo)?;
        self.copy(slow.0, result.0);
        self.mark(&done);
        Ok(result)
    }
    pub(super) fn number_imul(
        &mut self,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        // Signed and unsigned inputs have identical low 32 bits. Native Int32
        // multiplication wraps those bits; Double multiplication would round
        // large products before the required modulo operation.
        let mut operand = |value| {
            if self.optimize_number_inputs
                && let Some(literal) = self.int32_literal_source(value)
            {
                return Ok(Int32Value(literal.slot));
            }
            self.coerce_int32(value)
        };
        let left = operand(left)?;
        let right = operand(right)?;
        let product = self.int32_op("Multiplication", left, right);
        Ok(if self.optimize_number_inputs {
            self.int32_temporary_number(product)
        } else {
            self.int32_number(product)
        })
    }
    fn coerce_uint32(&mut self, input: ScalarValue) -> Result<UInt32Value> {
        if let Some(source) = self.uint32_source(input) {
            return Ok(source);
        }
        let number = self.modulo_uint32(input)?;
        let result = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
        self.abi_extern(
            KnownExtern::ConvertToUInt32Double.signature(),
            &[number.slot],
            result.0,
        );
        Ok(result)
    }
    pub(super) fn scalar_binary(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        use BinaryOperator as Op;
        if bigint::bigint_comparison_kinds(left.kind, right.kind) {
            return self.bigint_comparison(operator, left, right);
        }
        if matches!(
            operator,
            Op::LessThan | Op::LessEqualThan | Op::GreaterThan | Op::GreaterEqualThan
        ) && matches!(
            (left.kind, right.kind),
            (ScalarKind::UdonInt, ScalarKind::Number) | (ScalarKind::Number, ScalarKind::UdonInt)
        ) {
            // Every Int32 is exactly representable as Double. Relational
            // Number/BigInt comparisons therefore keep their JS ordering here.
            let left = if left.kind == ScalarKind::UdonInt {
                self.int32_number(Int32Value(left.slot))
            } else {
                left
            };
            let right = if right.kind == ScalarKind::UdonInt {
                self.int32_number(Int32Value(right.slot))
            } else {
                right
            };
            return self.number_op(operator, left, right);
        }
        for kind in [
            ScalarKind::UdonULong,
            ScalarKind::UdonUInt,
            ScalarKind::UdonInt,
        ] {
            if left.kind == kind || right.kind == kind {
                return self.udon_binary(kind, operator, left, right);
            }
        }
        if left.kind == ScalarKind::UdonLong || right.kind == ScalarKind::UdonLong {
            return self.number_op(operator, left, right);
        }
        let method = match operator {
            Op::BitwiseAnd => "LogicalAnd",
            Op::BitwiseOR => "LogicalOr",
            Op::BitwiseXor => "LogicalXor",
            Op::ShiftLeft => "LeftShift",
            Op::ShiftRight => "RightShift",
            Op::ShiftRightZeroFill => {
                let left = self.coerce_uint32(left)?;
                let right = self.coerce_int32(right)?;
                let result = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
                self.abi_extern(
                    KnownExtern::UInt32RightShift.signature(),
                    &[left.0, right.0],
                    result.0,
                );
                return Ok(self.uint32_number(result));
            }
            _ => return self.number_op(operator, left, right),
        };
        let left = self.coerce_int32(left)?;
        let right = self.coerce_int32(right)?;
        let result = self.int32_op(method, left, right);
        Ok(self.int32_number(result))
    }
    /// `--why`: an operand of a bitwise or shift operator that the range proof does not keep
    /// inside Int32 is converted with a runtime ToInt32, which wraps. `count` is a shift count,
    /// which only needs `[0, 31]`, so it is not reported here.
    pub(super) fn why_int32_conversion(
        &self,
        operator: BinaryOperator,
        operand: &str,
        origin: Origin,
        value: Value,
        range: Option<integer_range::Range>,
    ) {
        use BinaryOperator as Op;
        let ty = value.ty;
        if !self.diagnostics.missed.enabled()
            || origin.end <= origin.start
            || ty != ValueType::plain(ScalarKind::Number)
            // A Number view of an Int32 cell is read from that cell, which `range_bitwise_binary`
            // reuses without a conversion, whatever range the expression had before it was lowered.
            || value
                .plain()
                .is_ok_and(|number| self.int32_source(number).is_some())
        {
            return;
        }
        let symbol = match operator {
            Op::BitwiseAnd => "&",
            Op::BitwiseOR => "|",
            Op::BitwiseXor => "^",
            Op::ShiftLeft => "<<",
            Op::ShiftRight => ">>",
            _ => return,
        };
        let range = range.filter(|range| range.matches_type(ty));
        let reason = match range {
            Some(range) if range.fits_int32() => {
                return;
            }
            // `range_int32` turns a single integer into its ToInt32 literal, with no wrap at run time.
            Some(range) if range.int32_constant().is_some() => return,
            Some(range) => format!("its range [{}, {}] leaves Int32", range.min, range.max),
            None => "no integer range is known for it".to_owned(),
        };
        self.diagnostics.missed.record(
            "int32-conversion",
            origin,
            format!(
                "the {operand} operand of `{symbol}` is converted with a runtime ToInt32 wrap: {reason}"
            ),
            None,
        );
    }
    // Number storage and results stay Double. Only the conversion into a
    // bitwise ABI operand changes: these operators already discard -0.
    pub(super) fn range_bitwise_binary(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
        left_range: Option<integer_range::Range>,
        right_range: Option<integer_range::Range>,
    ) -> Result<Option<ScalarValue>> {
        use BinaryOperator as Op;
        if !matches!(
            operator,
            Op::BitwiseAnd
                | Op::BitwiseOR
                | Op::BitwiseXor
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::ShiftRightZeroFill
        ) || left.ty != ValueType::plain(ScalarKind::Number)
            || right.ty != ValueType::plain(ScalarKind::Number)
        {
            return Ok(None);
        }
        let left_range = left_range.filter(|range| range.matches_type(left.ty));
        let right_range = right_range.filter(|range| range.matches_type(right.ty));
        let left = left.plain()?;
        let right = right.plain()?;
        if let Some(identity) = self.int32_identity_operand(operator, left, right)? {
            return Ok(Some(identity));
        }
        // The word alone represents the exact Number when the source sign is clear
        // or every possible modulo count drops at least one bit.
        let operator = if operator == Op::ShiftRightZeroFill
            && let Some(fill) = UnsignedFill::for_number(left_range, right_range)
        {
            if let Some(source) = self.int32_source(left) {
                let count = self.range_int32(right, right_range)?;
                let result = self.int32_unsigned_shift(Int32Value(source.slot), count, fill);
                return Ok(Some(self.int32_temporary_number(result)));
            }
            if fill == UnsignedFill::None {
                Op::ShiftRight
            } else {
                operator
            }
        } else {
            operator
        };
        if operator == Op::ShiftRightZeroFill
            && let Some(source) = self.uint32_source(left)
        {
            // The cell is already the ToUint32 of the operand, so only the shift is left.
            if self
                .proof
                .known_numbers
                .get(&right.slot)
                .is_some_and(|bits| f64::from_bits(*bits) == 0.0)
            {
                return Ok(Some(left));
            }
            let count = self.range_int32(right, right_range)?;
            let result = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
            self.abi_extern(
                KnownExtern::UInt32RightShift.signature(),
                &[source.0, count.0],
                result.0,
            );
            return Ok(Some(self.unsigned_shift_number(result, right_range)));
        }
        if operator == Op::BitwiseAnd
            && let Some(masked) = self.uint32_mask(left, right)
        {
            return Ok(Some(masked));
        }
        if operator == Op::ShiftRightZeroFill {
            // The range describes the exact result, but an Int32 view of a wrapped tree holds that
            // result modulo 2^32 (negative above i32::MAX), which ToUInt32 cannot take directly.
            let wrapped = self.int32_source(left).is_some();
            let shortcut = left_range.is_some_and(|range| {
                range.min >= 0
                    && range.max <= i64::from(if wrapped { i32::MAX as u32 } else { u32::MAX })
            });
            // Why a negative minimum is moved up by 2^32 before the conversion: ToUint32 of an
            // integer in [-2^31, 0) is that integer plus 2^32, and `Convert.ToUInt32` throws on a
            // negative Double.
            // A wrapped view that the range keeps inside Int32 holds that result exactly, so it
            // moves up the same way.
            let straddles = left_range.is_some_and(|range| {
                range.min >= i64::from(i32::MIN)
                    && range.min < 0
                    && range.max <= i64::from(if wrapped { i32::MAX as u32 } else { u32::MAX })
            });
            let count_is_zero = self
                .proof
                .known_numbers
                .get(&right.slot)
                .is_some_and(|bits| f64::from_bits(*bits) == 0.0);
            if straddles
                && wrapped
                && !count_is_zero
                && let Some(source) = self.int32_source(left)
            {
                let count = self.range_int32(right, right_range)?;
                return Ok(Some(
                    self.int32_unsigned_shift_by_sign(Int32Value(source.slot), count),
                ));
            }
            let left = if shortcut || straddles {
                let source = if straddles {
                    let moved = self.temporary(ScalarKind::Number);
                    self.copy(left.slot, moved.slot);
                    let zero = self.number_literal(0.0);
                    let negative = self.number_op(BinaryOperator::LessThan, moved, zero)?;
                    let done = self.label();
                    self.push(negative.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(done));
                    let modulus = self.number_literal(4294967296.0);
                    let adjusted = self.number_op(BinaryOperator::Addition, moved, modulus)?;
                    self.copy(adjusted.slot, moved.slot);
                    self.mark(&done);
                    moved
                } else {
                    left
                };
                // `x >>> 0` is the value moved into [0, 2^32): the conversion to UInt32 and back
                // would only return it.
                if self
                    .proof
                    .known_numbers
                    .get(&right.slot)
                    .is_some_and(|bits| f64::from_bits(*bits) == 0.0)
                {
                    // Why `+ 0`: a Double view that is not an Int32 cell can hold -0, which
                    // ToUint32 turns into +0; adding +0 does the same and changes nothing else.
                    if wrapped {
                        return Ok(Some(source));
                    }
                    let zero = self.number_literal(0.0);
                    return Ok(Some(self.number_op(
                        BinaryOperator::Addition,
                        source,
                        zero,
                    )?));
                }
                let result = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
                self.abi_extern(
                    KnownExtern::ConvertToUInt32Double.signature(),
                    &[source.slot],
                    result.0,
                );
                result
            } else {
                self.coerce_uint32(left)?
            };
            let count = self.range_int32(right, right_range)?;
            let result = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
            self.abi_extern(
                KnownExtern::UInt32RightShift.signature(),
                &[left.0, count.0],
                result.0,
            );
            return Ok(Some(self.unsigned_shift_number(result, right_range)));
        }
        let left = self.range_int32(left, left_range)?;
        let right = self.range_int32(right, right_range)?;
        let method = match operator {
            Op::BitwiseAnd => "LogicalAnd",
            Op::BitwiseOR => "LogicalOr",
            Op::BitwiseXor => "LogicalXor",
            Op::ShiftLeft => "LeftShift",
            Op::ShiftRight => "RightShift",
            _ => unreachable!(),
        };
        let result = self.int32_op(method, left, right);
        // The result is an Int32 that is never `-0`, so its Double view remembers the cell and a
        // comparison or a `switch` test against an integral value stays Int32.
        Ok(Some(self.int32_temporary_number(result)))
    }
    /// `x >>> count` of an exact Int32 `x` whose sign is unknown and whose count may be 0. Why the
    /// branch: a non-negative `x` shifts as the Int32 does and only the Double view is left, while the
    /// Double round trip (move up by 2^32, `ToUInt32`) is needed only for a negative `x`.
    fn int32_unsigned_shift_by_sign(&mut self, x: Int32Value, count: Int32Value) -> ScalarValue {
        let result = self.temporary(ScalarKind::Number);
        let zero = self.int32_constant(0);
        let non_negative = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[x.0, zero.0],
            non_negative.slot,
        );
        let negative = self.label();
        let end = self.label();
        self.push(non_negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(negative));
        let shifted = self.int32_op("RightShift", x, count);
        self.abi_extern(
            KnownExtern::IntToDouble.signature(),
            &[shifted.0],
            result.slot,
        );
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&negative);
        let moved = self.temporary(ScalarKind::Number);
        self.abi_extern(KnownExtern::IntToDouble.signature(), &[x.0], moved.slot);
        let modulus = self.number_literal(4294967296.0);
        let adjusted = self
            .number_op(BinaryOperator::Addition, moved, modulus)
            .expect("a Double sum has no failing case");
        let unsigned = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
        self.abi_extern(
            KnownExtern::ConvertToUInt32Double.signature(),
            &[adjusted.slot],
            unsigned.0,
        );
        let shifted = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
        self.abi_extern(
            KnownExtern::UInt32RightShift.signature(),
            &[unsigned.0, count.0],
            shifted.0,
        );
        self.abi_extern(
            KnownExtern::ConvertToDoubleUInt32.signature(),
            &[shifted.0],
            result.slot,
        );
        self.mark(&end);
        result
    }
    /// `x >>> count` as an operand of a bitwise operator, which reads it modulo 2^32: the Int32 with
    /// the bit pattern of the Uint32 result, made by an arithmetic shift and the mask that clears the
    /// bits it copied from the sign. Why the range of `x` is required: it proves a finite integer,
    /// which `range_int32` reduces modulo 2^32 without a runtime conversion of a Double. With
    /// a shared operand demand that ignores every bit the shift fills, the arithmetic shift is
    /// enough; a non-negative Int32 word needs nothing else either.
    pub(super) fn int32_unsigned_shift_operand(
        &mut self,
        expr: &Expr,
        demand: Demand,
    ) -> Result<Option<Value>> {
        let Some((left, right)) = expr.binary_operands(BinaryOperator::ShiftRightZeroFill) else {
            return Ok(None);
        };
        let number = ValueType::plain(ScalarKind::Number);
        let bounded = |range: Option<integer_range::Range>| {
            range.is_some_and(|range| {
                range.kind == integer_range::IntegerKind::Number
                    && range.min >= i64::from(i32::MIN)
                    && range.max <= i64::from(u32::MAX)
            })
        };
        let left_range = self.facts.integer_ranges.get(left.id);
        let right_range = self.facts.integer_ranges.get(right.id);
        if !self.optimize_number_inputs
            || !bounded(left_range)
            || !right_range.is_some_and(|range| range.min >= 0 && range.max <= i64::from(u32::MAX))
        {
            return Ok(None);
        }
        let x = self.expression(left)?;
        let count = self.expression(right)?;
        if x.ty != number || count.ty != number {
            // The operands are evaluated once, here, and the ordinary operator takes them as they are.
            return Ok(Some(
                self.value_binary(BinaryOperator::ShiftRightZeroFill, x, count)?
                    .into(),
            ));
        }
        // Why the cell is shifted as a Uint32 where it is one: the bits read as an Int32 would
        // take a Double round trip, and a count of at least 1 leaves a result `Convert.ToInt32`
        // takes exactly.
        if right_range.is_some_and(|range| {
            range.kind == integer_range::IntegerKind::Number && range.min >= 1 && range.max <= 31
        }) && let Some(source) = self.uint32_source(x.plain()?)
        {
            let count = self.range_int32(count.plain()?, right_range)?;
            let result = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
            self.abi_extern(
                KnownExtern::UInt32RightShift.signature(),
                &[source.0, count.0],
                result.0,
            );
            return Ok(Some(self.unsigned_shift_number(result, right_range).into()));
        }
        let x = self.range_int32(x.plain()?, left_range)?;
        let fill = UnsignedFill::for_word(
            left_range,
            self.facts.integer_ranges.possible_shift_counts(right),
            demand,
        );
        let count = self.range_int32(count.plain()?, right_range)?;
        let result = self.int32_unsigned_shift(x, count, fill);
        Ok(Some(self.int32_temporary_number(result).into()))
    }
    /// `x | 0`, `x ^ 0`, `0 | x`, `0 ^ x`, `x << 0` and `x >> 0` for an exact Int32 view `x`: ToInt32
    /// of an Int32 is itself, so the operand is the result and no extern is called.
    fn int32_identity_operand(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<Option<ScalarValue>> {
        use BinaryOperator as Op;
        let zero = |emitter: &Self, value: ScalarValue| {
            emitter
                .proof
                .known_numbers
                .get(&value.slot)
                .is_some_and(|bits| f64::from_bits(*bits) == 0.0)
        };
        let operand = match operator {
            Op::BitwiseOR | Op::BitwiseXor if zero(self, left) => right,
            Op::BitwiseOR | Op::BitwiseXor | Op::ShiftLeft | Op::ShiftRight
                if zero(self, right) =>
            {
                left
            }
            _ => return Ok(None),
        };
        Ok(self
            .int32_exact_view(Value::from(operand))?
            .is_some()
            .then_some(operand))
    }
    pub(super) fn range_int32(
        &mut self,
        input: ScalarValue,
        range: Option<integer_range::Range>,
    ) -> Result<Int32Value> {
        // A range is a proof that the value is a finite integer, so ECMAScript ToInt32 reduces to
        // its modulo step: the finiteness test and the truncation have nothing left to do.
        let Some(range) = range else {
            return self.coerce_int32(input);
        };
        self.byte_int32_view(input);
        if let Some(source) = self.int32_source(input) {
            return Ok(Int32Value(source.slot));
        }
        if range.min >= 0
            && range.max <= i64::from(i32::MAX)
            && let Some(source) = self.uint32_source(input)
        {
            let narrowed = self.uint32_to_int32(source);
            self.slots.views.record_int32(input.slot, narrowed.0);
            return Ok(narrowed);
        }
        if range.fits_int32() {
            return Ok(self.bounded_int32(input));
        }
        if let Some(constant) = range.int32_constant() {
            return Ok(self.int32_literal(constant));
        }
        let unsigned = self.temporary(ScalarKind::Number);
        // Why a negative minimum is still a plain copy: `wrap_uint32_to_int32` moves a value at or
        // above 2^31 down by 2^32 and leaves the rest, and an integer in [-2^31, 0) is already its
        // own ToInt32.
        if range.min >= i64::from(i32::MIN) && range.max <= i64::from(u32::MAX) {
            self.copy(input.slot, unsigned.slot);
        } else {
            self.integral_modulo(input, 4294967296.0, unsigned)?;
        }
        self.wrap_uint32_to_int32(unsigned)
    }
    /// `view & mask` where one side is a UInt32 view and the other a constant in `0..=i32::MAX`:
    /// the cell masked as a UInt32 is an Int32 value, so no operand is converted through a Double.
    fn uint32_mask(&mut self, left: ScalarValue, right: ScalarValue) -> Option<ScalarValue> {
        let constant = |emitter: &Self, value: ScalarValue| {
            let number = emitter.known_number(value)?;
            int32_value(number, NegativeZero::Zero).and_then(|number| u32::try_from(number).ok())
        };
        let (source, mask) = match (self.uint32_source(left), self.uint32_source(right)) {
            (Some(source), _) => (source, constant(self, right)?),
            (None, Some(source)) => (source, constant(self, left)?),
            (None, None) => return None,
        };
        let mask = UInt32Value(self.integer_slot("SystemUInt32", mask.to_string()));
        let result = UInt32Value(self.integer_slot("SystemUInt32", "0".into()));
        self.abi_extern(
            KnownExtern::UInt32LogicalAnd.signature(),
            &[source.0, mask.0],
            result.0,
        );
        let narrowed = self.uint32_to_int32(result);
        Some(self.int32_temporary_number(narrowed))
    }
    pub(super) fn bitwise_not(&mut self, input: ScalarValue) -> Result<ScalarValue> {
        if input.kind == ScalarKind::UdonInt {
            let mask = self.literal(ScalarKind::UdonInt, "-1".into());
            return self.udon_int_binary(BinaryOperator::BitwiseXor, input, mask);
        }
        let value = self.coerce_int32(input)?;
        let mask = self.int32_literal(-1);
        let result = self.int32_op("LogicalXor", value, mask);
        Ok(self.int32_number(result))
    }
}
