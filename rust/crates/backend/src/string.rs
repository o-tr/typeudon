use super::*;
use crate::fold::Const;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    pub(super) fn string_relational(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
    ) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::Boolean);
        let no = self.literal(ScalarKind::Boolean, "false".into());
        self.copy(no.slot, result.slot);
        // Undefined causes numeric NaN comparison, never CLR null-string order.
        // Both operands have already been evaluated before testing their tags.
        if left.ty.payload.is_none() || right.ty.payload.is_none() {
            return Ok(result);
        }
        let done = self.label();
        for value in [left, right] {
            if value.ty.undefined {
                let present = self.is_present(value);
                self.push(present.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(done));
            }
        }
        let left = left.present().plain()?;
        let right = right.present().plain()?;
        let left_length = self.utf16_length(left);
        let right_length = self.utf16_length(right);
        let count = self.temporary(ScalarKind::Number);
        self.copy(right_length.slot, count.slot);
        let left_shorter =
            self.scalar_binary(BinaryOperator::LessThan, left_length, right_length)?;
        let compare = self.label();
        self.push(left_shorter.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(compare));
        self.copy(left_length.slot, count.slot);
        self.mark(&compare);
        let count = self.bounded_int32(count);
        let start = self.int32_constant(0);
        let ordinal = self.int32_temporary();
        self.abi_extern(
            KnownExtern::StringCompareOrdinal.signature(),
            &[left.slot, start.0, right.slot, start.0, count.0],
            ordinal.0,
        );
        let comparison = self.int32_number(ordinal);
        let zero = self.number_literal(0.0);
        let equal_prefix = self.scalar_binary(BinaryOperator::StrictEquality, comparison, zero)?;
        let ordered = self.label();
        self.push(equal_prefix.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(ordered));
        let length_difference =
            self.scalar_binary(BinaryOperator::Subtraction, left_length, right_length)?;
        self.copy(length_difference.slot, comparison.slot);
        self.mark(&ordered);
        let value = self.scalar_binary(operator, comparison, zero)?;
        self.copy(value.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }
    pub(super) fn string_to_string(
        &mut self,
        receiver: Value,
        optional_receiver: bool,
    ) -> Result<Value> {
        ensure!(
            receiver.ty.payload == Some(PayloadKind::Scalar(ScalarKind::String)),
            "String.toString requires an actual string payload"
        );
        if !optional_receiver {
            receiver.plain()?;
            return Ok(receiver);
        }
        if !receiver.ty.nullable() {
            return Ok(receiver);
        }
        let result =
            self.allocate(ValueType::plain(ScalarKind::String).join(ValueType::UNDEFINED)?);
        let absent = self.label();
        let end = self.label();
        let zero = self.tag_literal(0);
        let present = self.tags_equal(receiver.tag_slot(), zero);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        self.copy_value(receiver.present(), result)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        let undefined = self.allocate(ValueType::UNDEFINED);
        self.copy_value(undefined, result)?;
        self.mark(&end);
        Ok(result)
    }

    fn utf16_length(&mut self, receiver: ScalarValue) -> ScalarValue {
        let length = self.extern_value(
            KnownExtern::StringGetLength.signature(),
            &[receiver],
            ScalarKind::UdonInt,
        );
        self.extern_value(
            KnownExtern::IntToDouble.signature(),
            &[length],
            ScalarKind::Number,
        )
    }

    pub(super) fn string_op_call(
        &mut self,
        operation: StringOp,
        arguments: &[Value],
    ) -> Result<ScalarValue> {
        let text = arguments[0].plain()?;
        ensure!(
            text.kind == ScalarKind::String,
            "SystemStringOps requires an actual string"
        );
        match operation {
            StringOp::Length => {
                let result = self.temporary(ScalarKind::UdonInt);
                self.abi_extern(
                    KnownExtern::StringGetLength.signature(),
                    &[text.slot],
                    result.slot,
                );
                Ok(result)
            }
            StringOp::CharCodeAt => {
                let index = arguments[1].plain()?;
                ensure!(
                    index.kind == ScalarKind::UdonInt,
                    "SystemStringOps.CharCodeAt requires an actual Int32 position"
                );
                // The string indexer is not exposed to Udon; UdonSharp reads a one-element
                // char array and widens the char, so the stub lowers to the same externs.
                let one = self.literal(ScalarKind::UdonInt, "1".into());
                let zero = self.literal(ScalarKind::UdonInt, "0".into());
                let array = self.heap_cell("char_array", "SystemCharArray");
                self.abi_extern(
                    KnownExtern::StringToCharArrayInt32Int32.signature(),
                    &[text.slot, index.slot, one.slot],
                    array,
                );
                let unit = self.heap_cell("char", "SystemChar");
                self.abi_extern(
                    KnownExtern::CharArrayGet.signature(),
                    &[array, zero.slot],
                    unit,
                );
                let result = self.temporary(ScalarKind::UdonInt);
                self.abi_extern(
                    KnownExtern::ConvertToInt32Char.signature(),
                    &[unit],
                    result.slot,
                );
                Ok(result)
            }
            StringOp::Replace => {
                let from = arguments[1].plain()?;
                let to = arguments[2].plain()?;
                ensure!(
                    from.kind == ScalarKind::String && to.kind == ScalarKind::String,
                    "SystemStringOps.Replace requires actual strings"
                );
                let result = self.temporary(ScalarKind::String);
                self.abi_extern(
                    KnownExtern::StringReplace.signature(),
                    &[text.slot, from.slot, to.slot],
                    result.slot,
                );
                Ok(result)
            }
            StringOp::Substring => {
                let start = arguments[1].plain()?;
                let length = arguments[2].plain()?;
                ensure!(
                    start.kind == ScalarKind::UdonInt && length.kind == ScalarKind::UdonInt,
                    "SystemStringOps.Substring requires actual Int32 positions"
                );
                let result = self.temporary(ScalarKind::String);
                self.abi_extern(
                    KnownExtern::StringSubstring.signature(),
                    &[text.slot, start.slot, length.slot],
                    result.slot,
                );
                Ok(result)
            }
        }
    }

    pub(super) fn string_length(&mut self, receiver: Value) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "String.length requires an actual string"
        );
        Ok(self.utf16_length(receiver))
    }

    pub(super) fn string_slice(
        &mut self,
        receiver: Value,
        values: &[Value],
    ) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "String.slice requires an actual string"
        );
        let length = self.utf16_length(receiver);
        let (start_index, count_index) = self.slice_bounds(length, values, &Default::default())?;
        let result = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, start_index.0, count_index.0],
            result.slot,
        );
        Ok(result)
    }
}

/// `System.StringComparison.Ordinal`, which compares UTF-16 code units as JavaScript does.
const ORDINAL_STRING_COMPARISON: i32 = 4;

impl Emitter<'_> {
    /// A number argument as a present Number: `undefined` and `null` stand for the two numbers
    /// given, which each caller takes from what its method does with the absent value.
    fn number_argument(
        &mut self,
        argument: Value,
        if_undefined: f64,
        if_null: f64,
        refusal: &str,
    ) -> Result<ScalarValue> {
        let ty = argument.ty;
        if !(ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
            || (ty.payload.is_none() && ty.nullable()))
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::Refusal,
                format_args!("{refusal}"),
            ));
        };
        if !ty.nullable() {
            return argument.plain();
        }
        let result = self.temporary(ScalarKind::Number);
        let done = self.label();
        let tag = self.tag(argument);
        for (possible, discriminator, number) in
            [(ty.null, 1, if_null), (ty.undefined, 2, if_undefined)]
        {
            if possible {
                let absent = self.tag_literal(discriminator);
                let matched = self.tags_equal(tag, absent);
                let next = self.label();
                self.push(matched.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(next));
                let number = self.number_literal(number);
                self.copy(number.slot, result.slot);
                self.buffer.code.push(Instruction::Jump(done));
                self.mark(&next);
            }
        }
        if ty.payload.is_some() {
            let number = argument.present().plain()?;
            self.copy(number.slot, result.slot);
        }
        self.mark(&done);
        Ok(result)
    }

    /// The position argument of `charAt`, `charCodeAt` or `codePointAt`, not yet bounded.
    fn position_argument(&mut self, position: Value, what: &str) -> Result<ScalarValue> {
        // A constant or a proven index is a present Number. `NaN` counts as 0, so both absent
        // values give it.
        let position = self.number_argument(
            position,
            f64::NAN,
            0.0,
            &format!("{what} takes a number position"),
        )?;
        self.integer_or_infinity(position)
    }

    fn position_nonnegative(&mut self, index: ScalarValue) -> bool {
        matches!(self.slot_constant(index.slot), Some(Const::F64(n)) if n >= 0.0)
            || self.proof.index_operands.contains(&index.slot)
    }

    /// The test of a position, a whole number already, against the length of a string.
    fn require_position(
        &mut self,
        index: ScalarValue,
        length: ScalarValue,
        outside: LabelId,
    ) -> Result<integer::Int32Value> {
        let nonnegative = self.position_nonnegative(index);
        let index = integer::ElementIndex::Number {
            index,
            length: Some(length),
            whole: true,
        };
        self.require_element_index(index, nonnegative, outside)
    }

    /// `text.charCodeAt(position)`: the UTF-16 unit at the position truncated toward zero (`NaN`
    /// counts as 0), and `NaN` when the position is outside the text.
    /// The code points of a string as an array of strings, for `[...text]`. Why a call of the
    /// compiler-owned helper and not inline code: the loop is the `for...of` over a string, which
    /// the helper source writes once. Without the helper the driver is asked to add it.
    pub(super) fn string_code_points(&mut self, text: Value) -> Result<Value> {
        let Some(function) = self.program.string_chars else {
            return Err(crate::refusals::ask(
                crate::refusals::RuleId::HelperAsk,
                typeudon_hir::DYNAMIC_STRING_CHARS,
            ));
        };
        self.invoke_helper(function, vec![text])?
            .context("the string helper returns its array")
    }

    /// Whether the range solve puts the position inside the text at every visit.
    pub(super) fn text_position_proven(&self, text: &Expr, position: ExprId) -> bool {
        // Why only a local after a suspension: another event can assign a shorter string to a
        // field while the job waits, and no other event reaches a local.
        // Why no element of an array in the path: the solve keeps the length of `rows[r]` across a
        // store into `rows`, so the position can be proven against a string no longer there.
        fn named(expr: &Expr) -> bool {
            match &expr.kind {
                ExprKind::Local(_) | ExprKind::This => true,
                ExprKind::Get { receiver, .. } => receiver.as_deref().is_none_or(named),
                _ => false,
            }
        }
        named(text)
            && (matches!(text.kind, ExprKind::Local(_)) || !self.after_suspension(text.id))
            && self.facts.integer_ranges.inside(text.id, position)
    }

    /// `text.charAt(position)` for a position proven inside the text, which is then a whole
    /// number there is a unit at.
    pub(super) fn string_char_at_inside(
        &mut self,
        receiver: Value,
        position: Value,
    ) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "charAt requires an actual string receiver"
        );
        let position =
            self.number_argument(position, f64::NAN, 0.0, "charAt takes a number position")?;
        let at = self.bounded_int32(position);
        let result = self.temporary(ScalarKind::String);
        let one = self.int32_constant(1);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, at.0, one.0],
            result.slot,
        );
        Ok(result)
    }

    /// `text.charCodeAt(position)` for a position proven inside the text.
    pub(super) fn string_unit_at(
        &mut self,
        receiver: Value,
        position: Value,
    ) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        let position = self.number_argument(
            position,
            f64::NAN,
            0.0,
            "charCodeAt takes a number position",
        )?;
        let at = self.bounded_int32(position);
        let result = self.temporary(ScalarKind::Number);
        let code = self.read_unit(receiver, at.0, result.slot);
        self.slots.views.record_int32(result.slot, code.0);
        Ok(result)
    }

    /// Reads the UTF-16 unit at the Int32 cell `at` of a text into a Double cell.
    fn read_unit(
        &mut self,
        receiver: ScalarValue,
        at: SlotId,
        result: SlotId,
    ) -> crate::integer::Int32Value {
        let one = self.literal(ScalarKind::UdonInt, "1".into());
        let first = self.literal(ScalarKind::UdonInt, "0".into());
        let units = self.heap_cell("char_array", "SystemCharArray");
        self.abi_extern(
            KnownExtern::StringToCharArrayInt32Int32.signature(),
            &[receiver.slot, at, one.slot],
            units,
        );
        let unit = self.heap_cell("char", "SystemChar");
        self.abi_extern(
            KnownExtern::CharArrayGet.signature(),
            &[units, first.slot],
            unit,
        );
        let code = self.int32_temporary();
        self.abi_extern(KnownExtern::ConvertToInt32Char.signature(), &[unit], code.0);
        self.abi_extern(KnownExtern::IntToDouble.signature(), &[code.0], result);
        code
    }

    pub(super) fn string_char_code_at(
        &mut self,
        receiver: Value,
        position: Value,
    ) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "charCodeAt requires an actual string receiver"
        );
        let nan = self.number_literal(f64::NAN);
        let result = self.temporary(ScalarKind::Number);
        self.copy(nan.slot, result.slot);
        let index = self.position_argument(position, "charCodeAt")?;
        let length = self.utf16_length(receiver);
        let done = self.label();
        let at = self.require_position(index, length, done)?;
        self.read_unit(receiver, at.0, result.slot);
        self.mark(&done);
        Ok(result)
    }

    /// `text.codePointAt(position)`: the code point that starts at the position truncated toward
    /// zero (`NaN` counts as 0), which a high surrogate followed by a low one makes a single
    /// astral value, and `undefined` when the position is outside the text.
    pub(super) fn string_code_point_at(
        &mut self,
        receiver: Value,
        position: Value,
    ) -> Result<Value> {
        let index = self.position_argument(position, "codePointAt")?;
        let first = self.string_char_code_at(receiver, index.into())?;
        let one = self.number_literal(1.0);
        let following = self.scalar_binary(BinaryOperator::Addition, index, one)?;
        let second = self.string_char_code_at(receiver, following.into())?;
        let mut ty = ValueType::plain(ScalarKind::Number);
        ty.undefined = true;
        let result = self.allocate(ty);
        let (payload, tag) = (result.slot(), result.tag_slot());
        let outside = self.out_of_range_label();
        let done = self.label();
        // `charCodeAt` gives NaN outside the text, so the first unit is unequal to itself there.
        let inside = self.scalar_binary(BinaryOperator::StrictEquality, first, first)?;
        self.push(inside.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(outside));
        let present = self.tag_literal(0);
        self.copy(present, tag);
        self.copy(first.slot, payload);
        let high_floor = self.number_literal(55296.0);
        let high_ceiling = self.number_literal(56319.0);
        let low_floor = self.number_literal(56320.0);
        let low_ceiling = self.number_literal(57343.0);
        // A NaN second unit fails each comparison, so a high surrogate at the end stays alone.
        for (value, operator, bound) in [
            (first, BinaryOperator::GreaterEqualThan, high_floor),
            (first, BinaryOperator::LessEqualThan, high_ceiling),
            (second, BinaryOperator::GreaterEqualThan, low_floor),
            (second, BinaryOperator::LessEqualThan, low_ceiling),
        ] {
            let test = self.scalar_binary(operator, value, bound)?;
            self.push(test.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
        }
        let high = self.scalar_binary(BinaryOperator::Subtraction, first, high_floor)?;
        let scale = self.number_literal(1024.0);
        let high = self.scalar_binary(BinaryOperator::Multiplication, high, scale)?;
        let low = self.scalar_binary(BinaryOperator::Subtraction, second, low_floor)?;
        let sum = self.scalar_binary(BinaryOperator::Addition, high, low)?;
        let offset = self.number_literal(65536.0);
        let point = self.scalar_binary(BinaryOperator::Addition, sum, offset)?;
        self.copy(point.slot, payload);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&outside);
        let undefined = self.tag_literal(2);
        self.copy(undefined, tag);
        self.mark(&done);
        Ok(result)
    }

    /// `text.repeat(count)`. A `proved` call (`repeat_is_proved`) builds the result directly;
    /// every other one first checks the count as ECMAScript does (ToIntegerOrInfinity, then a
    /// `RangeError` for a negative or infinite count) and the result length against Node's string
    /// length limit, which also throws a `RangeError` there.
    pub(super) fn string_repeat(
        &mut self,
        receiver: Value,
        count: Value,
        proved: bool,
    ) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        let count = count.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String && count.kind == ScalarKind::Number,
            "repeat requires an actual string receiver and number count"
        );
        if proved {
            return self.repeat_pieces(receiver, count);
        }
        if self.mode.validating || self.mode.unreachable {
            return Ok(self.temporary(ScalarKind::String));
        }
        let times = self.repeat_count(receiver, count)?;
        self.repeat_pieces(receiver, times)
    }

    /// The integer count of an unproved `repeat`, after raising the `RangeError` Node throws for a
    /// negative or infinite count (reason 3) and for a result past its string length (reason 4).
    /// The structured diagnostic carries the original count, as Node's message does.
    fn repeat_count(&mut self, receiver: ScalarValue, count: ScalarValue) -> Result<ScalarValue> {
        let zero = self.number_literal(0.0);
        let invalid_count = self.out_of_range_label();
        let invalid_length = self.out_of_range_label();
        let ready = self.label();
        // A copy: the position of a constant count is a shared constant, and this is written below.
        let position = self.integer_or_infinity(count)?;
        let times = self.temporary(ScalarKind::Number);
        self.copy(position.slot, times.slot);
        let nonnegative = self.scalar_binary(BinaryOperator::GreaterEqualThan, times, zero)?;
        self.push(nonnegative.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(invalid_count));
        let infinity = self.number_literal(f64::INFINITY);
        let finite = self.scalar_binary(BinaryOperator::LessThan, times, infinity)?;
        self.push(finite.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(invalid_count));
        // An empty receiver repeats to the empty string whatever the finite count, so its product
        // of 0 passes; any other product is exact up to the limit, which is far below 2 ** 53.
        let length = self.utf16_length(receiver);
        let total = self.scalar_binary(BinaryOperator::Multiplication, length, times)?;
        let limit = self.number_literal(analysis::exception_flow::MAX_STRING_LENGTH as f64);
        let fits = self.scalar_binary(BinaryOperator::LessEqualThan, total, limit)?;
        self.push(fits.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(invalid_length));
        self.buffer.code.push(Instruction::Jump(ready));
        for (label, reason) in [(invalid_count, 3), (invalid_length, 4)] {
            self.mark(&label);
            let error = self.allocation_error(count, reason);
            self.capture_exception(error)?;
            self.raise()?;
        }
        self.mark(&ready);
        // An empty receiver gives no piece to double, so a large count costs nothing.
        let empty = self.scalar_binary(BinaryOperator::StrictEquality, length, zero)?;
        let skip = self.label();
        self.push(empty.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(skip));
        self.copy(zero.slot, times.slot);
        self.mark(&skip);
        Ok(times)
    }

    /// `receiver` concatenated `count` times, for a count that is a non-negative integer.
    fn repeat_pieces(&mut self, receiver: ScalarValue, count: ScalarValue) -> Result<ScalarValue> {
        // Doubling copies the result a bounded number of times; adding one copy per count would
        // copy it quadratically.
        let result = self.temporary(ScalarKind::String);
        let empty = self.literal(ScalarKind::String, String::new());
        self.copy(empty.slot, result.slot);
        let piece = self.temporary(ScalarKind::String);
        self.copy(receiver.slot, piece.slot);
        let remaining = self.temporary(ScalarKind::Number);
        self.copy(count.slot, remaining.slot);
        let zero = self.number_literal(0.0);
        let one = self.number_literal(1.0);
        let two = self.number_literal(2.0);
        let head = self.label();
        let skip = self.label();
        let done = self.label();
        self.mark(&head);
        let more = self.scalar_binary(BinaryOperator::GreaterThan, remaining, zero)?;
        self.push(more.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let parity = self.scalar_binary(BinaryOperator::Remainder, remaining, two)?;
        let odd = self.scalar_binary(BinaryOperator::StrictEquality, parity, one)?;
        self.push(odd.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(skip));
        let joined = self.concat(result, piece)?;
        self.copy(joined.slot, result.slot);
        self.mark(&skip);
        let rest = self.scalar_binary(BinaryOperator::Subtraction, remaining, parity)?;
        let half = self.scalar_binary(BinaryOperator::Division, rest, two)?;
        self.copy(half.slot, remaining.slot);
        // Why not double first: the last piece is never used, and doubling it can allocate twice
        // the result.
        let again = self.scalar_binary(BinaryOperator::GreaterThan, remaining, zero)?;
        self.push(again.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let doubled = self.concat(piece, piece)?;
        self.copy(doubled.slot, piece.slot);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&done);
        Ok(result)
    }

    /// `text[index]`: the one-unit string at an index that is a whole number inside the text, and
    /// `undefined` for every other number, because the property key of a fraction, a negative or
    /// `NaN` is not an index. (Unlike `charAt`, a fraction is not truncated.)
    ///
    /// `inside` is set when a loop guard `index < text.length` proves the index is a whole number
    /// in range, so the read is the one-unit string and nothing else.
    pub(super) fn string_index_read(
        &mut self,
        receiver: Value,
        index: Value,
        inside: bool,
    ) -> Result<Value> {
        let text = receiver.plain()?;
        ensure!(
            text.kind == ScalarKind::String,
            "a string index read requires an actual string"
        );
        if !(index.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AStringIsIndexedByANumber,
                format_args!("a string is indexed by a number that is present"),
            ));
        };
        // An index of `null` or `undefined` names the property "null" or "undefined", which a
        // string does not have, so the read is `undefined`.
        let present_index = index.ty.nullable().then(|| self.is_present(index));
        let index = index.present().plain()?;
        if inside {
            let result = self.allocate(ValueType::plain(ScalarKind::String));
            let at = self.bounded_int32(index);
            let one = self.int32_constant(1);
            self.abi_extern(
                KnownExtern::StringSubstring.signature(),
                &[text.slot, at.0, one.0],
                result.slot(),
            );
            return Ok(result);
        }
        let mut ty = ValueType::plain(ScalarKind::String);
        ty.undefined = true;
        let result = self.allocate(ty);
        let (payload, tag) = (result.slot(), result.tag_slot());
        let undefined = self.tag_literal(2);
        self.copy(undefined, tag);
        let outside = self.label();
        if let Some(present) = present_index {
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(outside));
        }
        let length = self.utf16_length(text);
        let nonnegative = self.position_nonnegative(index);
        let test = integer::ElementIndex::Number {
            index,
            length: Some(length),
            whole: false,
        };
        let at = self.require_element_index(test, nonnegative, outside)?;
        let one = self.int32_constant(1);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[text.slot, at.0, one.0],
            payload,
        );
        let present = self.tag_literal(0);
        self.copy(present, tag);
        self.mark(&outside);
        Ok(result)
    }

    /// `text.charAt(position)`: the one-unit string at the position truncated toward zero (`NaN`
    /// counts as 0), and the empty string when the position is outside the text.
    fn string_char_at(&mut self, receiver: Value, position: Value) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "charAt requires an actual string receiver"
        );
        let result = self.temporary(ScalarKind::String);
        let empty = self.literal(ScalarKind::String, String::new());
        self.copy(empty.slot, result.slot);
        let index = self.position_argument(position, "charAt")?;
        let length = self.utf16_length(receiver);
        let done = self.label();
        let at = self.require_position(index, length, done)?;
        let one = self.int32_constant(1);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, at.0, one.0],
            result.slot,
        );
        self.mark(&done);
        Ok(result)
    }

    /// A string argument as ECMAScript's `ToString` reads it: TypeScript types `words[i]` as a
    /// string although it can be `undefined`, which the call converts and searches for or joins.
    fn string_argument(&mut self, argument: Value, refusal: &str) -> Result<ScalarValue> {
        let ty = argument.ty;
        if !(ty.payload == Some(PayloadKind::Scalar(ScalarKind::String))
            || (ty.payload.is_none() && ty.nullable()))
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::Refusal,
                format_args!("{refusal}"),
            ));
        };
        self.primitive_to_text(argument, false)
    }

    /// `text.concat(...strings)`: the receiver followed by every argument, which TypeScript types
    /// as a string, in order.
    fn string_concat(&mut self, receiver: Value, arguments: &[Value]) -> Result<ScalarValue> {
        let mut text = receiver.plain()?;
        ensure!(
            text.kind == ScalarKind::String,
            "concat requires an actual string receiver"
        );
        for argument in arguments {
            let argument = self.string_argument(*argument, "concat takes strings")?;
            text = self.concat(text, argument)?;
        }
        Ok(text)
    }

    /// `text.lastIndexOf(search)`: the last position at which the text holds `search`, compared by
    /// UTF-16 unit, or `-1`. An empty search matches at the end.
    /// The start position of `lastIndexOf`: +Infinity (the length) unless the argument is a number
    /// that is not `NaN`, in which case it is truncated and clamped into the text.
    fn last_index_start(&mut self, position: Value, length: ScalarValue) -> Result<ScalarValue> {
        if position.ty == ValueType::UNDEFINED {
            return Ok(length);
        }
        // `ToNumber`: `undefined` is `NaN`, which searches from the end, and `null` is 0.
        let plain = self.number_argument(
            position,
            f64::NAN,
            0.0,
            "lastIndexOf takes a number position",
        )?;
        let result = self.temporary(ScalarKind::Number);
        self.copy(length.slot, result.slot);
        let end = self.label();
        let known = self.scalar_binary(BinaryOperator::StrictEquality, plain, plain)?;
        self.push(known.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let clamped = self.index_endpoint(
            Some(plain.into()),
            length,
            length,
            slice::IndexMode::Clamped,
        )?;
        self.copy(clamped.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }

    /// `text.lastIndexOf(search, position)`: the last match that starts at or before the position,
    /// where an absent, `undefined` or `NaN` position is +Infinity and any other is clamped into
    /// the text (unlike `indexOf`, whose `NaN` is 0).
    fn string_last_index_of(
        &mut self,
        receiver: Value,
        needle: Value,
        position: Option<Value>,
    ) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "lastIndexOf requires an actual string receiver"
        );
        let needle = self.string_argument(needle, "lastIndexOf takes a string")?;
        let length = self.utf16_length(receiver);
        let needle_length = self.utf16_length(needle);
        let zero = self.number_literal(0.0);
        let one = self.number_literal(1.0);
        let result = self.temporary(ScalarKind::Number);
        let missing = self.number_literal(-1.0);
        self.copy(missing.slot, result.slot);
        let index = self.temporary(ScalarKind::Number);
        let last = self.scalar_binary(BinaryOperator::Subtraction, length, needle_length)?;
        self.copy(last.slot, index.slot);
        if let Some(position) = position {
            let start = self.last_index_start(position, length)?;
            let before = self.scalar_binary(BinaryOperator::LessThan, start, last)?;
            let keep = self.label();
            self.push(before.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(keep));
            self.copy(start.slot, index.slot);
            self.mark(&keep);
        }
        let head = self.label();
        let done = self.label();
        let next = self.label();
        self.mark(&head);
        let inside = self.scalar_binary(BinaryOperator::GreaterEqualThan, index, zero)?;
        self.push(inside.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let equal = self.string_window_equal(receiver, needle, index, needle_length);
        self.push(equal.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(next));
        self.copy(index.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&next);
        let below = self.scalar_binary(BinaryOperator::Subtraction, index, one)?;
        self.copy(below.slot, index.slot);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&done);
        Ok(result)
    }

    /// `text.substr(from, length)`: the start is relative to the end when negative and clamped into
    /// the text, the length defaults to the rest and is cut to what the text has left, and `NaN`
    /// counts as 0.
    fn string_substr(&mut self, receiver: Value, arguments: &[Value]) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "substr requires an actual string receiver"
        );
        let length = self.utf16_length(receiver);
        let zero = self.number_literal(0.0);
        let start = self.index_endpoint(
            arguments.first().copied(),
            zero,
            length,
            slice::IndexMode::Relative,
        )?;
        let wanted = self.index_endpoint(
            arguments.get(1).copied(),
            length,
            length,
            slice::IndexMode::Clamped,
        )?;
        let left = self.scalar_binary(BinaryOperator::Subtraction, length, start)?;
        let count = self.extern_value(
            KnownExtern::MathMin.signature(),
            &[wanted, left],
            ScalarKind::Number,
        );
        let from = self.bounded_int32(start);
        let take = self.bounded_int32(count);
        let result = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, from.0, take.0],
            result.slot,
        );
        Ok(result)
    }

    /// `text.substring(start, end)`: both ends truncated and clamped into the text (`NaN` counts
    /// as 0, a missing end is the length), then ordered, so the arguments may come in either order.
    fn string_substring(&mut self, receiver: Value, arguments: &[Value]) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "substring requires an actual string receiver"
        );
        let length = self.utf16_length(receiver);
        let zero = self.number_literal(0.0);
        let start = self.index_endpoint(
            arguments.first().copied(),
            zero,
            length,
            slice::IndexMode::Clamped,
        )?;
        let end = self.index_endpoint(
            arguments.get(1).copied(),
            length,
            length,
            slice::IndexMode::Clamped,
        )?;
        let lower = self.extern_value(
            KnownExtern::MathMin.signature(),
            &[start, end],
            ScalarKind::Number,
        );
        let upper = self.extern_value(
            KnownExtern::MathMax.signature(),
            &[start, end],
            ScalarKind::Number,
        );
        let count = self.scalar_binary(BinaryOperator::Subtraction, upper, lower)?;
        let from = self.bounded_int32(lower);
        let take = self.bounded_int32(count);
        let result = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, from.0, take.0],
            result.slot,
        );
        Ok(result)
    }

    /// `String.fromCharCode(...codes)`: each `code` taken modulo 2^16 (ToUint16) as one unit, so a
    /// `NaN` or infinite code gives the unit 0, joined in argument order.
    pub(super) fn string_from_char_code(&mut self, codes: &[Value]) -> Result<ScalarValue> {
        let mut result: Option<ScalarValue> = None;
        for code in codes {
            let code = self.number_argument(
                *code,
                f64::NAN,
                0.0,
                "String.fromCharCode takes a number code",
            )?;
            let unit = self.modulo_unsigned(code, 65536.0)?;
            let integer = self.bounded_int32(unit);
            let character = self.heap_cell("char", "SystemChar");
            self.abi_extern(
                KnownExtern::ConvertToChar.signature(),
                &[integer.0],
                character,
            );
            let text = self.temporary(ScalarKind::String);
            self.abi_extern(
                KnownExtern::CharToString.signature(),
                &[character],
                text.slot,
            );
            result = Some(match result {
                None => text,
                Some(prefix) => self.concat(prefix, text)?,
            });
        }
        Ok(result.unwrap_or_else(|| self.literal(ScalarKind::String, String::new())))
    }

    /// `text.split(separator)` with a string separator. The pieces are cut at each ordinal match,
    /// so a separator that is not found leaves the whole text and an empty text leaves one empty
    /// piece; an empty separator cuts between UTF-16 units, which leaves no piece for an empty text.
    pub(super) fn string_split(
        &mut self,
        receiver: Value,
        arguments: &[Value],
        density: ArrayDensity,
    ) -> Result<Value> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "split requires an actual string receiver"
        );
        let [separator, limit @ ..] = arguments else {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::SplitTakesAStringSeparatorAndA,
                format_args!("split takes a string separator and a limit"),
            ));
        };
        if !((separator.ty.payload == Some(PayloadKind::Scalar(ScalarKind::String))
            || (separator.ty.payload.is_none() && separator.ty.nullable()))
            && limit.len() <= 1)
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::SplitTakesAStringSeparatorAndA2,
                format_args!("split takes a string separator and a number limit"),
            ));
        };
        // An `undefined` separator splits nothing (the whole text is the one piece); `null` is
        // converted to the text "null".
        let undefined_separator = if separator.ty.undefined {
            let tag = self.tag(*separator);
            let undefined = self.tag_literal(2);
            Some(self.tags_equal(tag, undefined))
        } else {
            None
        };
        let separator = self.primitive_to_text(*separator, false)?;
        // The pieces still allowed: the limit as ToUint32 makes it, or every piece when none is
        // given. Each piece counts one off before it is added.
        let remaining = self.temporary(ScalarKind::Number);
        let all = self.number_literal(4294967295.0);
        self.copy(all.slot, remaining.slot);
        // An `undefined` limit is an absent one.
        if let Some(limit) = limit
            .first()
            .filter(|limit| limit.ty != ValueType::UNDEFINED)
        {
            // An `undefined` limit is the largest one; `null` is 0.
            let limit =
                self.number_argument(*limit, 4294967295.0, 0.0, "split takes a number limit")?;
            let count = self.modulo_unsigned(limit, 4294967296.0)?;
            self.copy(count.slot, remaining.slot);
        }
        let pieces =
            self.array_literal(ArrayElementKind::Scalar(ScalarKind::String), &[], density)?;
        let length = self.int32_temporary();
        self.abi_extern(
            KnownExtern::StringGetLength.signature(),
            &[receiver.slot],
            length.0,
        );
        let separator_length = self.int32_temporary();
        self.abi_extern(
            KnownExtern::StringGetLength.signature(),
            &[separator.slot],
            separator_length.0,
        );
        let zero = self.int32_constant(0);
        let one = self.int32_constant(1);
        let start = self.int32_temporary();
        self.copy(zero.0, start.0);
        let done = self.label();
        let by_separator = self.label();
        let last = self.label();
        if let Some(undefined) = undefined_separator {
            let defined = self.label();
            self.push(undefined.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(defined));
            self.split_room(remaining, done)?;
            self.buffer.code.push(Instruction::Jump(last));
            self.mark(&defined);
        }
        let empty = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntEq.signature(),
            &[separator_length.0, zero.0],
            empty.slot,
        );
        self.push(empty.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(by_separator));
        // An empty separator: one piece per unit.
        let each = self.label();
        self.mark(&each);
        self.split_room(remaining, done)?;
        let more = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[start.0, length.0],
            more.slot,
        );
        self.push(more.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let unit = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, start.0, one.0],
            unit.slot,
        );
        self.split_take(pieces, unit, remaining)?;
        self.abi_extern(KnownExtern::IntAdd.signature(), &[start.0, one.0], start.0);
        self.buffer.code.push(Instruction::Jump(each));
        // A separator: cut at each match, then keep the rest.
        self.mark(&by_separator);
        let ordinal = self.enum_literal("SystemStringComparison", ORDINAL_STRING_COMPARISON);
        let next = self.label();
        self.mark(&next);
        self.split_room(remaining, done)?;
        let found = self.int32_temporary();
        self.abi_extern(
            KnownExtern::StringIndexOfComparison.signature(),
            &[receiver.slot, separator.slot, start.0, ordinal],
            found.0,
        );
        let present = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[found.0, zero.0],
            present.slot,
        );
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(last));
        let piece_length = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[found.0, start.0],
            piece_length.0,
        );
        let piece = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, start.0, piece_length.0],
            piece.slot,
        );
        self.split_take(pieces, piece, remaining)?;
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[found.0, separator_length.0],
            start.0,
        );
        self.buffer.code.push(Instruction::Jump(next));
        self.mark(&last);
        let rest_length = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[length.0, start.0],
            rest_length.0,
        );
        let rest = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[receiver.slot, start.0, rest_length.0],
            rest.slot,
        );
        self.split_take(pieces, rest, remaining)?;
        self.mark(&done);
        Ok(pieces)
    }

    /// Ends the split when the limit has been reached. It is asked before the next separator is
    /// searched for, so a split that is complete costs no more scanning or copying.
    fn split_room(&mut self, remaining: ScalarValue, done: LabelId) -> Result<()> {
        let zero = self.number_literal(0.0);
        let room = self.scalar_binary(BinaryOperator::GreaterThan, remaining, zero)?;
        self.push(room.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        Ok(())
    }

    /// Adds `piece` to the pieces of a split and counts it against the limit.
    fn split_take(
        &mut self,
        pieces: Value,
        piece: ScalarValue,
        remaining: ScalarValue,
    ) -> Result<()> {
        self.array_push(pieces, &[piece.into()])?;
        let one = self.number_literal(1.0);
        let left = self.scalar_binary(BinaryOperator::Subtraction, remaining, one)?;
        self.copy(left.slot, remaining.slot);
        Ok(())
    }

    pub(super) fn string_search(
        &mut self,
        operation: StringSearch,
        receiver: Value,
        arguments: &[Value],
    ) -> Result<ScalarValue> {
        match operation {
            StringSearch::CharCodeAt => return self.string_char_code_at(receiver, arguments[0]),
            StringSearch::CharAt => return self.string_char_at(receiver, arguments[0]),
            StringSearch::Substring => return self.string_substring(receiver, arguments),
            StringSearch::Substr => return self.string_substr(receiver, arguments),
            StringSearch::Concat => return self.string_concat(receiver, arguments),
            StringSearch::LastIndexOf => {
                return self.string_last_index_of(
                    receiver,
                    arguments[0],
                    arguments.get(1).copied(),
                );
            }
            _ => {}
        }
        let receiver = receiver.plain()?;
        let needle = arguments[0].plain()?;
        ensure!(
            receiver.kind == ScalarKind::String && needle.kind == ScalarKind::String,
            "string search requires actual string receiver and needle"
        );
        let zero = self.number_literal(0.0);
        if matches!(operation, StringSearch::IndexOf | StringSearch::Includes) {
            let position = self.index_endpoint_with_length(
                arguments.get(1).copied(),
                zero,
                |this| this.utf16_length(receiver),
                slice::IndexMode::Clamped,
            )?;
            let start = self.bounded_int32(position);
            let ordinal = self.enum_literal("SystemStringComparison", ORDINAL_STRING_COMPARISON);
            let inputs = [receiver.slot, needle.slot, start.0, ordinal];
            let found =
                match self.fold_extern(KnownExtern::StringIndexOfComparison.signature(), &inputs) {
                    Some(folded) => folded,
                    None => {
                        let found = self.int32_temporary();
                        self.abi_extern(
                            KnownExtern::StringIndexOfComparison.signature(),
                            &inputs,
                            found.0,
                        );
                        ScalarValue {
                            slot: found.0,
                            kind: ScalarKind::UdonInt,
                        }
                    }
                };
            return if operation == StringSearch::IndexOf {
                Ok(self.int32_temporary_number(integer::Int32Value(found.slot)))
            } else {
                self.search_found(integer::Int32Value(found.slot))
            };
        }
        let length = self.utf16_length(receiver);
        let default = if operation == StringSearch::EndsWith {
            length
        } else {
            zero
        };
        let position = self.index_endpoint(
            arguments.get(1).copied(),
            default,
            length,
            slice::IndexMode::Clamped,
        )?;
        let needle_length = self.utf16_length(needle);
        let start = if operation == StringSearch::EndsWith {
            self.scalar_binary(BinaryOperator::Subtraction, position, needle_length)?
        } else {
            position
        };
        let end = self.scalar_binary(BinaryOperator::Addition, start, needle_length)?;
        let result = self.temporary(ScalarKind::Boolean);
        let no = self.literal(ScalarKind::Boolean, "false".into());
        self.copy(no.slot, result.slot);
        let done = self.label();
        let nonnegative = self.scalar_binary(BinaryOperator::GreaterEqualThan, start, zero)?;
        self.push(nonnegative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let within = self.scalar_binary(BinaryOperator::LessEqualThan, end, length)?;
        self.push(within.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let equal = self.string_window_equal(receiver, needle, start, needle_length);
        self.copy(equal.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }
    // Caller has checked [start, start + count) is within receiver. CompareOrdinal
    // compares UTF-16 units without culture rules or allocating substring windows.
    fn string_window_equal(
        &mut self,
        receiver: ScalarValue,
        needle: ScalarValue,
        start: ScalarValue,
        count: ScalarValue,
    ) -> ScalarValue {
        let start = self.bounded_int32(start);
        let count = self.bounded_int32(count);
        let zero = self.int32_constant(0);
        let comparison = self.int32_temporary();
        self.abi_extern(
            KnownExtern::StringCompareOrdinal.signature(),
            &[receiver.slot, start.0, needle.slot, zero.0, count.0],
            comparison.0,
        );
        let result = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntEq.signature(),
            &[comparison.0, zero.0],
            result.slot,
        );
        result
    }
}

impl Emitter<'_> {
    pub(super) fn string_transform(
        &mut self,
        operation: StringTransform,
        receiver: Value,
    ) -> Result<ScalarValue> {
        let receiver = receiver.plain()?;
        ensure!(
            receiver.kind == ScalarKind::String,
            "string transformation requires an actual string"
        );
        if matches!(
            operation,
            StringTransform::Lowercase | StringTransform::Uppercase
        ) {
            let ascii = self
                .proof
                .values
                .get(&receiver.slot)
                .is_some_and(proof::Fact::is_ascii);
            if !ascii {
                if self.mode.validating || self.mode.unreachable {
                    self.defer_reachable(ProofRule::AsciiReceiver);
                    return Ok(self.literal(ScalarKind::String, String::new()));
                }
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::StringCaseConversionRequiresAProvenAscii,
                    format_args!(
                        "string case conversion requires a proven ASCII input: ECMAScript maps other characters by its own tables (ß to SS, a final sigma, İ), which the host's ToUpper and ToLower do not reproduce"
                    ),
                ));
            }
            let method = if operation == StringTransform::Lowercase {
                "ToLowerInvariant"
            } else {
                "ToUpperInvariant"
            };
            return Ok(self.extern_value(
                &ids::string_transform(method),
                &[receiver],
                ScalarKind::String,
            ));
        }
        // The ECMAScript whitespace set as one literal, split into the `char[]` that Trim takes by a
        // single extern, rather than a constructor and one store per unit.
        let whitespace: String = crate::semantics::js_value::TRIM_UNITS
            .iter()
            .filter_map(|unit| char::from_u32(u32::from(*unit)))
            .collect();
        let whitespace = self.literal(ScalarKind::String, whitespace);
        let units = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__trim_units_{}", units.0),
            ty: "SystemCharArray".into(),
            initializer: None,
        });
        self.abi_extern(
            KnownExtern::StringToCharArray.signature(),
            &[whitespace.slot],
            units,
        );
        let method = match operation {
            StringTransform::Trim => "Trim",
            StringTransform::TrimStart => "TrimStart",
            StringTransform::TrimEnd => "TrimEnd",
            StringTransform::Lowercase | StringTransform::Uppercase => {
                unreachable!("handled above")
            }
        };
        let result = self.temporary(ScalarKind::String);
        self.abi_extern(
            &ids::string_trim(method),
            &[receiver.slot, units],
            result.slot,
        );
        Ok(result)
    }
}
