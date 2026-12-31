use super::*;
use typeudon_externs::KnownExtern;
use typeudon_hir::{JsKind, MixedKinds};

impl Emitter<'_> {
    /// `Date.now()`: whole milliseconds since 1970-01-01T00:00:00Z. The clock is read from
    /// `DateTime.UtcNow` (100 ns ticks since 0001-01-01) and the epoch offset removed in Int64, so
    /// the quotient is a non-negative integer far below 2^53 and widens to a Number exactly.
    pub(super) fn date_now(&mut self) -> ScalarValue {
        let moment = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__utc_now_{}", moment.0),
            ty: "SystemDateTime".into(),
            initializer: None,
        });
        self.abi_extern(KnownExtern::DateTimeGetUtcNow.signature(), &[], moment);
        let ticks = self.temporary(ScalarKind::UdonLong);
        self.abi_extern(
            KnownExtern::DateTimeGetTicks.signature(),
            &[moment],
            ticks.slot,
        );
        let epoch = self.literal(ScalarKind::UdonLong, "621355968000000000".into());
        let since = self.extern_value(
            KnownExtern::Int64Sub.signature(),
            &[ticks, epoch],
            ScalarKind::UdonLong,
        );
        let per_millisecond = self.literal(ScalarKind::UdonLong, "10000".into());
        // Int64 division truncates toward zero; a clock set before 1970 needs the floor, which for
        // a negative count is the truncated quotient of the count less (divisor - 1).
        let milliseconds = self.temporary(ScalarKind::UdonLong);
        let zero = self.literal(ScalarKind::UdonLong, "0".into());
        let before_epoch = self.extern_value(
            KnownExtern::Int64LessThan.signature(),
            &[since, zero],
            ScalarKind::Boolean,
        );
        let on_or_after_epoch = self.label();
        let done = self.label();
        self.push(before_epoch.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(on_or_after_epoch));
        let widest_remainder = self.literal(ScalarKind::UdonLong, "9999".into());
        let lowered = self.extern_value(
            KnownExtern::Int64Sub.signature(),
            &[since, widest_remainder],
            ScalarKind::UdonLong,
        );
        self.abi_extern(
            KnownExtern::Int64Division.signature(),
            &[lowered.slot, per_millisecond.slot],
            milliseconds.slot,
        );
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&on_or_after_epoch);
        self.abi_extern(
            KnownExtern::Int64Division.signature(),
            &[since.slot, per_millisecond.slot],
            milliseconds.slot,
        );
        self.mark(&done);
        self.extern_value(
            KnownExtern::ConvertToDoubleInt64.signature(),
            &[milliseconds],
            ScalarKind::Number,
        )
    }

    /// `UdonTypeConverters.numberToUdonLong` / `numberToUdonULong`. A Number whose integer range is
    /// proved (non-negative for the unsigned form) is an exact integer in `Convert.ToInt64` /
    /// `ToUInt64`'s domain and converts directly. Any other Number takes the stub's own path: a
    /// value that is not finite throws an `Error` that names it (`NaN`, `Infinity` or `-Infinity`,
    /// the only three), and a finite one is truncated and clamped to the type's range before the
    /// conversion, since the host conversion faults natively outside that range.
    pub(super) fn number_to_long(
        &mut self,
        unsigned: bool,
        value: Value,
        range: Option<integer_range::Range>,
    ) -> Result<ScalarValue> {
        let (name, kind, signature) = if unsigned {
            (
                "UdonULong",
                ScalarKind::UdonULong,
                KnownExtern::ConvertToUInt64Double.signature(),
            )
        } else {
            (
                "UdonLong",
                ScalarKind::UdonLong,
                KnownExtern::ConvertToInt64Double.signature(),
            )
        };
        let number = value.plain()?;
        if analysis::exception_flow::number_to_long_is_proved(unsigned, range) {
            return Ok(self.extern_value(signature, &[number], kind));
        }
        let finite = self.is_finite_number(number)?;
        let converting = self.label();
        let rejecting = self.out_of_range_label();
        self.push(finite.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(rejecting));
        self.buffer.code.push(Instruction::Jump(converting));
        self.mark(&rejecting);
        let message = self.temporary(ScalarKind::String);
        let not_a_number = self.label();
        let negative = self.label();
        let named = self.label();
        let same = self.scalar_binary(BinaryOperator::StrictEquality, number, number)?;
        self.push(same.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(not_a_number));
        let zero = self.number_literal(0.0);
        let positive = self.scalar_binary(BinaryOperator::GreaterThan, number, zero)?;
        self.push(positive.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(negative));
        for (label, shown) in [
            (None, "Infinity"),
            (Some(not_a_number), "NaN"),
            (Some(negative), "-Infinity"),
        ] {
            if let Some(label) = label {
                self.mark(&label);
            }
            let text = self.literal(
                ScalarKind::String,
                format!("Cannot convert {shown} to {name}: value must be finite"),
            );
            self.copy(text.slot, message.slot);
            self.buffer.code.push(Instruction::Jump(named));
        }
        self.mark(&named);
        let error = self.language_error("Error", message);
        self.capture_exception(error)?;
        self.raise()?;
        self.mark(&converting);
        let truncated = self.extern_value(
            KnownExtern::Truncate.signature(),
            &[number],
            ScalarKind::Number,
        );
        let (low, high, low_result, high_result) = if unsigned {
            (
                0.0,
                18_446_744_073_709_551_616.0,
                "0",
                "18446744073709551615",
            )
        } else {
            (
                -9_223_372_036_854_775_808.0,
                9_223_372_036_854_775_808.0,
                "-9223372036854775808",
                "9223372036854775807",
            )
        };
        let result = self.temporary(kind);
        let end = self.label();
        let check_high = self.label();
        let convert = self.label();
        let low = self.number_literal(low);
        let below = self.scalar_binary(BinaryOperator::LessEqualThan, truncated, low)?;
        self.push(below.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(check_high));
        let clamped = self.literal(kind, low_result.into());
        self.copy(clamped.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&check_high);
        let high = self.number_literal(high);
        let above = self.scalar_binary(BinaryOperator::GreaterEqualThan, truncated, high)?;
        self.push(above.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(convert));
        let clamped = self.literal(kind, high_result.into());
        self.copy(clamped.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&convert);
        self.abi_extern(signature, &[truncated.slot], result.slot);
        self.mark(&end);
        Ok(result)
    }

    /// `Number.isInteger`, `isNaN`, `isFinite` and `isSafeInteger`. A value that is not a Number
    /// (including one that is absent) gives `false`: nothing is converted. A union or `unknown`
    /// value may hold a Number, which only its kind cell says.
    pub(super) fn number_predicate(
        &mut self,
        predicate: NumberPredicate,
        value: Value,
    ) -> Result<ScalarValue> {
        match value.ty.payload {
            Some(PayloadKind::Scalar(kind)) => self.scalar_predicate(predicate, value, kind),
            Some(PayloadKind::Mixed(kinds)) if kinds.contains(ScalarKind::Number) => {
                // The kind a declaration fixed needs no test.
                if let Some(known) = self.known_box(value) {
                    if known.kind != ScalarKind::Number {
                        return Ok(self.literal(ScalarKind::Boolean, "false".into()));
                    }
                    let number =
                        self.mixed_unbox(value.present(), ValueType::plain(ScalarKind::Number))?;
                    return self.scalar_predicate(predicate, number, ScalarKind::Number);
                }
                let code = MixedKinds::code(ScalarKind::Number).expect("a member kind has a code");
                self.boxed_predicate(predicate, value, |emitter| {
                    let actual = emitter.mixed_kind_code(value.present());
                    let expected = emitter.int32_constant(code);
                    Ok(emitter.tags_equal(actual.0, expected.0))
                })
            }
            Some(PayloadKind::Unknown | PayloadKind::OpaqueNonThenable) => {
                self.boxed_predicate(predicate, value, |emitter| {
                    let actual = emitter.opaque_kind(value);
                    let expected = emitter.int32_literal(i32::from(JsKind::Number as u8));
                    Ok(emitter.tags_equal(actual, expected.0))
                })
            }
            _ => Ok(self.literal(ScalarKind::Boolean, "false".into())),
        }
    }

    /// The predicate of a union or `unknown` value: `false` unless it is present and `is_number`
    /// holds. Why not a checked read, which halts on another kind: another kind is an answer here.
    fn boxed_predicate(
        &mut self,
        predicate: NumberPredicate,
        value: Value,
        is_number: impl FnOnce(&mut Self) -> Result<ScalarValue>,
    ) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::Boolean);
        let no = self.literal(ScalarKind::Boolean, "false".into());
        self.copy(no.slot, result.slot);
        let end = self.label();
        self.branch_if_absent(value, end);
        let matched = is_number(self)?;
        self.push(matched.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        // Both boxes are object arrays with the value at index 0.
        let cell = self.boxed_slot();
        let index = self.int32_literal(0);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[value.slot(), index.0],
            cell,
        );
        let number = self.allocate(ValueType::plain(ScalarKind::Number));
        self.abi_extern(
            KnownExtern::ConvertToDoubleObject.signature(),
            &[cell],
            number.slot(),
        );
        let answer = self.scalar_predicate(predicate, number, ScalarKind::Number)?;
        self.copy(answer.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }

    fn scalar_predicate(
        &mut self,
        predicate: NumberPredicate,
        value: Value,
        kind: ScalarKind,
    ) -> Result<ScalarValue> {
        let no = self.literal(ScalarKind::Boolean, "false".into());
        if !(!matches!(
            kind,
            ScalarKind::Single
                | ScalarKind::UdonInt
                | ScalarKind::UdonUInt
                | ScalarKind::UdonULong
                | ScalarKind::UdonLong
        )) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::NumberIsintegerIsnanIsfiniteAndIssafeintegerDo,
                format_args!(
                    "Number.isInteger, isNaN, isFinite and isSafeInteger do not yet support native numeric storage"
                ),
            ));
        };
        if kind != ScalarKind::Number {
            return Ok(no);
        }
        let result = self.temporary(ScalarKind::Boolean);
        self.copy(no.slot, result.slot);
        let end = self.label();
        if let Some(tag) = value.tag {
            let present = self.tag_literal(0);
            let present = self.tags_equal(tag, present);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
        }
        let number = ScalarValue {
            slot: value.slot(),
            kind,
        };
        if predicate == NumberPredicate::Nan {
            let same = self.scalar_binary(BinaryOperator::StrictEquality, number, number)?;
            let negation =
                unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?.unwrap();
            let different = self.extern_value(&negation, &[same], ScalarKind::Boolean);
            self.copy(different.slot, result.slot);
            self.mark(&end);
            return Ok(result);
        }
        // A finite value less itself is zero; infinity less itself and `NaN` are `NaN`.
        let zero = self.number_literal(0.0);
        let difference = self.scalar_binary(BinaryOperator::Subtraction, number, number)?;
        let finite = self.scalar_binary(BinaryOperator::StrictEquality, difference, zero)?;
        if predicate == NumberPredicate::Finite {
            self.copy(finite.slot, result.slot);
            self.mark(&end);
            return Ok(result);
        }
        self.push(finite.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let integer = self.extern_value(
            KnownExtern::Truncate.signature(),
            &[number],
            ScalarKind::Number,
        );
        let equal = self.scalar_binary(BinaryOperator::StrictEquality, integer, number)?;
        if predicate == NumberPredicate::Integer {
            // There is deliberately no safe-integer bound (for example 1e100 is integral).
            self.copy(equal.slot, result.slot);
            self.mark(&end);
            return Ok(result);
        }
        self.push(equal.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let magnitude = self.extern_value(
            KnownExtern::MathAbsDouble.signature(),
            &[number],
            ScalarKind::Number,
        );
        let limit = self.number_literal(typeudon_semantics::js_value::MAX_SAFE_INTEGER);
        let within = self.scalar_binary(BinaryOperator::LessEqualThan, magnitude, limit)?;
        self.copy(within.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }
}
