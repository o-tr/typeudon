use super::*;
use crate::fold::Const;
use crate::hir::UdonConverter;
use crate::udon_converters::Rounding;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    /// An operator of a Udon integer kind, as the .NET operator is documented to.
    pub(super) fn udon_binary(
        &mut self,
        kind: ScalarKind,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        numeric_contract::require_udon_binary_operands(kind, operator, left.kind, right.kind)?;
        let (method, output) = operators::udon_operator(kind, operator)?;
        // SystemInt32 shifts take the count modulo 32 themselves, as the .NET Int32 shift operators are documented to.
        let signature = typeudon_externs::signature(
            kind.udon_type(),
            &format!("op_{}", method),
            &[kind.udon_type(), right.kind.udon_type()],
            output.udon_type(),
        );
        Ok(self.extern_value(&signature, &[left, right], output))
    }

    pub(super) fn udon_int_binary(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        self.udon_binary(ScalarKind::UdonInt, operator, left, right)
    }
    /// `++` and `--` of a branded integer are the .NET operators of the type that holds it, so the
    /// result wraps and nothing here throws.
    pub(super) fn udon_integer_step(
        &mut self,
        operator: &UpdateOperator,
        previous: ScalarValue,
    ) -> ScalarValue {
        let kind = previous.kind;
        let one = match kind {
            ScalarKind::UdonInt => self.constant_scalar(Const::I32(1)),
            ScalarKind::UdonLong => self.wide_literal(kind, Const::I64(1)),
            ScalarKind::UdonUInt => self.wide_literal(kind, Const::U32(1)),
            ScalarKind::UdonULong => self.wide_literal(kind, Const::U64(1)),
            _ => unreachable!("only a branded bigint steps here"),
        };
        let method = match operator {
            UpdateOperator::Increment => "op_Addition",
            UpdateOperator::Decrement => "op_Subtraction",
        };
        let ty = kind.udon_type();
        let signature = typeudon_externs::signature(ty, method, &[ty, ty], ty);
        self.extern_value(&signature, &[previous, one], kind)
    }
    pub(super) fn number_from_udon_int(&mut self, value: Value) -> Result<ScalarValue> {
        // The canonical numeric operand contract already owns ordinary Number, nullable
        // Number and nullish conversion, preserving present identity and actual tags.
        if value.ty.number_operand().is_some() {
            return self.numeric_operand(value);
        }
        let payload_kind = numeric_contract::number_conversion_payload(value.ty)?;
        if !value.ty.nullable() {
            let source = value.plain()?;
            if source.kind == ScalarKind::BigInt {
                return self.number_from_bigint(source);
            }
            if let Some(number) = self.number_from_fixed_width(source) {
                return Ok(number);
            }
            // Every Single is exactly a Double, so widening is the whole conversion.
            if source.kind == ScalarKind::Single {
                return Ok(self.widen_single(source));
            }
            let number = self.int32_number(integer::Int32Value(source.slot));
            self.slots.views.record_int32(number.slot, source.slot);
            return Ok(number);
        }
        let Some(tag) = value.tag else {
            return Ok(self.number_literal(if value.ty.null { 0.0 } else { f64::NAN }));
        };
        let result = self.temporary(ScalarKind::Number);
        let nan = self.number_literal(f64::NAN);
        self.copy(nan.slot, result.slot);
        let end = self.label();
        let not_null = self.label();
        let null_tag = self.tag_literal(1);
        let is_null = self.tags_equal(tag, null_tag);
        self.push(is_null.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(not_null));
        let zero = self.number_literal(0.0);
        self.copy(zero.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&not_null);
        if let (Some(payload), Some(kind)) = (value.payload, payload_kind) {
            let present_tag = self.tag_literal(0);
            let is_present = self.tags_equal(tag, present_tag);
            self.push(is_present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            let source = ScalarValue {
                slot: payload,
                kind,
            };
            let number = if kind == ScalarKind::BigInt {
                self.number_from_bigint(source)?
            } else if let Some(number) = self.number_from_fixed_width(source) {
                number
            } else if kind == ScalarKind::Single {
                self.widen_single(source)
            } else {
                self.int32_number(integer::Int32Value(payload))
            };
            self.copy(number.slot, result.slot);
        }
        self.mark(&end);
        Ok(result)
    }
    /// `Number(value)` of a UInt32, Int64 or UInt64 cell, rounded to nearest with ties to even.
    fn number_from_fixed_width(&mut self, value: ScalarValue) -> Option<ScalarValue> {
        let signature = match value.kind {
            ScalarKind::UdonUInt => KnownExtern::ConvertToDoubleUInt32.signature(),
            ScalarKind::UdonLong => KnownExtern::ConvertToDoubleInt64.signature(),
            ScalarKind::UdonULong => return Some(self.number_from_uint64(value)),
            _ => return None,
        };
        Some(self.extern_value(signature, &[value], ScalarKind::Number))
    }
    /// The two 32-bit halves are exact Doubles, and so is the upper one times 2^32, so the one
    /// addition rounds the whole value once. Why not `Convert.ToDouble(UInt64)`: x64 has no
    /// unsigned conversion, and nothing documents how the runtime's substitute rounds above 2^63.
    fn number_from_uint64(&mut self, value: ScalarValue) -> ScalarValue {
        let thirty_two = self.constant_scalar(Const::I32(32));
        let mask = self.wide_literal(ScalarKind::UdonULong, Const::U64(u64::from(u32::MAX)));
        let high = self.extern_value(
            "SystemUInt64.__op_RightShift__SystemUInt64_SystemInt32__SystemUInt64",
            &[value, thirty_two],
            ScalarKind::UdonULong,
        );
        let low = self.extern_value(
            KnownExtern::UInt64LogicalAnd.signature(),
            &[value, mask],
            ScalarKind::UdonULong,
        );
        let to_double = KnownExtern::ConvertToDoubleUInt64.signature();
        let high = self.extern_value(to_double, &[high], ScalarKind::Number);
        let low = self.extern_value(to_double, &[low], ScalarKind::Number);
        let scale = self.number_literal(4_294_967_296.0);
        let high = self.extern_value(
            &ids::operator("Multiplication", "Double", "Double", "Double"),
            &[high, scale],
            ScalarKind::Number,
        );
        self.extern_value(
            &ids::operator("Addition", "Double", "Double", "Double"),
            &[high, low],
            ScalarKind::Number,
        )
    }
    /// A bigint is its decimal text, and the compiler's text parser reads decimal text to the
    /// nearest double, ties to even, as `Number(bigint)` rounds. Why not an Int64 conversion: a
    /// bigint held as text is not bounded by 64 bits.
    pub(super) fn number_from_bigint(&mut self, value: ScalarValue) -> Result<ScalarValue> {
        let Some(function) = self.program.number_from_string else {
            if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::NumberFromStringHelper);
                return Ok(self.number_literal(0.0));
            }
            return Err(crate::refusals::ask(
                crate::refusals::RuleId::HelperAsk,
                typeudon_hir::DYNAMIC_NUMBER_TEXT,
            ));
        };
        let text = self.scalar_to_text(value)?;
        self.invoke_helper(function, vec![text.into()])?
            .context("the number parser returns a number")?
            .plain()
    }
    pub(super) fn udon_converter_call(
        &mut self,
        converter: UdonConverter,
        value: Value,
        proved: Option<integer_range::Range>,
    ) -> Result<ScalarValue> {
        if converter == UdonConverter::ToUdonFloat {
            return self.udon_float_call(value);
        }
        if !matches!(
            converter,
            UdonConverter::ToUdonInt | UdonConverter::TruncToUdonInt
        ) {
            return self.clamping_converter_call(converter, value, proved);
        }
        let value = value.plain()?;
        if value.kind == ScalarKind::UdonInt && matches!(converter, UdonConverter::ToUdonInt) {
            return Ok(value);
        }
        if matches!(converter, UdonConverter::ToUdonInt)
            && matches!(value.kind, ScalarKind::BigInt | ScalarKind::UdonLong)
        {
            return self.bigint_to_integer(value, &udon_converters::INT);
        }
        // The row of either converter leaves only a Number here.
        if let Some(source) = self.int32_source(value) {
            let result = self.temporary(ScalarKind::UdonInt);
            self.copy(source.slot, result.slot);
            return Ok(result);
        }
        self.integer_number_to_integer(value, &udon_converters::INT, proved, Rounding::Truncate)
    }
}
