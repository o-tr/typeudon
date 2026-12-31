//! `UdonTypeConverters` members that clamp into a .NET integer or double. The stubs are plain
//! TypeScript functions, so Node defines the result: a non-finite number becomes 0, the number
//! is truncated (or floored) and clamped, and a bigint is clamped to the target's range.
use super::*;
use crate::hir::UdonConverter;
use typeudon_externs::KnownExtern;

/// How the stub rounds a finite number before clamping it.
#[derive(Clone, Copy)]
pub(super) enum Rounding {
    Truncate,
    Floor,
}

impl Rounding {
    /// The comparison with `bound` under which a Number rounds to a value from `low` up.
    fn low_test(self, low: f64) -> (BinaryOperator, f64) {
        match self {
            // Why the integer below: truncation also takes (low - 1, low) to `low`. Where that
            // integer is no Double (64 bits), a Number equal to `low` takes the clamping path,
            // which answers `low` as well.
            Self::Truncate => (BinaryOperator::GreaterThan, low - 1.0),
            Self::Floor => (BinaryOperator::GreaterEqualThan, low),
        }
    }

    fn signature(self) -> &'static str {
        match self {
            Self::Truncate => KnownExtern::Truncate.signature(),
            Self::Floor => KnownExtern::MathFloor.signature(),
        }
    }
}

/// An integer target the converters produce, with its range and the externs that build it.
pub(super) struct IntegerTarget {
    kind: ScalarKind,
    low: &'static str,
    high: &'static str,
    /// `SystemConvert.__To…__SystemDouble__…` for an already truncated, in-range double; `None`
    /// for Int32, whose conversion is `bounded_int32`.
    from_double: Option<&'static str>,
    /// `SystemConvert.__To…__SystemInt32__…` for a non-negative Int32 in range, when the target
    /// has one.
    from_int32: Option<&'static str>,
    /// `System….__Parse__SystemString__…` for an in-range decimal text.
    parse: &'static str,
}

pub(super) const INT: IntegerTarget = IntegerTarget {
    kind: ScalarKind::UdonInt,
    low: "-2147483648",
    high: "2147483647",
    from_double: None,
    from_int32: None,
    parse: KnownExtern::Int32Parse.signature(),
};
const BYTE: IntegerTarget = IntegerTarget {
    kind: ScalarKind::UdonByte,
    low: "0",
    high: "255",
    from_double: Some(KnownExtern::DoubleToByte.signature()),
    from_int32: Some(KnownExtern::ConvertToByte.signature()),
    parse: KnownExtern::ByteParse.signature(),
};
const UINT: IntegerTarget = IntegerTarget {
    kind: ScalarKind::UdonUInt,
    low: "0",
    high: "4294967295",
    from_double: Some(KnownExtern::ConvertToUInt32Double.signature()),
    from_int32: Some(KnownExtern::ConvertToUInt32Int32.signature()),
    parse: KnownExtern::UInt32Parse.signature(),
};
const LONG: IntegerTarget = IntegerTarget {
    kind: ScalarKind::UdonLong,
    low: "-9223372036854775808",
    high: "9223372036854775807",
    from_double: Some(KnownExtern::ConvertToInt64Double.signature()),
    from_int32: None,
    parse: KnownExtern::Int64Parse.signature(),
};
const ULONG: IntegerTarget = IntegerTarget {
    kind: ScalarKind::UdonULong,
    low: "0",
    high: "18446744073709551615",
    from_double: Some(KnownExtern::ConvertToUInt64Double.signature()),
    from_int32: None,
    parse: KnownExtern::UInt64Parse.signature(),
};

impl Emitter<'_> {
    /// Checks the operands of a numeric conversion against its row of the fault contract table,
    /// so the lowering of each conversion takes their kinds as given.
    pub(super) fn require_conversion_row(&self, host: HostCall, arguments: &[Value]) -> Result<()> {
        // `BigInt` is left out: lowering refuses its representations with a diagnostic of its
        // own.
        let call = match host {
            HostCall::UdonConvert(converter) => {
                format!("UdonTypeConverters.{}", converter.source_name())
            }
            HostCall::NumberToLong { unsigned: false } => {
                "UdonTypeConverters.numberToUdonLong".to_owned()
            }
            HostCall::NumberToLong { unsigned: true } => {
                "UdonTypeConverters.numberToUdonULong".to_owned()
            }
            HostCall::MinInt64 => "Math.min".to_owned(),
            HostCall::BigIntAsUdonInt => "`as UdonInt`".to_owned(),
            _ => return Ok(()),
        };
        let types: Vec<_> = arguments.iter().map(|value| value.ty).collect();
        let Some(misfit) = typeudon_analysis::fault_contracts::host_misfit(host, &types) else {
            return Ok(());
        };
        if let typeudon_analysis::fault_contracts::Misfit::Scalar { position, .. } = misfit {
            // An absent or mixed operand has its own diagnostic.
            arguments[position].plain()?;
        }
        Err(numeric_contract::fault_contract_misfit(&call, misfit))
    }

    /// Lowers the converters of this module. `ToUdonInt`, `TruncToUdonInt` and `ToUdonFloat` are
    /// entered through by `udon_converter_call`.
    pub(super) fn clamping_converter_call(
        &mut self,
        converter: UdonConverter,
        value: Value,
        proved: Option<integer_range::Range>,
    ) -> Result<ScalarValue> {
        let value = self.widen_number_backed(value.plain()?);
        match converter {
            UdonConverter::ToUdonDouble => {
                // The result keeps the Number representation; only a non-finite input changes.
                let result = self.temporary(ScalarKind::Number);
                let zero = self.number_literal(0.0);
                self.copy(zero.slot, result.slot);
                let end = self.label();
                let finite = self.is_finite_number(value)?;
                self.push(finite.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(end));
                self.copy(value.slot, result.slot);
                self.mark(&end);
                Ok(result)
            }
            // The stub floors a byte after clamping; the other numbers truncate.
            UdonConverter::ToUdonByte => {
                self.integer_number_to_integer(value, &BYTE, proved, Rounding::Floor)
            }
            UdonConverter::ToUdonUInt => {
                if value.kind == ScalarKind::Number {
                    self.integer_number_to_integer(value, &UINT, proved, Rounding::Truncate)
                } else {
                    self.bigint_to_integer(value, &UINT)
                }
            }
            UdonConverter::ToUdonLong => self.bigint_to_integer(value, &LONG),
            UdonConverter::ToUdonULong => self.bigint_to_integer(value, &ULONG),
            UdonConverter::ToUdonFloat
            | UdonConverter::ToUdonInt
            | UdonConverter::TruncToUdonInt => {
                unreachable!("lowered by udon_converter_call")
            }
        }
    }

    /// The `number` parameters also accept the number-backed `Single` and `UdonByte` carriers.
    pub(super) fn widen_number_backed(&mut self, value: ScalarValue) -> ScalarValue {
        if value.kind != ScalarKind::UdonByte {
            return self.widen_single(value);
        }
        let result = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ByteToDouble.signature(),
            &[value.slot],
            result.slot,
        );
        // Every physical Byte is an exact nonnegative integer in Double.
        // Preserve that carrier fact for all consumers of the shared widening.
        self.proof.safe_integer_numbers.insert(result.slot);
        result
    }

    /// `value - value === 0`: false for NaN and the infinities.
    pub(super) fn is_finite_number(&mut self, value: ScalarValue) -> Result<ScalarValue> {
        let difference = self.scalar_binary(BinaryOperator::Subtraction, value, value)?;
        let zero = self.number_literal(0.0);
        self.scalar_binary(BinaryOperator::StrictEquality, difference, zero)
    }

    /// `number_to_integer` for a Number that is known to be an integer: one the range proof puts
    /// inside `target`, so the conversion is exact, or the Double view of an Int32, which is
    /// clamped as an Int32 so that none of the finiteness, rounding or Double comparisons run.
    pub(super) fn integer_number_to_integer(
        &mut self,
        value: ScalarValue,
        target: &IntegerTarget,
        proved: Option<integer_range::Range>,
        rounding: Rounding,
    ) -> Result<ScalarValue> {
        let (low, high) = (target.low.parse::<i64>()?, target.high.parse::<i64>()?);
        if proved.is_some_and(|range| range.min >= low && range.max <= high) {
            let result = self.temporary(target.kind);
            self.convert_rounded(value, target, result);
            return Ok(result);
        }
        let (Some(source), Some(from_int32)) = (self.int32_source(value), target.from_int32) else {
            return self.number_to_integer(value, target, rounding);
        };
        let result = self.temporary(target.kind);
        let zero = self.literal(ScalarKind::UdonInt, "0".into());
        let result_zero = self.literal(target.kind, "0".into());
        let end = self.label();
        let check_high = self.label();
        let convert = self.label();
        let below = self.scalar_binary(BinaryOperator::LessThan, source, zero)?;
        self.push(below.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(check_high));
        self.copy(result_zero.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&check_high);
        // An unsigned 32-bit target holds every non-negative Int32.
        if let Ok(high) = i32::try_from(high) {
            let high = self.literal(ScalarKind::UdonInt, high.to_string());
            let above = self.scalar_binary(BinaryOperator::GreaterThan, source, high)?;
            self.push(above.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(convert));
            let clamped = self.literal(target.kind, target.high.into());
            self.copy(clamped.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(end));
        }
        self.mark(&convert);
        self.abi_extern(from_int32, &[source.slot], result.slot);
        self.mark(&end);
        Ok(result)
    }

    /// Converts a Number already rounded into the range of `target`.
    fn convert_rounded(&mut self, value: ScalarValue, target: &IntegerTarget, result: ScalarValue) {
        match target.from_double {
            Some(convert) => self.abi_extern(convert, &[value.slot], result.slot),
            None => {
                let integer = self.bounded_int32(value);
                self.copy(integer.0, result.slot);
            }
        }
    }

    /// A finite number rounded and clamped into `target`; a non-finite number gives 0.
    /// Why the range is tested first, instead of finiteness and then both bounds of the rounded
    /// value: the usual in-range value skips the finiteness test, while NaN and the infinities
    /// fail one of the two comparisons and take the clamping path with the rest.
    fn number_to_integer(
        &mut self,
        value: ScalarValue,
        target: &IntegerTarget,
        rounding: Rounding,
    ) -> Result<ScalarValue> {
        let result = self.temporary(target.kind);
        let end = self.label();
        let outside = self.out_of_range_label();
        let (low_test, bound) = rounding.low_test(target.low.parse::<f64>()?);
        let below = self.number_literal(bound);
        let above = self.number_literal(target.high.parse::<f64>()? + 1.0);
        let over = self.scalar_binary(low_test, value, below)?;
        self.push(over.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(outside));
        let under = self.scalar_binary(BinaryOperator::LessThan, value, above)?;
        self.push(under.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(outside));
        let rounded = self.extern_value(rounding.signature(), &[value], ScalarKind::Number);
        self.convert_rounded(rounded, target, result);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&outside);
        let zero = self.literal(target.kind, "0".into());
        self.copy(zero.slot, result.slot);
        let finite = self.is_finite_number(value)?;
        self.push(finite.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        // A finite Number out here is beyond one end of the range, and its sign says which.
        let number_zero = self.number_literal(0.0);
        let negative = self.scalar_binary(BinaryOperator::LessThan, value, number_zero)?;
        let high = self.literal(target.kind, target.high.into());
        self.copy(high.slot, result.slot);
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let low = self.literal(target.kind, target.low.into());
        self.copy(low.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }

    /// A bigint clamped into `target`. The comparisons are exact decimal comparisons, so a value
    /// outside the target's range never reaches the parse.
    pub(super) fn bigint_to_integer(
        &mut self,
        value: ScalarValue,
        target: &IntegerTarget,
    ) -> Result<ScalarValue> {
        if value.kind == target.kind {
            return Ok(value);
        }
        let text = self.scalar_to_text(value)?;
        let integer = ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        };
        let low_text = self.literal(ScalarKind::BigInt, target.low.into());
        let high_text = self.literal(ScalarKind::BigInt, target.high.into());
        let low = self.literal(target.kind, target.low.into());
        let high = self.literal(target.kind, target.high.into());
        let result = self.temporary(target.kind);
        let check_high = self.label();
        let parse = self.label();
        let end = self.label();
        let below = self.bigint_comparison(BinaryOperator::LessThan, integer, low_text)?;
        self.push(below.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(check_high));
        self.copy(low.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&check_high);
        let above = self.bigint_comparison(BinaryOperator::GreaterThan, integer, high_text)?;
        self.push(above.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(parse));
        self.copy(high.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&parse);
        self.abi_extern(target.parse, &[text.slot], result.slot);
        self.mark(&end);
        Ok(result)
    }
}
