use super::*;
use crate::hir::BigIntRepresentation;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    pub(super) fn bigint_call(
        &mut self,
        representation: BigIntRepresentation,
        value: Value,
        range: Option<integer_range::Range>,
    ) -> Result<ScalarValue> {
        let value = value.plain()?;
        let native = representation == BigIntRepresentation::NativeInt32;
        let integer = match value.kind {
            ScalarKind::UdonInt => value,
            ScalarKind::UdonLong | ScalarKind::UdonUInt | ScalarKind::UdonULong if !native => value,
            ScalarKind::BigInt if !native => return Ok(value),
            ScalarKind::Boolean => {
                let result = self.temporary(ScalarKind::UdonInt);
                let zero = self.literal(ScalarKind::UdonInt, "0".into());
                self.copy(zero.slot, result.slot);
                let end = self.label();
                self.push(value.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(end));
                let one = self.literal(ScalarKind::UdonInt, "1".into());
                self.copy(one.slot, result.slot);
                self.mark(&end);
                result
            }
            ScalarKind::Number => {
                let (min, max) = if native {
                    (i64::from(i32::MIN), i64::from(i32::MAX))
                } else {
                    (
                        -typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64,
                        typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64,
                    )
                };
                let within = |n: f64| {
                    n.is_finite() && n.fract() == 0.0 && n >= min as f64 && n <= max as f64
                };
                let proven = self
                    .proof
                    .known_numbers
                    .get(&value.slot)
                    .map(|bits| within(f64::from_bits(*bits)))
                    .or_else(|| {
                        self.proof.finite_numbers.get(&value.slot).map(|values| {
                            !values.is_empty()
                                && values.iter().all(|bits| within(f64::from_bits(*bits)))
                        })
                    })
                    .unwrap_or_else(|| {
                        range.is_some_and(|range| range.min >= min && range.max <= max)
                    });
                if !proven {
                    if self.mode.validating || self.mode.unreachable {
                        self.defer_reachable(ProofRule::BigIntRange);
                        return Ok(self.temporary(representation.kind()));
                    }
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::BigintNumberInputRequiresAProvenIntegral,
                        format_args!(
                            "BigInt Number input requires a proven integral {} range",
                            if native { "Int32" } else { "safe-integer" }
                        ),
                    ));
                }
                if native {
                    ScalarValue {
                        slot: self.bounded_int32(value).0,
                        kind: ScalarKind::UdonInt,
                    }
                } else {
                    let integer = self.temporary(ScalarKind::UdonLong);
                    self.abi_extern(
                        KnownExtern::ConvertToInt64Double.signature(),
                        &[value.slot],
                        integer.slot,
                    );
                    integer
                }
            }
            _ => {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::UnsupportedBigintInputRepresentation,
                    format_args!("unsupported BigInt input representation"),
                ));
            }
        };
        if native {
            return Ok(integer);
        }
        let text = self.scalar_to_text(integer)?;
        Ok(ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        })
    }
}

impl Emitter<'_> {
    /// `value as UdonInt` of a bigint. The assertion changes no value, so the carrier is
    /// narrowed only where the value is proved to lie in Int32; a clamp or a wrap would be a
    /// different value than the one the source keeps.
    pub(super) fn bigint_as_udon_int(
        &mut self,
        value: Value,
        proved: Option<integer_range::Range>,
    ) -> Result<ScalarValue> {
        let value = value.plain()?;
        if value.kind == ScalarKind::UdonInt {
            return Ok(value);
        }
        if !proved.is_some_and(|range| {
            range.kind == integer_range::IntegerKind::BigInt && range.fits_int32()
        }) {
            if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::BigIntInt32);
                return Ok(self.temporary(ScalarKind::UdonInt));
            }
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AsUdonintOfABigintRequiresA,
                format_args!(
                    "`as UdonInt` of a bigint requires a proved Int32 range, which this value lacks; check the value against the Int32 bounds and throw first, as in `if (value < -2147483648n || value > 2147483647n) throw ...`"
                ),
            ));
        }
        let number = self.number_from_bigint(value)?;
        Ok(ScalarValue {
            slot: self.bounded_int32(number).0,
            kind: ScalarKind::UdonInt,
        })
    }
}

pub(super) fn bigint_comparison_kinds(left: ScalarKind, right: ScalarKind) -> bool {
    let integer = |kind| {
        matches!(
            kind,
            ScalarKind::BigInt | ScalarKind::UdonInt | ScalarKind::UdonLong
        )
    };
    integer(left) && integer(right) && (left == ScalarKind::BigInt || right == ScalarKind::BigInt)
}

impl Emitter<'_> {
    /// Calls the compiler-owned bigint function `pick` selects. Why a call and not inline code:
    /// the operands are arbitrary-precision decimal text, which only the helper source computes on
    /// (see `frontend::BIGINT_TEXT_SOURCE`). Without it the driver is asked to add it.
    fn bigint_helper_call(
        &mut self,
        pick: impl FnOnce(&typeudon_hir::BigIntHelpers) -> Option<typeudon_hir::FunctionId>,
        operands: &[ScalarValue],
    ) -> Result<ScalarValue> {
        numeric_contract::require_bigint_arithmetic_operands(operands)?;
        let arguments = operands
            .iter()
            .map(|operand| Ok(Value::from(self.scalar_to_text(*operand)?)))
            .collect::<Result<Vec<_>>>()?;
        self.bigint_helper_values(pick, arguments)
    }

    pub(super) fn bigint_helper_values(
        &mut self,
        pick: impl FnOnce(&typeudon_hir::BigIntHelpers) -> Option<typeudon_hir::FunctionId>,
        arguments: Vec<Value>,
    ) -> Result<ScalarValue> {
        let Some(function) = self.program.bigint_helpers.as_ref().and_then(pick) else {
            if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::BigIntHelper);
                return Ok(self.literal(ScalarKind::BigInt, "0".into()));
            }
            return Err(crate::refusals::ask(
                crate::refusals::RuleId::HelperAsk,
                typeudon_hir::DYNAMIC_BIGINT_ARITHMETIC,
            ));
        };
        let text = self
            .invoke_helper(function, arguments)?
            .context("a bigint helper returns its text")?
            .plain()?;
        Ok(ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        })
    }

    /// A helper expects a valid input. Raise the language exception before calling
    /// it, with both operand values already captured and the store still pending.
    fn guard_bigint(
        &mut self,
        right: ScalarValue,
        fault: exception_flow::BigintFault,
    ) -> Result<()> {
        let text = self.scalar_to_text(right)?;
        use exception_flow::BigintFault;
        let (invalid, message) = match fault {
            // Node 24 supplies this message even when the exponent is a literal.
            BigintFault::NegativeExponent => {
                (self.bigint_negative(text)?, "undefined must be positive")
            }
            BigintFault::ZeroDivisor => {
                let zero = self.literal(ScalarKind::String, "0".into());
                (
                    self.scalar_binary(BinaryOperator::StrictEquality, text, zero)?,
                    "Division by zero",
                )
            }
        };
        let valid = self.label();
        self.push(invalid.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(valid));
        self.raise_range_error(message)?;
        self.mark(&valid);
        Ok(())
    }

    /// `++` and `--` on bigint storage: the snapshot is the old value, and the new one is that
    /// value plus or minus the literal 1n.
    pub(super) fn bigint_update(
        &mut self,
        operator: &UpdateOperator,
        previous: ScalarValue,
    ) -> Result<ScalarValue> {
        let one = self.literal(ScalarKind::BigInt, "1".into());
        match operator {
            UpdateOperator::Increment => self.bigint_helper_call(|h| h.add, &[previous, one]),
            UpdateOperator::Decrement => self.bigint_helper_call(|h| h.sub, &[previous, one]),
        }
    }

    pub(super) fn bigint_not(&mut self, value: ScalarValue) -> Result<ScalarValue> {
        self.bigint_helper_call(|h| h.not, &[value])
    }

    pub(super) fn bigint_negate(&mut self, value: ScalarValue) -> Result<ScalarValue> {
        self.bigint_helper_call(|h| h.neg, &[value])
    }

    /// `<`, `<=`, `>` or `>=` between a bigint and a Number.
    /// ECMAScript compares the mathematical values: `NaN` orders false against everything, an
    /// infinity beyond every bigint, and a finite Number by its floor or ceiling because a bigint
    /// is an integer. The threshold's canonical decimal text must be exact, not shortest
    /// round-trip Number formatting and not `BigInt(number)`'s proven safe-integer conversion.
    pub(super) fn bigint_number_comparison(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        use BinaryOperator as Op;
        let (bigint, number, operator) = if left.kind == ScalarKind::BigInt {
            (left, right, operator)
        } else {
            (
                right,
                left,
                operator.mirrored().expect("a relational operator"),
            )
        };
        let round_up = matches!(operator, Op::LessThan | Op::GreaterEqualThan);
        let below = matches!(operator, Op::LessThan | Op::LessEqualThan);
        let Some(bits) = self.proof.known_numbers.get(&number.slot).copied() else {
            return self
                .dynamic_bigint_number_comparison(operator, bigint, number, round_up, below);
        };
        let value = f64::from_bits(bits);
        if value.is_nan() {
            return Ok(self.literal(ScalarKind::Boolean, "false".into()));
        }
        if value.is_infinite() {
            let result = below == (value > 0.0);
            return Ok(self.literal(ScalarKind::Boolean, result.to_string()));
        }
        let bound = if round_up {
            value.ceil()
        } else {
            value.floor()
        };
        // Rust prints an integral double as its exact decimal expansion; `-0` is `0`.
        let text = if bound == 0.0 {
            "0".to_string()
        } else {
            format!("{bound:.0}")
        };
        let bound = self.literal(ScalarKind::BigInt, text);
        self.bigint_comparison(operator, bigint, bound)
    }

    fn dynamic_bigint_number_comparison(
        &mut self,
        operator: BinaryOperator,
        bigint: ScalarValue,
        number: ScalarValue,
        round_up: bool,
        below: bool,
    ) -> Result<ScalarValue> {
        use BinaryOperator as Op;
        let Some(function) = self.program.number_integer_text else {
            if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::BigIntNumberCompare);
                return Ok(self.temporary(ScalarKind::Boolean));
            }
            return Err(crate::refusals::ask(
                crate::refusals::RuleId::HelperAsk,
                hir::HelperAsk::NumberIntegerText,
            ));
        };
        let negative_infinity = self.number_literal(f64::NEG_INFINITY);
        let positive_infinity = self.number_literal(f64::INFINITY);
        let nonfinite = self.label();
        let done = self.label();
        let result = self.temporary(ScalarKind::Boolean);
        let above_negative = self.scalar_binary(Op::GreaterThan, number, negative_infinity)?;
        self.push(above_negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(nonfinite));
        let below_positive = self.scalar_binary(Op::LessThan, number, positive_infinity)?;
        self.push(below_positive.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(nonfinite));

        // The helper has an integral finite input on this path. It shares the Number printer's
        // exact limbs and decimal digits, not the ordinary shortest-round-trip conversion.
        let rounding = if round_up {
            hir::MathIntrinsic::Ceil
        } else {
            hir::MathIntrinsic::Floor
        };
        let bound = self.math_call(rounding, &[number.into()], None, &[])?;
        let text = self
            .invoke_helper(function, vec![bound.into()])?
            .context("the exact integer helper returns its text")?
            .plain()?;
        ensure!(
            text.kind == ScalarKind::String,
            "exact integer text must be a string"
        );
        let bound = ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        };
        let compared = self.bigint_comparison(operator, bigint, bound)?;
        self.copy(compared.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));

        // NaN is not equal to either infinity, so it also orders false here.
        self.mark(&nonfinite);
        let infinity = if below {
            positive_infinity
        } else {
            negative_infinity
        };
        let compared = self.scalar_binary(Op::StrictEquality, number, infinity)?;
        self.copy(compared.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }

    pub(super) fn bigint_comparison(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        self.bigint_binary(operator, left, right, None)
    }

    pub(super) fn bigint_binary(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
        site: Option<ExprId>,
    ) -> Result<ScalarValue> {
        use BinaryOperator as Op;
        use exception_flow::{BigintCheck, BigintFault};
        if let Some(helper) = typeudon_hir::operators::bigint_helper(operator) {
            match self.facts.exceptions.bigint_check(site, operator) {
                BigintCheck::Proved => {}
                BigintCheck::Guarded(fault) => self.guard_bigint(right, fault)?,
                BigintCheck::Unproved(_) if self.mode.validating || self.mode.unreachable => {
                    self.defer_reachable(ProofRule::BigIntRange);
                    return Ok(self.literal(ScalarKind::BigInt, "0".into()));
                }
                BigintCheck::Unproved(BigintFault::NegativeExponent) => {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::BigintExponentiationRequiresANonNegativeLiteral,
                        format_args!(
                            "BigInt exponentiation requires a non-negative literal exponent, or one the range analysis keeps from zero up: Node throws a RangeError for a negative one. Copy it into a `const` and bound it on both sides, as in `if (n >= 0n && n <= 64n) {{ base ** n }}`"
                        ),
                    ));
                }
                BigintCheck::Unproved(BigintFault::ZeroDivisor) => {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::BigintDivisionRequiresADivisorProvedNon,
                        format_args!(
                            "BigInt division requires a divisor proved non-zero: Node throws a RangeError by zero. Divide by a literal, or copy it into a `const` and bound it on one side of zero, as in `if (d > 0n && d <= 1000000n) {{ a / d }}`"
                        ),
                    ));
                }
            }
            return self.bigint_helper_call(helper, &[left, right]);
        }
        if !(operator.is_equality() || operator.is_ordering()) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ThisOperatorOnBigintOperandsIsUnsupported,
                format_args!("this operator on BigInt operands is unsupported"),
            ));
        };
        // Every admitted carrier is a mathematical bigint. Decimal text is
        // canonical: no leading zeros, and zero never has a negative sign.
        let left = self.scalar_to_text(left)?;
        let right = self.scalar_to_text(right)?;
        if operator.is_equality() {
            let (signature, kind) =
                binary_signature(operator, ScalarKind::String, ScalarKind::String)?;
            return Ok(self.extern_value(&signature, &[left, right], kind));
        }
        let left_negative = self.bigint_negative(left)?;
        let right_negative = self.bigint_negative(right)?;
        let same_sign = self.scalar_binary(Op::StrictEquality, left_negative, right_negative)?;
        let differing_sign = self.label();
        let positive = self.label();
        let compared = self.label();
        let done = self.label();
        let result = self.temporary(ScalarKind::Number);
        let zero = self.number_literal(0.0);
        self.push(same_sign.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(differing_sign));
        let left_length = self.string_length(left.into())?;
        let right_length = self.string_length(right.into())?;
        let difference = self.scalar_binary(Op::Subtraction, left_length, right_length)?;
        self.copy(difference.slot, result.slot);
        let different_length = self.scalar_binary(Op::StrictInequality, difference, zero)?;
        // Equal lengths require ordinal digit comparison; a shared minus sign
        // has no effect on the ordinal ordering.
        let equal_length = self.label();
        self.push(different_length.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(equal_length));
        self.buffer.code.push(Instruction::Jump(compared));
        self.mark(&equal_length);
        let count = self.bounded_int32(left_length);
        let start = self.int32_literal(0);
        let ordinal = self.int32_temporary();
        self.abi_extern(
            KnownExtern::StringCompareOrdinal.signature(),
            &[left.slot, start.0, right.slot, start.0, count.0],
            ordinal.0,
        );
        let ordinal = self.int32_number(ordinal);
        self.copy(ordinal.slot, result.slot);
        self.mark(&compared);
        self.push(left_negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let reversed = self.scalar_binary(Op::Subtraction, zero, result)?;
        self.copy(reversed.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&differing_sign);
        self.push(left_negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(positive));
        let minus_one = self.number_literal(-1.0);
        self.copy(minus_one.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&positive);
        let one = self.number_literal(1.0);
        self.copy(one.slot, result.slot);
        self.mark(&done);
        self.scalar_binary(operator, result, zero)
    }

    fn bigint_negative(&mut self, text: ScalarValue) -> Result<ScalarValue> {
        let start = self.int32_literal(0);
        let count = self.int32_literal(1);
        let first = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[text.slot, start.0, count.0],
            first.slot,
        );
        let minus = self.literal(ScalarKind::String, "-".into());
        self.scalar_binary(BinaryOperator::StrictEquality, first, minus)
    }
}
