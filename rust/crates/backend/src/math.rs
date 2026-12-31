use super::*;
use crate::hir::MathIntrinsic;
use analysis::number_facts::NumberFacts;
use typeudon_externs::KnownExtern;

const INT32_ABS: &str = KnownExtern::MathfAbsInt32.signature();

// Single is an intermediate CLR ABI value, never a TypeScript Number slot.
struct SingleValue {
    slot: SlotId,
}

impl Emitter<'_> {
    pub(super) fn math_call(
        &mut self,
        intrinsic: MathIntrinsic,
        arguments: &[Value],
        first_range: Option<integer_range::Range>,
        argument_exprs: &[Expr],
    ) -> Result<ScalarValue> {
        if intrinsic == MathIntrinsic::Random {
            return self.math_random();
        }
        let value = arguments[0].plain()?;
        ensure!(
            value.kind == ScalarKind::Number,
            "Math intrinsic requires an actual number"
        );
        match intrinsic {
            MathIntrinsic::Abs => {
                // Why the range excludes `i32::MIN`: the absolute value of it does not fit Int32,
                // and the Int32 method wraps it back to itself.
                if first_range.is_some_and(|range| {
                    range.kind != integer_range::IntegerKind::BigInt
                        && range.fits_int32()
                        && range.min != i64::from(i32::MIN)
                }) && self.require_implemented(INT32_ABS).is_ok()
                {
                    let operand = self.bounded_int32(value);
                    let result = self.int32_temporary();
                    self.abi_extern(INT32_ABS, &[operand.0], result.0);
                    return Ok(self.int32_temporary_number(result));
                }
                Ok(self.extern_value(
                    KnownExtern::MathAbsDouble.signature(),
                    &[value],
                    ScalarKind::Number,
                ))
            }
            MathIntrinsic::Ceil => Ok(self.extern_value(
                KnownExtern::MathCeiling.signature(),
                &[value],
                ScalarKind::Number,
            )),
            MathIntrinsic::Floor => Ok(self.extern_value(
                KnownExtern::MathFloor.signature(),
                &[value],
                ScalarKind::Number,
            )),
            MathIntrinsic::Trunc => Ok(self.extern_value(
                KnownExtern::Truncate.signature(),
                &[value],
                ScalarKind::Number,
            )),
            MathIntrinsic::Random => unreachable!("a draw has no operand and returned above"),
            MathIntrinsic::Sign => self.math_sign(value),
            MathIntrinsic::Sqrt => Ok(self.extern_value(
                KnownExtern::MathSqrt.signature(),
                &[value],
                ScalarKind::Number,
            )),
            MathIntrinsic::Hypot => {
                let mut values = vec![value];
                for argument in &arguments[1..] {
                    let argument = argument.plain()?;
                    ensure!(
                        argument.kind == ScalarKind::Number,
                        "Math.hypot requires actual numbers"
                    );
                    values.push(argument);
                }
                self.math_hypot(&values)
            }
            MathIntrinsic::Atan2 => {
                let x = arguments[1].plain()?;
                ensure!(
                    x.kind == ScalarKind::Number,
                    "Math.atan2 requires actual numbers"
                );
                Ok(self.extern_value(
                    KnownExtern::MathAtan2.signature(),
                    &[value, x],
                    ScalarKind::Number,
                ))
            }
            MathIntrinsic::Exp
            | MathIntrinsic::Log
            | MathIntrinsic::Atan
            | MathIntrinsic::Asin
            | MathIntrinsic::Acos
            | MathIntrinsic::Log10
            | MathIntrinsic::Sin
            | MathIntrinsic::Cos
            | MathIntrinsic::Tan
            | MathIntrinsic::Sinh
            | MathIntrinsic::Cosh
            | MathIntrinsic::Tanh => {
                let name = match intrinsic {
                    MathIntrinsic::Exp => "Exp",
                    MathIntrinsic::Log => "Log",
                    MathIntrinsic::Atan => "Atan",
                    MathIntrinsic::Asin => "Asin",
                    MathIntrinsic::Acos => "Acos",
                    MathIntrinsic::Log10 => "Log10",
                    MathIntrinsic::Sin => "Sin",
                    MathIntrinsic::Cos => "Cos",
                    MathIntrinsic::Tan => "Tan",
                    MathIntrinsic::Sinh => "Sinh",
                    MathIntrinsic::Cosh => "Cosh",
                    _ => "Tanh",
                };
                Ok(self.extern_value(&ids::math_unary(name), &[value], ScalarKind::Number))
            }
            MathIntrinsic::Cbrt
            | MathIntrinsic::Log2
            | MathIntrinsic::Expm1
            | MathIntrinsic::Log1p
            | MathIntrinsic::Asinh
            | MathIntrinsic::Acosh
            | MathIntrinsic::Atanh => {
                unreachable!("the frontend refuses these functions and leaves no host call")
            }
            MathIntrinsic::RelativePosition => {
                let length = arguments[1].plain()?;
                numeric_contract::require_relative_position_length(length.kind)?;
                self.relative_position(value, length)
            }
            MathIntrinsic::Round => self.math_round(value),
            MathIntrinsic::Fround => Ok(self.math_fround(value)),
            MathIntrinsic::Clz32 => self.math_clz32(value),
            MathIntrinsic::Imul => {
                let right = arguments[1].plain()?;
                ensure!(
                    right.kind == ScalarKind::Number,
                    "Math.imul requires actual numbers"
                );
                self.number_imul(value, right)
            }
            MathIntrinsic::Max | MathIntrinsic::Min if arguments.len() == 1 => Ok(value),
            MathIntrinsic::Max | MathIntrinsic::Min => {
                let right = arguments[1].plain()?;
                ensure!(
                    right.kind == ScalarKind::Number,
                    "Math.max and Math.min require actual numbers"
                );
                let facts = std::array::from_fn(|index| {
                    argument_exprs
                        .get(index)
                        .filter(|_| self.optimize_number_inputs)
                        .map_or(NumberFacts::UNKNOWN, |expression| {
                            NumberFacts::at(
                                expression,
                                &self.facts.integer_ranges,
                                &self.facts.negative_zero,
                            )
                        })
                });
                self.math_extremum(value, right, intrinsic == MathIntrinsic::Max, facts)
            }
            MathIntrinsic::Pow => {
                let exponent = arguments[1].plain()?;
                ensure!(
                    exponent.kind == ScalarKind::Number,
                    "Math.pow requires actual numbers"
                );
                self.number_pow(value, exponent)
            }
        }
    }

    /// `Math.clz32(x)`: the leading zeros of ToUint32(x), found by halving the width. Why Doubles
    /// and compares rather than a log: the powers of two are exact, so the count is exact where a
    /// logarithm's rounding near a power of two would not be.
    fn math_clz32(&mut self, input: ScalarValue) -> Result<ScalarValue> {
        let unsigned = self.modulo_uint32(input)?;
        let work = self.temporary(ScalarKind::Number);
        self.copy(unsigned.slot, work.slot);
        let count = self.temporary(ScalarKind::Number);
        let zero = self.number_literal(0.0);
        self.copy(zero.slot, count.slot);
        for (limit, factor, step) in [
            (65536.0, 65536.0, 16.0),
            (16777216.0, 256.0, 8.0),
            (268435456.0, 16.0, 4.0),
            (1073741824.0, 4.0, 2.0),
            (2147483648.0, 2.0, 1.0),
            (1.0, 1.0, 1.0),
        ] {
            let skip = self.label();
            let limit = self.number_literal(limit);
            let below = self.number_op(BinaryOperator::LessThan, work, limit)?;
            self.push(below.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(skip));
            let factor = self.number_literal(factor);
            let scaled = self.number_op(BinaryOperator::Multiplication, work, factor)?;
            self.copy(scaled.slot, work.slot);
            let step = self.number_literal(step);
            let counted = self.number_op(BinaryOperator::Addition, count, step)?;
            self.copy(counted.slot, count.slot);
            self.mark(&skip);
        }
        Ok(count)
    }

    /// `Math.hypot(...values)`. ECMAScript fixes the special cases (an infinity wins over a NaN, a
    /// NaN gives NaN, all zeros give +0) and leaves the root of the sum of squares to the
    /// implementation. Otherwise the magnitudes are divided by the largest one, the squares of the
    /// quotients (each at most 1) are summed, and the root is scaled back, so that neither
    /// overflow nor underflow of the squares can change the result.
    fn math_hypot(&mut self, values: &[ScalarValue]) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::Number);
        let done = self.label();
        let not_a_number = self.label();
        let infinity = self.number_literal(f64::INFINITY);
        let zero = self.number_literal(0.0);
        let magnitudes: Vec<ScalarValue> = values
            .iter()
            .map(|value| {
                self.extern_value(
                    KnownExtern::MathAbsDouble.signature(),
                    &[*value],
                    ScalarKind::Number,
                )
            })
            .collect();
        for magnitude in &magnitudes {
            let finite = self.label();
            let unbounded =
                self.scalar_binary(BinaryOperator::StrictEquality, *magnitude, infinity)?;
            self.push(unbounded.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(finite));
            self.copy(infinity.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&finite);
        }
        for magnitude in &magnitudes {
            let ordered =
                self.scalar_binary(BinaryOperator::StrictEquality, *magnitude, *magnitude)?;
            self.push(ordered.slot);
            self.buffer
                .code
                .push(Instruction::JumpIfFalse(not_a_number));
        }
        let largest = self.temporary(ScalarKind::Number);
        self.copy(magnitudes[0].slot, largest.slot);
        for magnitude in &magnitudes[1..] {
            let kept = self.label();
            let greater = self.scalar_binary(BinaryOperator::GreaterThan, *magnitude, largest)?;
            self.push(greater.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(kept));
            self.copy(magnitude.slot, largest.slot);
            self.mark(&kept);
        }
        let scale = self.label();
        let all_zero = self.scalar_binary(BinaryOperator::StrictEquality, largest, zero)?;
        self.push(all_zero.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(scale));
        self.copy(zero.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&scale);
        let sum = self.temporary(ScalarKind::Number);
        self.copy(zero.slot, sum.slot);
        for magnitude in &magnitudes {
            let quotient = self.scalar_binary(BinaryOperator::Division, *magnitude, largest)?;
            let square = self.scalar_binary(BinaryOperator::Multiplication, quotient, quotient)?;
            let total = self.scalar_binary(BinaryOperator::Addition, sum, square)?;
            self.copy(total.slot, sum.slot);
        }
        let root = self.extern_value(
            KnownExtern::MathSqrt.signature(),
            &[sum],
            ScalarKind::Number,
        );
        let scaled = self.scalar_binary(BinaryOperator::Multiplication, root, largest)?;
        self.copy(scaled.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&not_a_number);
        let nan = self.number_literal(f64::NAN);
        self.copy(nan.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }

    /// The cell that holds the generator state of `Math.random()`, which is zero until the first draw.
    fn random_state(&mut self) -> SlotId {
        if let Some(slot) = self.slots.random_state {
            return slot;
        }
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__random_state_{}", slot.0),
            ty: "SystemUInt32".into(),
            initializer: Some("0".into()),
        });
        self.slots.random_state = Some(slot);
        // Why not left in the frame of the function that draws first: restoring a saved frame
        // would rewind the generator and repeat what the re-entering activation drew.
        self.slots.stack_scratch.insert(slot);
        slot
    }

    fn uint_extern(
        &mut self,
        method: &str,
        other: &str,
        left: ScalarValue,
        right: ScalarValue,
    ) -> ScalarValue {
        self.extern_value(
            &ids::operator(
                method,
                "UInt32",
                other.trim_start_matches("System"),
                "UInt32",
            ),
            &[left, right],
            ScalarKind::UdonUInt,
        )
    }

    /// `Math.random()`: the next value of a xorshift32 generator the program keeps in its own cell,
    /// as 53 bits over 2^53 (two steps), which lies in [0, 1) as ECMAScript requires. Why not `Random.value`:
    /// it is the generator of the Unity `Random` API, so `Random.InitState` would make
    /// `Math.random()` repeatable and a draw of either would move the other. The cell is seeded
    /// once, from the clock and a fresh GUID, without a `Random` draw.
    fn math_random(&mut self) -> Result<ScalarValue> {
        let state = self.random_state();
        let state_value = ScalarValue {
            slot: state,
            kind: ScalarKind::UdonUInt,
        };
        let zero = self.literal(ScalarKind::UdonUInt, "0".into());
        let unseeded = self.extern_value(
            KnownExtern::UIntEq.signature(),
            &[state_value, zero],
            ScalarKind::Boolean,
        );
        let stepping = self.label();
        self.push(unseeded.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(stepping));
        let moment = self.heap_cell("moment", "SystemDateTime");
        self.abi_extern(KnownExtern::DateTimeGetUtcNow.signature(), &[], moment);
        let ticks = self.temporary(ScalarKind::UdonLong);
        self.abi_extern(
            KnownExtern::DateTimeGetTicks.signature(),
            &[moment],
            ticks.slot,
        );
        // The clock's low 32 bits, taken in doubles. Ticks are far above 2^53, so the low bits are the clock's finer part.
        let ticks_number = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ConvertToDoubleInt64.signature(),
            &[ticks.slot],
            ticks_number.slot,
        );
        let range = self.number_literal(4294967296.0);
        let quotient = self.scalar_binary(BinaryOperator::Division, ticks_number, range)?;
        let whole = self.extern_value(
            KnownExtern::MathFloor.signature(),
            &[quotient],
            ScalarKind::Number,
        );
        let base = self.scalar_binary(BinaryOperator::Multiplication, whole, range)?;
        let low = self.scalar_binary(BinaryOperator::Subtraction, ticks_number, base)?;
        let from_clock = self.extern_value(
            KnownExtern::ConvertToUInt32Double.signature(),
            &[low],
            ScalarKind::UdonUInt,
        );
        // A fresh GUID tells apart two behaviours that draw for the first time in the same instant,
        // which would otherwise share a seed and so every later draw; it does not come from
        // Unity's `Random`.
        let guid = self.heap_cell("random_guid", "SystemGuid");
        self.abi_extern(KnownExtern::GuidNewGuid.signature(), &[], guid);
        let id = self.int32_temporary();
        self.abi_extern(KnownExtern::GuidGetHashCode.signature(), &[guid], id.0);
        let id_number = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::IntToDouble.signature(),
            &[id.0],
            id_number.slot,
        );
        let offset = self.number_literal(2147483648.0);
        let id_positive = self.scalar_binary(BinaryOperator::Addition, id_number, offset)?;
        let id_word = self.extern_value(
            KnownExtern::ConvertToUInt32Double.signature(),
            &[id_positive],
            ScalarKind::UdonUInt,
        );
        let spread = self.literal(ScalarKind::UdonUInt, "2654435761".into());
        let id_mixed = self.uint_extern("Multiplication", "SystemUInt32", id_word, spread);
        let mixed = self.uint_extern("LogicalXor", "SystemUInt32", from_clock, id_mixed);
        // Zero is the unseeded state and xorshift never leaves it.
        let one = self.literal(ScalarKind::UdonUInt, "1".into());
        let seed = self.uint_extern("LogicalOr", "SystemUInt32", mixed, one);
        self.copy(seed.slot, state);
        self.mark(&stepping);
        // Two steps give 26 and 27 bits, which make the 53 a double holds; one step's 24 bits would
        // leave the low bits of `Math.floor(Math.random() * 2 ** 32)` always zero.
        let high = self.xorshift_step(state_value);
        let low = self.xorshift_step(high);
        self.copy(low.slot, state);
        let six = self.literal(ScalarKind::UdonInt, "6".into());
        let five = self.literal(ScalarKind::UdonInt, "5".into());
        let high_bits = self.uint_extern("RightShift", "SystemInt32", high, six);
        let low_bits = self.uint_extern("RightShift", "SystemInt32", low, five);
        let high_number = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ConvertToDoubleUInt32.signature(),
            &[high_bits.slot],
            high_number.slot,
        );
        let low_number = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ConvertToDoubleUInt32.signature(),
            &[low_bits.slot],
            low_number.slot,
        );
        let shift = self.number_literal(134217728.0);
        let upper = self.scalar_binary(BinaryOperator::Multiplication, high_number, shift)?;
        let total = self.scalar_binary(BinaryOperator::Addition, upper, low_number)?;
        let divisor = self.number_literal(9007199254740992.0);
        self.scalar_binary(BinaryOperator::Division, total, divisor)
    }

    /// One xorshift32 step (shift triple 13, 17, 5) of `state`.
    fn xorshift_step(&mut self, state: ScalarValue) -> ScalarValue {
        let mut current = state;
        for (method, count) in [
            ("LeftShift", "13"),
            ("RightShift", "17"),
            ("LeftShift", "5"),
        ] {
            let count = self.literal(ScalarKind::UdonInt, count.into());
            let shifted = self.uint_extern(method, "SystemInt32", current, count);
            current = self.uint_extern("LogicalXor", "SystemUInt32", current, shifted);
        }
        current
    }

    /// The comparison is spelled out because the host `Math.Max`/`Min` are not specified to order
    /// NaN and the signed zeros the way ECMAScript does: NaN wins from either side, and `+0` is
    /// larger than `-0`.
    fn math_extremum(
        &mut self,
        left: ScalarValue,
        right: ScalarValue,
        maximum: bool,
        [left_facts, right_facts]: [NumberFacts; 2],
    ) -> Result<ScalarValue> {
        let (beats, sign) = if maximum {
            (BinaryOperator::GreaterThan, BinaryOperator::GreaterThan)
        } else {
            (BinaryOperator::LessThan, BinaryOperator::LessThan)
        };
        let result = self.temporary(ScalarKind::Number);
        let done = self.label();
        if left_facts.may_nan {
            self.copy(left.slot, result.slot);
            let left_ordered = self.scalar_binary(BinaryOperator::StrictEquality, left, left)?;
            self.push(left_ordered.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
        }
        self.copy(right.slot, result.slot);
        if right_facts.may_nan {
            let right_ordered = self.scalar_binary(BinaryOperator::StrictEquality, right, right)?;
            self.push(right_ordered.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
        }
        // On a tie, a proven nonnegative-zero operand wins max and loses min
        // against an unknown zero sign. Equal nonzero values need no sign
        // observation. If both signs are unknown, keep the dynamic tie.
        if !(left_facts.may_negative_zero && right_facts.may_negative_zero) {
            let prefer_left = if maximum {
                !left_facts.may_negative_zero && right_facts.may_negative_zero
            } else {
                left_facts.may_negative_zero && !right_facts.may_negative_zero
            };
            let comparison = if prefer_left {
                if maximum {
                    BinaryOperator::GreaterEqualThan
                } else {
                    BinaryOperator::LessEqualThan
                }
            } else {
                beats
            };
            let selected = self.scalar_binary(comparison, left, right)?;
            self.push(selected.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
            self.copy(left.slot, result.slot);
            self.mark(&done);
            return Ok(result);
        }
        let right_checked = self.label();
        let left_beats = self.scalar_binary(beats, left, right)?;
        self.push(left_beats.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(right_checked));
        self.copy(left.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&right_checked);
        let right_beats = self.scalar_binary(beats, right, left)?;
        let tied = self.label();
        self.push(right_beats.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(tied));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&tied);
        // Equal operands differ only when both are zeros, and then the sign of 1 / left says
        // whether the left one is the preferred zero.
        let one = self.number_literal(1.0);
        let zero = self.number_literal(0.0);
        let reciprocal = self.scalar_binary(BinaryOperator::Division, one, left)?;
        let left_preferred = self.scalar_binary(sign, reciprocal, zero)?;
        self.push(left_preferred.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        self.copy(left.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }

    pub(super) fn number_pow(
        &mut self,
        base: ScalarValue,
        exponent: ScalarValue,
    ) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::Number);
        let nan = self.number_literal(f64::NAN);
        self.copy(nan.slot, result.slot);
        let end = self.label();
        let native = self.label();
        // ECMAScript specifies NaN here even for bases whose native Pow
        // special cases otherwise return one.
        let exponent_valid =
            self.scalar_binary(BinaryOperator::StrictEquality, exponent, exponent)?;
        self.push(exponent_valid.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let abs_base = self.extern_value(
            KnownExtern::MathAbsDouble.signature(),
            &[base],
            ScalarKind::Number,
        );
        let one = self.number_literal(1.0);
        let unit_base = self.scalar_binary(BinaryOperator::StrictEquality, abs_base, one)?;
        self.push(unit_base.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(native));
        let abs_exponent = self.extern_value(
            KnownExtern::MathAbsDouble.signature(),
            &[exponent],
            ScalarKind::Number,
        );
        let infinity = self.number_literal(f64::INFINITY);
        let infinite =
            self.scalar_binary(BinaryOperator::StrictEquality, abs_exponent, infinity)?;
        self.push(infinite.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(native));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&native);
        let powered = self.extern_value(
            KnownExtern::MathPow.signature(),
            &[base, exponent],
            ScalarKind::Number,
        );
        self.copy(powered.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }

    fn math_fround(&mut self, input: ScalarValue) -> ScalarValue {
        let single = SingleValue {
            slot: SlotId(self.buffer.heap.len()),
        };
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__single_{}", single.slot.0),
            ty: "SystemSingle".into(),
            initializer: Some(format!("{:08x}", 0f32.to_bits())),
        });
        self.abi_extern(
            KnownExtern::ConvertToSingle.signature(),
            &[input.slot],
            single.slot,
        );
        let result = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ConvertToDoubleSingle.signature(),
            &[single.slot],
            result.slot,
        );
        result
    }

    /// `Math.sign`: `1` for a positive value and `-1` for a negative one. `NaN` and the signed
    /// zeros are returned as they are, which is why the host `Math.Sign` (an `Int32`, and it
    /// throws on `NaN`) is not used.
    fn math_sign(&mut self, input: ScalarValue) -> Result<ScalarValue> {
        let zero = self.number_literal(0.0);
        let result = self.temporary(ScalarKind::Number);
        self.copy(input.slot, result.slot);
        let done = self.label();
        let not_positive = self.label();
        let positive = self.scalar_binary(BinaryOperator::GreaterThan, input, zero)?;
        self.push(positive.slot);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(not_positive));
        let one = self.number_literal(1.0);
        self.copy(one.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&not_positive);
        let negative = self.scalar_binary(BinaryOperator::LessThan, input, zero)?;
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let minus_one = self.number_literal(-1.0);
        self.copy(minus_one.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }

    fn math_round(&mut self, input: ScalarValue) -> Result<ScalarValue> {
        let zero = self.literal(ScalarKind::Number, format!("{:016x}", 0f64.to_bits()));
        let result = self.temporary(ScalarKind::Number);
        self.copy(input.slot, result.slot);
        let calculate = self.label();
        let done = self.label();
        let is_zero = self.scalar_binary(BinaryOperator::StrictEquality, input, zero)?;
        self.push(is_zero.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(calculate));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&calculate);
        let floor = self.extern_value(
            KnownExtern::MathFloor.signature(),
            &[input],
            ScalarKind::Number,
        );
        self.copy(floor.slot, result.slot);
        // Compare the fractional part rather than adding 0.5 to the input,
        // which rounds incorrectly near 0.5 and large integral doubles.
        let fraction = self.scalar_binary(BinaryOperator::Subtraction, input, floor)?;
        let half = self.literal(ScalarKind::Number, format!("{:016x}", 0.5f64.to_bits()));
        let increment = self.scalar_binary(BinaryOperator::GreaterEqualThan, fraction, half)?;
        let sign = self.label();
        self.push(increment.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(sign));
        let one = self.literal(ScalarKind::Number, format!("{:016x}", 1f64.to_bits()));
        let rounded = self.scalar_binary(BinaryOperator::Addition, floor, one)?;
        self.copy(rounded.slot, result.slot);
        self.mark(&sign);
        let negative = self.scalar_binary(BinaryOperator::LessThan, input, zero)?;
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let is_zero = self.scalar_binary(BinaryOperator::StrictEquality, result, zero)?;
        self.push(is_zero.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let negative_zero = self.literal(ScalarKind::Number, format!("{:016x}", (-0f64).to_bits()));
        self.copy(negative_zero.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }
}
