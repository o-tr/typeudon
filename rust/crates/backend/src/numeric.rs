use super::*;

fn possibly_missing_string(ty: ValueType) -> bool {
    ty.payload == Some(PayloadKind::Scalar(ScalarKind::String)) && ty.undefined && !ty.null
}

fn number_addend(ty: ValueType) -> bool {
    ty == ValueType::UNDEFINED
        || (ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number)) && !ty.null)
}

/// A union that may hold a string, which the checker's `string` for a read may stand for: a
/// narrowing does not last past a write through another reference.
pub(super) fn may_be_string_union(ty: ValueType) -> bool {
    matches!(ty.payload, Some(PayloadKind::Mixed(kinds)) if kinds.contains(ScalarKind::String))
}

/// Which side holds the Number before an implicit conversion. This same
/// classification is used by the result-typing query and by emission.
#[derive(Clone, Copy)]
pub(super) enum NumberSide {
    Left,
    Right,
}

impl NumberSide {
    fn beside_possible_text(left: ValueType, right: ValueType) -> Option<Self> {
        if number_addend(left) && possibly_missing_string(right) {
            Some(Self::Left)
        } else if possibly_missing_string(left) && number_addend(right) {
            Some(Self::Right)
        } else {
            None
        }
    }

    fn operands<T>(self, left: T, right: T) -> (T, T) {
        match self {
            Self::Left => (left, right),
            Self::Right => (right, left),
        }
    }
}

pub(super) fn number_optional_text_type(left: ValueType, right: ValueType) -> Option<ValueType> {
    NumberSide::beside_possible_text(left, right).map(|_| {
        ValueType::mixed(
            typeudon_hir::MixedKinds::pair(ScalarKind::Number, ScalarKind::String)
                .expect("number and string are distinct member kinds"),
        )
    })
}

/// Leave a checked implicit conversion inside the operator until the String
/// arm is known. Unknown static type is not a presence proof: emission
/// classifies the two evaluated operands before doing the conversion.
pub(super) fn optional_text_addition_operands<'a>(
    left: &'a Expr,
    right: &'a Expr,
    mut type_of: impl FnMut(&Expr) -> Option<ValueType>,
) -> (&'a Expr, &'a Expr, Option<NumberSide>) {
    let may_need_dispatch = |ty: Option<ValueType>| {
        ty.is_none_or(|ty| {
            possibly_missing_string(ty) || ty == ValueType::UNDEFINED || may_be_string_union(ty)
        })
    };
    // Why a union beside a union too: the number the checker saw may be a string by now.
    let may_add = |number: Option<ValueType>, other: Option<ValueType>| {
        number.is_none_or(|number| {
            number_addend(number)
                || may_be_string_union(number) && other.is_some_and(may_be_string_union)
        })
    };
    if let Some(number) = left.implicit_addition_number()
        && let other = type_of(right)
        && may_need_dispatch(other)
        && may_add(type_of(number), other)
    {
        (number, right, Some(NumberSide::Left))
    } else if let Some(number) = right.implicit_addition_number()
        && let other = type_of(left)
        && may_need_dispatch(other)
        && may_add(type_of(number), other)
    {
        (left, number, Some(NumberSide::Right))
    } else {
        (left, right, None)
    }
}

impl Emitter<'_> {
    /// Apply the already checked conversion after both GetValue operations, if
    /// the emitted operands prove that this is an unconditionally text addition.
    pub(super) fn finish_optional_text_operands(
        &mut self,
        left: Value,
        right: Value,
        number_side: Option<NumberSide>,
    ) -> Result<(Value, Value, bool)> {
        let Some(side) = number_side else {
            return Ok((left, right, false));
        };
        let (number, other) = side.operands(left, right);
        // The two are added by the kinds they hold.
        if Self::adds_by_kind(number.ty, other.ty) {
            return Ok((left, right, false));
        }
        if !(number_addend(number.ty)) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::UnprovenNumberOperandOfAnImplicitNumber,
                format_args!("unproven Number operand of an implicit Number-to-text addition"),
            ));
        };
        if possibly_missing_string(other.ty) || other.ty == ValueType::UNDEFINED {
            return Ok((left, right, true));
        }
        if !(other.ty == ValueType::plain(ScalarKind::String)) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ImplicitNumberToTextAdditionRequiresA,
                format_args!(
                    "implicit Number-to-text addition requires a String or undefined operand"
                ),
            ));
        };
        let text = self.number_text(number)?;
        let (left, right) = side.operands(text, other);
        Ok((left, right, false))
    }

    // Conversion belongs to numeric operators, not storage or host calls.
    // A present Number is copied unchanged, including its signed zero.
    pub(super) fn numeric_operand(&mut self, value: Value) -> Result<ScalarValue> {
        match numeric_contract::require_number_operand(value.ty)? {
            typeudon_hir::NumberOperand::WidenSingle => {
                return Ok(self.widen_single(value.plain()?));
            }
            typeudon_hir::NumberOperand::NumberOrNullish => {}
        }
        if !value.ty.nullable() {
            return value.plain();
        }
        if value.tag.is_none() {
            return Ok(self.number_literal(if value.ty.null { 0.0 } else { f64::NAN }));
        }
        let result = self.temporary(ScalarKind::Number);
        let nan = self.number_literal(f64::NAN);
        self.copy(nan.slot, result.slot);
        let end = self.label();
        let not_null = self.label();
        let tag = value.tag_slot();
        let null_tag = self.tag_literal(1);
        let is_null = self.tags_equal(tag, null_tag);
        self.push(is_null.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(not_null));
        let zero = self.number_literal(0.0);
        self.copy(zero.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&not_null);
        if let Some(payload) = value.payload {
            let present_tag = self.tag_literal(0);
            let is_present = self.tags_equal(tag, present_tag);
            self.push(is_present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            self.copy(payload, result.slot);
        }
        self.mark(&end);
        Ok(result)
    }
    /// Why only a Number that may be `undefined`: ToInt32 maps it to zero, so an element read that
    /// is not proven in bounds is a defined operand of a bitwise or shift operator. A `null`
    /// operand and an operand with no payload stay refused, as the other nullable conversions do.
    fn bitwise_operand(&mut self, value: Value) -> Result<ScalarValue> {
        if value.ty.undefined
            && !value.ty.null
            && value.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
        {
            return self.numeric_operand(value);
        }
        Ok(self.widen_single(value.plain()?))
    }
    /// GetValue has already run for both operands. The presence of the String
    /// alone decides the arm. A missing Number is spelled "undefined" only
    /// in the present String arm; otherwise numeric addition returns NaN.
    pub(super) fn number_plus_optional_text(
        &mut self,
        left: Value,
        right: Value,
        printer_site: bool,
    ) -> Result<Option<Value>> {
        let Some(side) = NumberSide::beside_possible_text(left.ty, right.ty) else {
            return Ok(None);
        };
        let (number, maybe) = side.operands(left, right);
        let (left_present, right_present) = side.operands(number, maybe.present());
        let to = number_optional_text_type(left.ty, right.ty)
            .expect("optional-text addition has a mixed result");
        let result = self.allocate(to);
        let absent = self.label();
        let end = self.label();
        self.branch_if_absent(maybe, absent);
        // Retain the checked printer demand for dynamic Numbers only in this arm.
        let previous = self.mode.printer_site;
        self.mode.printer_site |= printer_site;
        let text = self.value_binary(BinaryOperator::Addition, left_present, right_present);
        self.mode.printer_site = previous;
        let boxed = self.mixed_box(text?.into(), to)?;
        self.copy(boxed.slot(), result.slot());
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        let nan = self.number_literal(f64::NAN);
        let boxed = self.mixed_box(nan.into(), to)?;
        self.copy(boxed.slot(), result.slot());
        self.mark(&end);
        Ok(Some(result))
    }
    pub(super) fn value_binary(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
    ) -> Result<ScalarValue> {
        self.value_binary_at(operator, left, right, None)
    }
    pub(super) fn value_binary_at(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
        site: Option<ExprId>,
    ) -> Result<ScalarValue> {
        use operators::BinaryRule;
        let (left, right) = match operators::binary_rule(operator, left.ty, right.ty) {
            BinaryRule::Equality => return self.equality(operator, left, right),
            BinaryRule::Concat => {
                let left = self.primitive_to_text(left, false)?;
                let right = self.primitive_to_text(right, false)?;
                return self.concat(left, right);
            }
            BinaryRule::StringRelational => {
                return self.string_relational(operator, left, right);
            }
            BinaryRule::BigInt => {
                return self.bigint_binary(operator, left.plain()?, right.plain()?, site);
            }
            BinaryRule::IntNumberRelational => {
                let mut left = left.plain()?;
                let mut right = right.plain()?;
                for side in [&mut left, &mut right] {
                    if side.kind == ScalarKind::UdonInt {
                        *side = self.int32_number(integer::Int32Value(side.slot));
                    }
                }
                return self.scalar_binary(operator, left, right);
            }
            BinaryRule::BigIntNumberRelational => {
                return self.bigint_number_comparison(operator, left.plain()?, right.plain()?);
            }
            BinaryRule::Udon(kind) => {
                return self.udon_binary(kind, operator, left.plain()?, right.plain()?);
            }
            BinaryRule::UdonLong => {
                return self.scalar_binary(operator, left.plain()?, right.plain()?);
            }
            BinaryRule::Numeric => (self.numeric_operand(left)?, self.numeric_operand(right)?),
            BinaryRule::Bitwise => (self.bitwise_operand(left)?, self.bitwise_operand(right)?),
        };
        if operator == BinaryOperator::Exponential {
            return self.number_pow(left, right);
        }
        self.scalar_binary(operator, left, right)
    }
}
