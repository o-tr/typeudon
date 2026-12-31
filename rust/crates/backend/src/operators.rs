//! Which rule an operator follows on two operand types, and what it answers. The emitters lower
//! by the rule chosen here and the type table reads the result from the same rule.
use super::*;

/// How the operands of a binary operator are combined once both are values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BinaryRule {
    Concat,
    StringRelational,
    /// Mathematical bigint operands, in any of their carriers.
    BigInt,
    IntNumberRelational,
    BigIntNumberRelational,
    /// The .NET operators of a Udon integer kind.
    Udon(ScalarKind),
    UdonLong,
    /// Both operands converted to Number.
    Numeric,
    /// Both operands converted for a JavaScript bit operation.
    Bitwise,
    /// Equality with presence, kind and identity checks before any scalar conversion.
    Equality,
}

/// The kind of unary `-`, `+` or `~` on an operand type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum UnaryRule {
    BigInt,
    UdonInt,
    /// The operand converted to Number.
    Numeric,
    /// The operand converted for `~`.
    Bitwise,
}

fn scalar(ty: ValueType) -> Option<ScalarKind> {
    match ty.payload? {
        PayloadKind::Scalar(kind) => Some(kind),
        _ => None,
    }
}

/// Whether a relational comparison of these two is one of strings.
fn textual(left: ValueType, right: ValueType) -> bool {
    [left, right].iter().all(|ty| {
        !ty.null
            && (ty.payload == Some(PayloadKind::Scalar(ScalarKind::String))
                || *ty == ValueType::UNDEFINED)
    })
}

/// A candidate for `reference_equality`. That comparison owns compatibility of
/// the two handles, including object views and the exclusion of value structs.
pub(super) fn reference_operand(ty: ValueType) -> bool {
    matches!(
        ty.payload,
        Some(
            PayloadKind::Array(_)
                | PayloadKind::TypedArray(_)
                | PayloadKind::NativeArray(_)
                | PayloadKind::List(_)
                | PayloadKind::Object(_)
                | PayloadKind::View(_)
                | PayloadKind::Map(_)
                | PayloadKind::Builtin(_)
                | PayloadKind::Native(NativeKind::External(_))
        )
    )
}

/// Reference families whose identity is available to an ordinary array
/// search. Array element and needle selection consume the same contract.
pub(super) fn searchable_reference(ty: ValueType) -> bool {
    matches!(
        ty.payload,
        Some(
            PayloadKind::Object(_)
                | PayloadKind::View(_)
                | PayloadKind::Builtin(BuiltinKind::Promise)
                | PayloadKind::List(_)
                | PayloadKind::Native(NativeKind::External(_))
        )
    )
}

/// The operator that compares these two: `==` of two present references is `===`.
/// IsLooselyEqual uses IsStrictlyEqual for two objects. Neither a possible absence nor a primitive
/// may skip its own comparison rules.
pub(super) fn equality_operator(
    operator: BinaryOperator,
    left: ValueType,
    right: ValueType,
) -> BinaryOperator {
    let references = [left, right]
        .iter()
        .all(|ty| reference_operand(*ty) && !ty.nullable());
    match operator {
        BinaryOperator::Equality if references => BinaryOperator::StrictEquality,
        BinaryOperator::Inequality if references => BinaryOperator::StrictInequality,
        _ => operator,
    }
}

pub(super) fn binary_rule(
    operator: BinaryOperator,
    left: ValueType,
    right: ValueType,
) -> BinaryRule {
    use BinaryOperator as Op;
    use ScalarKind as Kind;
    let plain = ValueType::plain;
    // The rule of an operator that no pair of operand kinds below has a rule of its own for.
    let ordinary = match operator {
        Op::StrictEquality | Op::StrictInequality | Op::Equality | Op::Inequality => {
            return BinaryRule::Equality;
        }
        Op::Addition
        | Op::Subtraction
        | Op::Multiplication
        | Op::Division
        | Op::Remainder
        | Op::Exponential
        | Op::LessThan
        | Op::LessEqualThan
        | Op::GreaterThan
        | Op::GreaterEqualThan => BinaryRule::Numeric,
        Op::BitwiseAnd
        | Op::BitwiseOR
        | Op::BitwiseXor
        | Op::ShiftLeft
        | Op::ShiftRight
        | Op::ShiftRightZeroFill => BinaryRule::Bitwise,
    };
    let relational = operator.is_ordering();
    let (a, b) = (scalar(left), scalar(right));
    let either = |kind| a == Some(kind) || b == Some(kind);
    if operator == Op::Addition && left.addition_uses_text(right) {
        return BinaryRule::Concat;
    }
    if relational && textual(left, right) {
        return BinaryRule::StringRelational;
    }
    if let (Some(a), Some(b)) = (a, b)
        && bigint::bigint_comparison_kinds(a, b)
    {
        return BinaryRule::BigInt;
    }
    if relational
        && ((left == plain(Kind::UdonInt) && right == plain(Kind::Number))
            || (left == plain(Kind::Number) && right == plain(Kind::UdonInt)))
    {
        return BinaryRule::IntNumberRelational;
    }
    let bigint_or_number = |ty| ty == plain(Kind::BigInt) || ty == plain(Kind::Number);
    if relational && bigint_or_number(left) && bigint_or_number(right) && left != right {
        return BinaryRule::BigIntNumberRelational;
    }
    if let Some(kind) = [Kind::UdonULong, Kind::UdonUInt, Kind::UdonInt]
        .into_iter()
        .find(|kind| either(*kind))
    {
        return BinaryRule::Udon(kind);
    }
    if left == plain(Kind::UdonLong) && right == plain(Kind::UdonLong) {
        return BinaryRule::UdonLong;
    }
    ordinary
}

/// The kind the right operand of a Udon integer operator has: a shift takes an Int32 count.
pub(super) fn udon_right_kind(kind: ScalarKind, operator: BinaryOperator) -> ScalarKind {
    // UdonULong has no right shift, so `>>` there asks for two UInt64 operands like any other.
    let shift = operator == BinaryOperator::ShiftLeft
        || operator == BinaryOperator::ShiftRight && kind != ScalarKind::UdonULong;
    if shift { ScalarKind::UdonInt } else { kind }
}

/// The method of a Udon integer operator and the kind it answers.
pub(super) fn udon_operator(
    kind: ScalarKind,
    operator: BinaryOperator,
) -> Result<(&'static str, ScalarKind)> {
    use BinaryOperator as Op;
    use ScalarKind as Kind;
    let boolean = |method| Ok((method, Kind::Boolean));
    let same = |method| Ok((method, kind));
    let int = kind == Kind::UdonInt;
    let long = kind == Kind::UdonULong;
    match operator {
        Op::Addition => same("Addition"),
        Op::Subtraction => same("Subtraction"),
        Op::BitwiseOR => same("LogicalOr"),
        Op::ShiftLeft => same("LeftShift"),
        Op::BitwiseAnd if !long => same("LogicalAnd"),
        Op::ShiftRight if !long => same("RightShift"),
        Op::BitwiseXor if int => same("LogicalXor"),
        Op::Multiplication if int => same("Multiplication"),
        Op::Division if int => same("Division"),
        Op::Remainder if int => same("Remainder"),
        Op::Equality | Op::StrictEquality => boolean("Equality"),
        Op::Inequality | Op::StrictInequality => boolean("Inequality"),
        Op::GreaterThan if int || long => boolean("GreaterThan"),
        Op::LessThan if int => boolean("LessThan"),
        Op::LessEqualThan if int => boolean("LessThanOrEqual"),
        Op::GreaterEqualThan if int => boolean("GreaterThanOrEqual"),
        _ => Err(crate::refusals::reject(
            match kind {
                Kind::UdonULong => crate::refusals::RuleId::UnsupportedUdonulongOperator,
                Kind::UdonUInt => crate::refusals::RuleId::UnsupportedUdonuintOperator,
                _ => crate::refusals::RuleId::UnsupportedUdonintOperator,
            },
            format_args!(
                "unsupported {} operator",
                match kind {
                    Kind::UdonULong => "UdonULong",
                    Kind::UdonUInt => "UdonUInt",
                    _ => "UdonInt",
                }
            ),
        )),
    }
}

/// A pair of native payloads for which neither scalar comparison nor reference
/// identity is established. A nullish literal has no payload to compare.
pub(super) fn unsupported_native_equality(
    left: ValueType,
    right: ValueType,
) -> Option<&'static str> {
    let (PayloadKind::Native(left), PayloadKind::Native(right)) = (left.payload?, right.payload?)
    else {
        return None;
    };
    [left, right].into_iter().find_map(|kind| match kind {
        NativeKind::Token => Some("DataToken"),
        NativeKind::List => Some("DataList"),
        NativeKind::Dictionary => Some("DataDictionary"),
        NativeKind::Vector2 => Some("Vector2"),
        NativeKind::Vector3 => Some("Vector3"),
        NativeKind::External(_) => None,
    })
}

/// The reference identity emitter has already joined related native classes
/// and aligned object/view payloads. These settled operand representations
/// still need an identity contract; a structural value has its own Equals
/// operation. The source dispatcher only routes strict present-reference
/// comparisons here, so a different operator is a validation invariant.
pub(super) fn require_reference_identity(
    operator: BinaryOperator,
    left: ValueType,
    right: ValueType,
) -> Result<()> {
    use crate::refusals::RuleId;
    if left != right || left.nullable() {
        return Err(RuleId::ReferenceIdentityRequiresMatchingPresentTypes.error());
    }
    if matches!(left.payload, Some(PayloadKind::Native(NativeKind::External(class))) if class.0.struct_storage.is_some())
    {
        return Err(RuleId::ReferenceIdentityExcludesStructValues.error());
    }
    if !operator.is_strict_equality() {
        return Err(RuleId::ReferenceIdentityRequiresStrictEquality.error());
    }
    Ok(())
}

/// The result of a binary operation on two established operand types. `None` where the emitter
/// refuses the combination or its result depends on a proof the facts here do not carry.
pub(super) fn binary_type_of(
    operator: BinaryOperator,
    left: ValueType,
    right: ValueType,
) -> Option<ValueType> {
    use BinaryOperator as Op;
    use ScalarKind as Kind;
    let plain = ValueType::plain;
    if operator.is_equality() {
        return unsupported_native_equality(left, right)
            .is_none()
            .then(|| plain(Kind::Boolean));
    }
    let rule = binary_rule(operator, left, right);
    if operator.is_ordering() {
        // A comparison converts both operands to Number unless both are strings; an unknown
        // payload has no such conversion, so its result is not established here.
        let unknown = [left, right].iter().any(|ty| ty.is_opaque());
        return (rule == BinaryRule::StringRelational || !unknown).then(|| plain(Kind::Boolean));
    }
    if rule != BinaryRule::Concat
        && operator == Op::Addition
        && crate::Emitter::adds_by_kind(left, right)
    {
        return Some(crate::mixed::number_or_string());
    }
    match rule {
        BinaryRule::Concat => Some(plain(Kind::String)),
        BinaryRule::BigInt => (operator != Op::ShiftRightZeroFill).then(|| plain(Kind::BigInt)),
        BinaryRule::Udon(kind) => {
            let (_, output) = udon_operator(kind, operator).ok()?;
            (left == plain(kind) && right == plain(udon_right_kind(kind, operator)))
                .then(|| plain(output))
        }
        BinaryRule::UdonLong => binary_signature(operator, Kind::UdonLong, Kind::UdonLong)
            .ok()
            .map(|(_, output)| plain(output)),
        BinaryRule::Numeric => (left.number_operand().is_some()
            && right.number_operand().is_some())
        .then(|| plain(Kind::Number)),
        BinaryRule::Bitwise => {
            let number = |ty: ValueType| {
                (ty.payload == Some(PayloadKind::Scalar(Kind::Number))
                    && (!ty.nullable() || (ty.undefined && !ty.null)))
                    || ty == plain(Kind::Single)
            };
            (number(left) && number(right)).then(|| plain(Kind::Number))
        }
        // Comparisons are answered above.
        BinaryRule::StringRelational
        | BinaryRule::IntNumberRelational
        | BinaryRule::BigIntNumberRelational
        | BinaryRule::Equality => None,
    }
}

/// The rule of unary `-`, `+` or `~` on an operand of type `argument`.
pub(super) fn unary_rule(operator: UnaryOperator, argument: ValueType) -> UnaryRule {
    let bigint = argument == ValueType::plain(ScalarKind::BigInt);
    match operator {
        UnaryOperator::UnaryNegation if bigint => UnaryRule::BigInt,
        UnaryOperator::UnaryNegation if argument == ValueType::plain(ScalarKind::UdonInt) => {
            UnaryRule::UdonInt
        }
        UnaryOperator::BitwiseNot if bigint => UnaryRule::BigInt,
        UnaryOperator::BitwiseNot => UnaryRule::Bitwise,
        UnaryOperator::UnaryNegation
        | UnaryOperator::UnaryPlus
        | UnaryOperator::LogicalNot
        | UnaryOperator::Typeof
        | UnaryOperator::Void => UnaryRule::Numeric,
    }
}

/// The result of a unary operation, by the same rule the emitter lowers it by.
pub(super) fn unary_type(
    operator: UnaryOperator,
    argument: Option<ValueType>,
) -> Option<ValueType> {
    let plain = ValueType::plain;
    match operator {
        UnaryOperator::Void => Some(ValueType::UNDEFINED),
        UnaryOperator::Typeof => Some(plain(ScalarKind::String)),
        UnaryOperator::LogicalNot => Some(plain(ScalarKind::Boolean)),
        UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus | UnaryOperator::BitwiseNot => {
            let ty = argument?;
            match unary_rule(operator, ty) {
                UnaryRule::BigInt | UnaryRule::UdonInt => Some(ty),
                UnaryRule::Numeric => ty.number_operand().map(|_| plain(ScalarKind::Number)),
                UnaryRule::Bitwise => {
                    if ty == plain(ScalarKind::UdonInt) {
                        Some(ty)
                    } else {
                        // The Number and Single widen to a Number; a UdonLong coerces
                        // through Int32 to the same Number result.
                        [ScalarKind::Number, ScalarKind::Single, ScalarKind::UdonLong]
                            .into_iter()
                            .any(|kind| ty == plain(kind))
                            .then(|| plain(ScalarKind::Number))
                    }
                }
            }
        }
    }
}
