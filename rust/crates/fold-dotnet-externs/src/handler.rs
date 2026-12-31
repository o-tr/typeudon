//! The handler each declared extern is bound to, stated on its declaration.
use crate::*;
use typeudon_fold_vm::{AffineKind, AffineOp, AffineOperation};

/// What implements one declared signature. A declaration without a handler has an effect contract
/// but no evaluator here, so the fold host leaves its call in place.
#[derive(Clone, Copy)]
pub enum Handler {
    Integer {
        ty: IntegerType,
        arithmetic: Arithmetic,
        mode: Overflow,
    },
    IntegerBound {
        ty: IntegerType,
        bound: IntegerBound,
    },
    IntegerConversion {
        source: IntegerType,
        destination: IntegerType,
    },
    Primitive {
        ty: IntegerType,
        operation: BinaryPrimitive,
    },
    FloatArithmetic {
        ty: FloatType,
        arithmetic: FloatArithmetic,
    },
    FloatComparison {
        ty: FloatType,
        comparison: Comparison,
    },
    DoubleMath(DoubleMath),
    Bool(Operation),
    IntegerToString,
    IntegerToStringInvariant,
    StringLength,
    StringToCharArray,
    StringToCharArrayWhole,
    StringEquality,
    StringInequality,
    StringSubstring,
    StringReplace,
    StringCompareOrdinal,
    StringIndexOfOrdinal,
    StringTrim,
    StringTrimStart,
    StringTrimEnd,
    StringToLowerInvariant,
    StringToUpperInvariant,
    CharToString,
    CharToInt32,
    StringConcat,
    StringJoin,
    TruncateDouble,
    ReferenceEquals,
    Int32Negate,
    Int32ToDouble,
    ConvertToInt32Double,
    ConvertToInt64Double,
    ConvertToUInt32Double,
    UInt32ToDouble,
    CultureInvariant,
    Int32ToChar,
    SingleToDouble,
    ObjectConversion(ObjectConversion),
}

/// A handler attached to the declaration of one signature.
pub struct HandlerRow {
    pub signature: &'static str,
    pub handler: Handler,
}

typeudon_fold_vm::inventory::collect!(HandlerRow);

/// Declares a signature with the handler that implements it; the arguments after the handler are
/// those of `typeudon_fold_vm::declare!`.
macro_rules! declare_handled {
    ($handler:expr, $purity:ident, $foldable:literal, $signature:expr $(, options { $($options:tt)* })?) => {
        typeudon_fold_vm::declare!($purity, $foldable, $signature $(, options { $($options)* })?);
        typeudon_fold_vm::inventory::submit! {
            $crate::HandlerRow { signature: $signature, handler: $handler }
        }
    };
}
pub(crate) use declare_handled;

/// The handler of a declared signature.
pub fn handler(signature: &str) -> Option<Handler> {
    typeudon_fold_vm::inventory::iter::<HandlerRow>
        .into_iter()
        .find(|row| row.signature == signature)
        .map(|row| row.handler)
}

impl Handler {
    pub fn register<H>(
        self,
        r: &mut Registry<Context<H>>,
        s: &str,
    ) -> Option<Result<(), RegistrationError>> {
        Some(match self {
            Self::Integer {
                ty,
                arithmetic,
                mode,
            } => register_integer(r, s, ty, arithmetic, mode),
            Self::IntegerBound { ty, bound } => return register_integer_bound(r, s, ty, bound),
            Self::IntegerConversion {
                source,
                destination,
            } => register_integer_conversion(r, s, source, destination, Overflow::Checked),
            Self::Primitive { ty, operation } => register_binary_primitive(r, s, ty, operation),
            Self::FloatArithmetic { ty, arithmetic } => {
                register_float_arithmetic(r, s, ty, arithmetic)
            }
            Self::FloatComparison { ty, comparison } => {
                register_float_comparison(r, s, ty, comparison)
            }
            Self::DoubleMath(math) => register_double_math(r, s, math),
            Self::Bool(operation) => register(r, s, operation),
            Self::IntegerToString => register_integer_to_string(r, s),
            Self::IntegerToStringInvariant => register_integer_to_string_invariant(r, s),
            Self::StringLength => register_string_length(r, s),
            Self::StringToCharArray => register_string_to_char_array(r, s),
            Self::StringToCharArrayWhole => register_string_to_char_array_whole(r, s),
            Self::StringEquality => {
                register_string_equality(r, s, StringEqualityModel::Utf16Ordinal)
            }
            Self::StringInequality => {
                register_string_inequality(r, s, StringEqualityModel::Utf16Ordinal)
            }
            Self::StringSubstring => register_string_substring(r, s),
            Self::StringReplace => register_string_replace(r, s),
            Self::StringCompareOrdinal => register_string_compare_ordinal(r, s),
            Self::StringIndexOfOrdinal => register_string_index_of_ordinal(r, s),
            Self::StringTrim => register_string_trim(r, s, true, true),
            Self::StringTrimStart => register_string_trim(r, s, true, false),
            Self::StringTrimEnd => register_string_trim(r, s, false, true),
            Self::StringToLowerInvariant => register_string_to_lower_invariant(r, s),
            Self::StringToUpperInvariant => register_string_to_upper_invariant(r, s),
            Self::CharToInt32 => register_char_to_int32(r, s),
            Self::CharToString => register_char_to_string(r, s),
            Self::StringConcat => register_string_concat::<H, MAX_STRING_UNITS>(r, s),
            Self::StringJoin => register_string_join::<H, MAX_STRING_UNITS>(r, s),
            Self::TruncateDouble => register_truncate_double(r, s),
            Self::ReferenceEquals => register_reference_equals(r, s),
            Self::Int32Negate => register_int32_negate(r, s),
            Self::Int32ToDouble => register_int32_to_double(r, s),
            Self::ConvertToUInt32Double => register_convert_to_uint32_double(r, s),
            Self::UInt32ToDouble => register_uint32_to_double(r, s),
            Self::ConvertToInt32Double => register_convert_to_int32_double(r, s),
            Self::ConvertToInt64Double => register_convert_to_int64_double(r, s),
            Self::CultureInvariant => register_culture_invariant(r, s),
            Self::Int32ToChar => register_int32_to_char(r, s),
            Self::SingleToDouble => register_single_to_double(r, s),
            Self::ObjectConversion(conversion) => {
                register_object_conversion(r, s, conversion, CulturePolicy::Invariant)
            }
        })
    }

    /// The arithmetic or comparison the symbolic loop evaluator may assume for this handler.
    pub fn affine(self) -> Option<AffineOperation> {
        let kind = |ty| match ty {
            IntegerType::I32 => Some(AffineKind::I32),
            IntegerType::U32 => Some(AffineKind::U32),
            IntegerType::I64 => Some(AffineKind::I64),
            IntegerType::U64 => Some(AffineKind::U64),
            _ => None,
        };
        let float = |ty| match ty {
            FloatType::F32 => AffineKind::F32,
            FloatType::F64 => AffineKind::F64,
        };
        let (kind, op) = match self {
            Self::Integer {
                ty,
                arithmetic: Arithmetic::Add,
                mode: Overflow::Unchecked,
            } => (kind(ty)?, AffineOp::Add),
            Self::Integer {
                ty,
                arithmetic: Arithmetic::Subtract,
                mode: Overflow::Unchecked,
            } => (kind(ty)?, AffineOp::Sub),
            Self::Primitive { ty, operation } => (kind(ty)?, primitive_op(operation)?),
            Self::FloatArithmetic {
                ty,
                arithmetic: FloatArithmetic::Add,
            } => (float(ty), AffineOp::Add),
            Self::FloatArithmetic {
                ty,
                arithmetic: FloatArithmetic::Subtract,
            } => (float(ty), AffineOp::Sub),
            Self::FloatComparison { ty, comparison } => (float(ty), comparison_op(comparison)),
            _ => return None,
        };
        Some(AffineOperation::new(kind, op))
    }
}

fn primitive_op(operation: BinaryPrimitive) -> Option<AffineOp> {
    Some(match operation {
        BinaryPrimitive::Equal => AffineOp::Equal,
        BinaryPrimitive::NotEqual => AffineOp::NotEqual,
        BinaryPrimitive::Less => AffineOp::Less,
        BinaryPrimitive::LessEqual => AffineOp::LessEqual,
        BinaryPrimitive::Greater => AffineOp::Greater,
        BinaryPrimitive::GreaterEqual => AffineOp::GreaterEqual,
        _ => return None,
    })
}

fn comparison_op(comparison: Comparison) -> AffineOp {
    match comparison {
        Comparison::Equal => AffineOp::Equal,
        Comparison::NotEqual => AffineOp::NotEqual,
        Comparison::Less => AffineOp::Less,
        Comparison::LessEqual => AffineOp::LessEqual,
        Comparison::Greater => AffineOp::Greater,
        Comparison::GreaterEqual => AffineOp::GreaterEqual,
    }
}
