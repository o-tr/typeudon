//! The fault contracts of host operations: the `faults` column of the one table of host
//! operations, `host_effects::host_row`.
//!
//! A host operation cannot fault natively when its receiver and operands have the types listed
//! in one of its signatures; the signature also names the type of the result.
use typeudon_hir::{BuiltinKind, ListOp, ScalarKind};

/// What the receiver has to be. Every variant excludes `null` and `undefined`.
#[derive(Clone, Copy)]
pub enum Receiver {
    /// Whatever it is, if anything.
    Any,
    /// An exact present builtin representation.
    Builtin(BuiltinKind),
    /// A map, where the operation's own map type has scalar keys.
    MapOfScalarKeys,
    /// No receiver: a function of its operands alone.
    None,
    /// An array of scalars that may hold `null`, restricted to `only` unless that is empty.
    NullableScalarArray { only: &'static [ScalarKind] },
    /// An array of references.
    ReferenceArray,
    /// An array of any element kind.
    Array,
    /// A typed array.
    TypedArray,
    /// An array or a typed array.
    ArrayOrTypedArray,
    /// An array of scalars, restricted to `only` unless that is empty.
    ScalarArray { only: &'static [ScalarKind] },
    /// A list whose element kind is not in `except`.
    List { except: &'static [ScalarKind] },
    /// An array of scalars, objects or views, which `pop` and `shift` take an element out of.
    Shiftable,
    /// A String that cannot be null.
    Text,
    /// A map.
    Map,
    /// A map with scalar keys that cannot be null and a known value type.
    KeyedMap,
}

/// What one operand has to be.
#[derive(Clone, Copy)]
pub enum Operand {
    /// A Number.
    Number,
    /// A present Number proved at every visit to be an integer within Int32.
    /// Its checker-selected Double-to-Int32 conversion cannot fault.
    NumberInInt32,
    /// A value of any one of these scalar kinds.
    OneOf(&'static [ScalarKind]),
    /// Anything.
    Any,
    /// A Number, a Boolean, a String, or `null` or `undefined`.
    Primitive,
    /// A value the Number operations take: a Number, or one that is never read.
    Numeric,
    /// A Number or the literal `undefined`.
    NumberOrUndefined,
    /// As `NumberOrUndefined`, and also a Number that may be `undefined`.
    MaybeNumber,
    /// A String.
    Text,
    /// The Number literal zero.
    Zero,
    /// A value of the scalar kind of the receiver's elements.
    ScalarElement,
    /// A present scalar needle admitted by the receiver element's search comparison domain, or
    /// the literal `null` where the receiver may hold null. Stores keep the exact element contract.
    SearchNeedle,
    /// A value of exactly the type of the receiver's elements.
    ElementType,
    /// A value the receiver stores: of the element's type, or `null` where it holds nulls.
    StoredElement,
    /// A value of the receiver's own type.
    ReceiverType,
    /// The relative start or end of a list operation: a Number, an `UdonInt` or `undefined`,
    /// which reads as omitted.
    Bound,
    /// A scalar array of the receiver's element kind, or one value of it.
    ConcatPart,
    /// A value an array of nullable scalars stores.
    NullableScalar,
    /// A value an array of references stores.
    ReferenceElement,
    /// A value of the list's element kind.
    ListValue,
    /// A present needle admitted by the scalar search comparison domain, not a stored value.
    ListSearchNeedle,
    /// A list of the receiver's own kind.
    ListOther,
    /// A list index or length, which lowering checks at run time: a Number or an `UdonInt`.
    ExactInteger,
    /// An array of any element kind that is neither `null` nor `undefined`.
    PresentArray,
    /// The native array of the checked collection's element kind.
    NativeSource,
    /// The matching present JS scalar array for a native factory copy.
    ScalarArraySource,
    /// A value of the map's key type.
    MapKey,
    /// A key a lookup takes: a `MapKey`, or one that `lookup_may_miss`.
    LookupKey,
    /// A value a map stores: of its value type, or `null` where it holds nulls.
    MapStored,
}

/// The type of the call's value.
#[derive(Clone, Copy)]
pub enum Output {
    /// The receiver's type.
    Receiver,
    Plain(ScalarKind),
    /// An exact present builtin representation.
    Builtin(BuiltinKind),
    /// The concrete object type a verified caught-packet projection names.
    CaughtObject,
    /// A scalar on success, or `undefined` when no value is present.
    PlainOrUndefined(ScalarKind),
    /// `undefined`.
    Undefined,
    /// The scalar kind of the bigint representation the host operation names.
    BigIntRepresentation,
    /// The first key of the map the operation names, or `undefined`.
    HostMapFirstKey,
    /// The keys or the values of the map the operation names, as a fresh array.
    HostMapItems,
    /// An array of Strings.
    StringArray,
    /// An array of the receiver's scalar kind.
    ScalarArrayOfReceiver,
    /// The element a `pop` or `shift` removes, or `undefined` from an empty array.
    ShiftedOrUndefined,
    /// The element of a list.
    ListElement,
    /// A list of the receiver's kind.
    List,
    /// A fresh native array of the receiver's kind and length.
    NativeArrayCopy,
    /// The value of a map, or `undefined` where the key is absent.
    MapValueOrUndefined,
    /// The value of a map the key of which is present.
    MapValue,
    /// Nothing the analysis tracks.
    Untracked,
}

/// One way to call an operation without a native fault: the first `required` of `operands`
/// are given, then up to the rest of `operands`, then any number of `rest`.
#[derive(Clone, Copy)]
pub struct Signature {
    pub receiver: Receiver,
    pub operands: &'static [Operand],
    pub required: usize,
    pub rest: Option<Operand>,
    pub output: Output,
}

impl Signature {
    pub fn accepts_arity(&self, given: usize) -> bool {
        given >= self.required && (self.rest.is_some() || given <= self.operands.len())
    }

    pub fn operand(&self, position: usize) -> Operand {
        self.operands
            .get(position)
            .copied()
            .or(self.rest)
            .unwrap_or(Operand::Number)
    }
}

pub const fn new(receiver: Receiver, operands: &'static [Operand], required: usize) -> Signature {
    Signature {
        receiver,
        operands,
        required,
        rest: None,
        output: Output::Receiver,
    }
}

pub const fn answering(signature: Signature, output: Output) -> Signature {
    Signature {
        output,
        ..signature
    }
}

use Operand::{
    Any as AnyOperand, Bound, ConcatPart, ElementType, ExactInteger, ListOther, ListSearchNeedle,
    ListValue, LookupKey, MapKey, MapStored, MaybeNumber, NullableScalar, Number,
    NumberOrUndefined, Numeric, OneOf, Primitive, ReceiverType, ReferenceElement, ScalarElement,
    SearchNeedle, StoredElement, Text as TextOperand, Zero,
};
use Receiver::{Array, ArrayOrTypedArray, KeyedMap, List, Map, ScalarArray, TypedArray};

const TEXT: Receiver = Receiver::Text;

/// The bounds `slice` and `subarray` take clamp into the array instead of failing.
const POSITIONS: &[Operand] = &[Number, Number];

pub(crate) static ARRAY_LENGTH_CHECK: &[Signature] = &[answering(
    new(Receiver::Any, &[Number], 1),
    Output::Untracked,
)];

pub(crate) static FILL: &[Signature] = &[
    // Any present array: bounds are Numbers and the stored value is one the element holds.
    new(Array, &[StoredElement, Number, Number], 1),
    // A present typed array converts a Number and clamps the bounds.
    new(TypedArray, &[Number, MaybeNumber, MaybeNumber], 1),
];
pub(crate) static COPY_WITHIN: &[Signature] = &[new(
    TypedArray,
    &[NumberOrUndefined, NumberOrUndefined, NumberOrUndefined],
    2,
)];
/// The same bounded scan reads a nullable element's tag before comparing its present
/// Number, String or Boolean payload with a needle its element search domain admits.
/// Null is compared without reading a payload. Undefined needles remain outside this
/// contract: stored undefined and holes require different proofs for a strict index search.
const NULLABLE_SEARCH: Receiver = Receiver::NullableScalarArray {
    only: &[ScalarKind::Number, ScalarKind::String, ScalarKind::Boolean],
};

/// An integer cursor checks both live bounds before reading the occupied-index flag.
pub(crate) static INDEX_OCCUPANCY: &[Signature] = &[answering(
    new(Receiver::ReferenceArray, &[Operand::NumberInInt32], 1),
    Output::Plain(ScalarKind::Boolean),
)];
pub(crate) static INCLUDES: &[Signature] = &[
    answering(
        new(ScalarArray { only: &[] }, &[SearchNeedle], 1),
        Output::Plain(ScalarKind::Boolean),
    ),
    answering(
        new(Receiver::ReferenceArray, &[ReferenceElement], 1),
        Output::Plain(ScalarKind::Boolean),
    ),
    answering(
        new(NULLABLE_SEARCH, &[SearchNeedle], 1),
        Output::Plain(ScalarKind::Boolean),
    ),
];
/// array_search_order maps explicit undefined to zero and applies ToIntegerOrInfinity
/// and relative clamping before the Int32 conversion. Even when empty, the scan
/// starts in [0, length] or [-1, length - 1] and checks its bound before reading.
const INDEX_OPERANDS: &[Operand] = &[SearchNeedle, MaybeNumber];
const REFERENCE_INDEX_OPERANDS: &[Operand] = &[ReferenceElement, MaybeNumber];

/// The same bounded search as `includes`, but with strict equality and an index result.
pub(crate) static SEARCH: &[Signature] = &[
    answering(
        new(
            ScalarArray {
                // For a present BigInt needle, array_find skips unset slots before
                // require_same_element compares canonical decimal strings. Neither
                // a numeric conversion nor a BigInt arithmetic helper is involved.
                // UdonInt uses the same guarded scan, and two present Int32
                // carriers compare via SystemInt32.op_Equality: no narrowing,
                // arithmetic, or conversion of a mixed needle is involved.
                only: &[
                    ScalarKind::Number,
                    ScalarKind::String,
                    ScalarKind::Boolean,
                    ScalarKind::BigInt,
                    ScalarKind::UdonInt,
                ],
            },
            INDEX_OPERANDS,
            1,
        ),
        NUMBER,
    ),
    answering(
        new(Receiver::ReferenceArray, REFERENCE_INDEX_OPERANDS, 1),
        NUMBER,
    ),
    answering(new(NULLABLE_SEARCH, INDEX_OPERANDS, 1), NUMBER),
];
pub(crate) static JOIN: &[Signature] = &[answering(
    new(
        ScalarArray {
            only: &[ScalarKind::String, ScalarKind::Boolean],
        },
        &[TextOperand],
        0,
    ),
    Output::Plain(ScalarKind::String),
)];
/// The receiver is the array `join`'s own lowering made, and the position is its loop's counter.
pub(crate) static JOIN_STORE: &[Signature] = &[answering(
    new(Receiver::Any, &[Number, TextOperand], 2),
    Output::Untracked,
)];
pub(crate) static JOIN_STORED: &[Signature] = &[answering(
    new(Receiver::Any, &[TextOperand], 1),
    Output::Plain(ScalarKind::String),
)];
pub(crate) static SLICE: &[Signature] = &[new(ArrayOrTypedArray, POSITIONS, 0)];
/// A copy of a present regular array takes no bounds. The backend separately proves that
/// copying it does not turn a hole into a present undefined element, then emits a whole slice.
pub(crate) static ARRAY_COPY: &[Signature] = &[new(Array, &[], 0)];
pub(crate) static SUBARRAY: &[Signature] = &[new(TypedArray, POSITIONS, 0)];
pub(crate) static SPLICE: &[Signature] = &[
    // `splice(0)` removes every element and inserts none.
    new(Array, &[Zero], 1),
    // Both positions clamp into the array before anything is copied.
    Signature {
        rest: Some(ElementType),
        ..new(Array, &[Number, Number], 2)
    },
];
pub(crate) static SET: &[Signature] = &[answering(
    new(
        TypedArray,
        &[
            ReceiverType,
            NumberOrUndefined,
            NumberOrUndefined,
            NumberOrUndefined,
        ],
        4,
    ),
    Output::Untracked,
)];

const ANY_LIST: Receiver = List { except: &[] };

const NUMBER: Output = Output::Plain(ScalarKind::Number);
const ELEMENT: Output = Output::ListElement;

pub(crate) static LIST_LENGTH: &[Signature] = &[answering(new(ANY_LIST, &[], 0), NUMBER)];
pub(crate) static LIST_POP: &[Signature] = &[answering(new(ANY_LIST, &[], 0), ELEMENT)];
pub(crate) static LIST_CLEAR: &[Signature] = &[answering(new(ANY_LIST, &[], 0), Output::Untracked)];
pub(crate) static LIST_REVERSE: &[Signature] = &[answering(new(ANY_LIST, &[], 0), Output::List)];
pub(crate) static LIST_TO_NATIVE: &[Signature] =
    &[answering(new(ANY_LIST, &[], 0), Output::NativeArrayCopy)];
pub(crate) static LIST_SORT: &[Signature] = &[answering(
    // A Number list may hold `NaN`, which `sort` refuses with a `TypeError`.
    new(
        List {
            except: &[ScalarKind::Number],
        },
        &[],
        0,
    ),
    Output::List,
)];
pub(crate) static LIST_GET: &[Signature] = &[answering(new(ANY_LIST, &[ExactInteger], 1), ELEMENT)];
pub(crate) static LIST_REMOVE_AT: &[Signature] =
    &[answering(new(ANY_LIST, &[ExactInteger], 1), ELEMENT)];
pub(crate) static LIST_RESIZE: &[Signature] = &[answering(
    new(ANY_LIST, &[ExactInteger], 1),
    Output::Untracked,
)];
pub(crate) static LIST_SET: &[Signature] = &[answering(
    new(ANY_LIST, &[ExactInteger, ListValue], 2),
    Output::Untracked,
)];
pub(crate) static LIST_INSERT: &[Signature] = LIST_SET;
pub(crate) static LIST_PUSH: &[Signature] = &[answering(new(ANY_LIST, &[ListValue], 1), NUMBER)];
pub(crate) static LIST_INDEX_OF: &[Signature] = &[answering(
    new(ANY_LIST, &[ListSearchNeedle, Bound], 1),
    NUMBER,
)];
pub(crate) static LIST_INCLUDES: &[Signature] = &[answering(
    new(ANY_LIST, &[ListSearchNeedle, Bound], 1),
    Output::Plain(ScalarKind::Boolean),
)];
pub(crate) static LIST_FILL: &[Signature] = &[answering(
    new(ANY_LIST, &[ListValue, Bound, Bound], 1),
    Output::List,
)];
pub(crate) static LIST_SLICE: &[Signature] =
    &[answering(new(ANY_LIST, &[Bound, Bound], 0), Output::List)];
pub(crate) static LIST_CONCAT: &[Signature] =
    &[answering(new(ANY_LIST, &[ListOther], 1), Output::List)];

pub(crate) static MAP_GET: &[Signature] = &[answering(
    new(KeyedMap, &[LookupKey], 1),
    Output::MapValueOrUndefined,
)];
pub(crate) static MAP_GET_PRESENT: &[Signature] =
    &[answering(new(KeyedMap, &[MapKey], 1), Output::MapValue)];
pub(crate) static MAP_HAS: &[Signature] = &[answering(
    new(KeyedMap, &[LookupKey], 1),
    Output::Plain(ScalarKind::Boolean),
)];
pub(crate) static MAP_SET: &[Signature] = &[new(KeyedMap, &[MapKey, MapStored], 2)];
pub(crate) static MAP_CLEAR: &[Signature] = &[answering(new(Map, &[], 0), Output::Undefined)];

/// The primitives of `UdonList` raise their own `RangeError` before any native access, so none of
/// them can fault natively on an operand of the kinds they take.
pub fn list(operation: ListOp) -> &'static [Signature] {
    match operation {
        ListOp::Length => LIST_LENGTH,
        ListOp::Get => LIST_GET,
        ListOp::Set => LIST_SET,
        ListOp::Push => LIST_PUSH,
        ListOp::Pop => LIST_POP,
        ListOp::Clear => LIST_CLEAR,
        // Truncate and Reserve take a length like Resize and answer nothing.
        ListOp::Truncate | ListOp::Resize | ListOp::Reserve => LIST_RESIZE,
        ListOp::Insert => LIST_INSERT,
        ListOp::RemoveAt => LIST_REMOVE_AT,
        ListOp::Reverse => LIST_REVERSE,
        ListOp::Sort => LIST_SORT,
        ListOp::ToNative => LIST_TO_NATIVE,
        ListOp::IndexOf => LIST_INDEX_OF,
        ListOp::Includes => LIST_INCLUDES,
        ListOp::Fill => LIST_FILL,
        ListOp::Slice => LIST_SLICE,
        ListOp::Concat => LIST_CONCAT,
    }
}

const STRING: Output = Output::Plain(ScalarKind::String);

/// `repeat` checks a count it cannot prove and the result length before building the result, and
/// a failed check is a language RangeError, so no string operation here has a native fault.
pub(crate) static STRING_NULLARY: &[Signature] = &[answering(new(TEXT, &[], 0), STRING)];
pub(crate) static STRING_AT: &[Signature] = &[answering(new(TEXT, &[Number], 1), STRING)];
pub(crate) static STRING_CHAR_CODE: &[Signature] = &[answering(new(TEXT, &[Number], 1), NUMBER)];
/// Both UTF-16 reads check bounds before narrowing the index or touching a native array.
pub(crate) static STRING_CODE_POINT: &[Signature] = &[answering(
    new(TEXT, &[Number], 1),
    Output::PlainOrUndefined(ScalarKind::Number),
)];
pub(crate) static STRING_RANGE: &[Signature] =
    &[answering(new(TEXT, &[Number, Number], 0), STRING)];
/// Concatenation of present strings uses the same total native String + String operation.
/// Operand evaluation remains independently checked by the protected call analysis.
pub(crate) static STRING_CONCAT: &[Signature] = &[answering(
    Signature {
        rest: Some(TextOperand),
        ..new(TEXT, &[], 0)
    },
    STRING,
)];
pub(crate) static STRING_POSITION: &[Signature] =
    &[answering(new(TEXT, &[TextOperand, Number], 1), NUMBER)];
pub(crate) static STRING_TEST: &[Signature] = &[answering(
    new(TEXT, &[TextOperand, Number], 1),
    Output::Plain(ScalarKind::Boolean),
)];
/// The pieces are cut at ordinal matches found from a start that never passes the end; the
/// limit only counts pieces.
pub(crate) static STRING_SPLIT: &[Signature] = &[answering(
    new(TEXT, &[TextOperand, Number], 1),
    Output::StringArray,
)];

/// The length is tested before the element is loaded, and an empty array answers `undefined`.
pub(crate) static SHIFT: &[Signature] = &[answering(
    new(Receiver::Shiftable, &[], 0),
    Output::ShiftedOrUndefined,
)];

pub(crate) static MATH_UNARY: &[Signature] =
    &[answering(new(Receiver::None, &[Numeric], 1), NUMBER)];
/// Round and sign retain signed zero using Double comparisons and arithmetic. Clz32 guards
/// non-finite values and reduces the finite input modulo 2^32 before counting.
/// The operations are total for a present Number; operand evaluation is checked separately.
pub(crate) static MATH_PRESENT_UNARY: &[Signature] =
    &[answering(new(Receiver::None, &[Number], 1), NUMBER)];
/// Imul's two present Numbers are truncated and reduced modulo 2^32, with non-finite
/// inputs becoming zero. The signed conversion is bounded before the wrapping Int32
/// multiplication; operand evaluation is checked separately.
pub(crate) static MATH_IMUL: &[Signature] =
    &[answering(new(Receiver::None, &[Number, Number], 2), NUMBER)];
/// The lowering orders NaN and the signed zeros by comparisons and one division of doubles, none
/// of which faults; a longer list is folded into two-argument calls.
pub(crate) static MATH_EXTREMUM: &[Signature] = &[answering(
    new(Receiver::None, &[Numeric, Numeric], 1),
    NUMBER,
)];
/// The lowering tests a Number with `x - x`, a truncation and an absolute value, all total on
/// doubles; any other payload is `false` or refused.
pub(crate) static NUMBER_PREDICATE: &[Signature] = &[answering(
    new(Receiver::None, &[Numeric], 1),
    Output::Plain(ScalarKind::Boolean),
)];
/// The lowering reduces any number, `NaN` and the infinities included, to a unit from 0 to 65535
/// before `Convert.ToChar`, and joins the units of any number of codes.
pub(crate) static FROM_CHAR_CODE: &[Signature] = &[answering(
    Signature {
        rest: Some(Numeric),
        ..new(Receiver::None, &[], 0)
    },
    STRING,
)];
pub(crate) static CONCAT: &[Signature] = &[answering(
    Signature {
        rest: Some(ConcatPart),
        ..new(ScalarArray { only: &[] }, &[], 0)
    },
    Output::ScalarArrayOfReceiver,
)];
/// `push` and `unshift` extend the backing arrays before storing their operands; with no
/// operands both only read the logical length of any present array. A nonempty call stores the
/// operands into elements of the receiver's kind, so the receiver and every operand must be
/// one of the existing insertion contracts.
pub(crate) static INSERTION: &[Signature] = &[
    answering(new(Array, &[], 0), NUMBER),
    answering(
        Signature {
            rest: Some(ScalarElement),
            ..new(ScalarArray { only: &[] }, &[], 0)
        },
        NUMBER,
    ),
    answering(
        Signature {
            rest: Some(NullableScalar),
            ..new(Receiver::NullableScalarArray { only: &[] }, &[], 0)
        },
        NUMBER,
    ),
    answering(
        Signature {
            rest: Some(ReferenceElement),
            ..new(Receiver::ReferenceArray, &[], 0)
        },
        NUMBER,
    ),
];

/// The carriers a bigint-typed converter parameter accepts.
const BIGINT_CARRIERS: &[ScalarKind] = &[
    ScalarKind::BigInt,
    ScalarKind::UdonInt,
    ScalarKind::UdonLong,
    ScalarKind::UdonUInt,
    ScalarKind::UdonULong,
];
/// The carriers a number-typed converter parameter accepts; the backend widens them to a double.
const NUMBER_CARRIERS: &[ScalarKind] =
    &[ScalarKind::Number, ScalarKind::Single, ScalarKind::UdonByte];
/// `toUdonUInt` takes a number or a bigint.
const UINT_INPUTS: &[ScalarKind] = &[
    ScalarKind::Number,
    ScalarKind::Single,
    ScalarKind::UdonByte,
    ScalarKind::BigInt,
    ScalarKind::UdonInt,
    ScalarKind::UdonLong,
    ScalarKind::UdonUInt,
    ScalarKind::UdonULong,
];

macro_rules! converter {
    ($kinds:expr, $output:expr) => {
        answering(new(Receiver::None, &[OneOf($kinds)], 1), $output)
    };
}

/// A number is converted only where the backend has proven it integral and in range, as it
/// refuses the program otherwise, so no input here reaches a native fault.
pub(crate) static BIGINT: &[Signature] = &[converter!(
    &[
        ScalarKind::Number,
        ScalarKind::Boolean,
        ScalarKind::BigInt,
        ScalarKind::UdonInt,
        ScalarKind::UdonLong,
    ],
    Output::BigIntRepresentation
)];
/// A non-finite number throws the stub's `Error` and a finite one is clamped before the host
/// conversion, so no input reaches a native fault.
pub(crate) static NUMBER_TO_LONG: &[Signature] = &[converter!(
    &[ScalarKind::Number],
    Output::Plain(ScalarKind::UdonLong)
)];
pub(crate) static NUMBER_TO_ULONG: &[Signature] = &[converter!(
    &[ScalarKind::Number],
    Output::Plain(ScalarKind::UdonULong)
)];
/// The text is parsed only after the emitter has proved it inside Int32.
pub(crate) static BIGINT_AS_INT: &[Signature] = &[converter!(
    &[ScalarKind::BigInt, ScalarKind::UdonInt],
    Output::Plain(ScalarKind::UdonInt)
)];
pub(crate) static MIN_INT64: &[Signature] = &[answering(
    new(
        Receiver::None,
        &[
            OneOf(&[ScalarKind::UdonLong]),
            OneOf(&[ScalarKind::UdonLong]),
        ],
        2,
    ),
    Output::Plain(ScalarKind::UdonLong),
)];
/// Bounds to test on the evaluated input, before a native checked conversion.
/// A failing test raises a guest OverflowException. The native call only sees
/// values in the intersection of the input and output domains.
pub enum IntegerGuard {
    Signed { min: i64, max: i64 },
    Unsigned { max: u64 },
}

pub struct CheckedNarrowing {
    pub guard: IntegerGuard,
    pub(crate) faults: &'static [Signature],
}

/// Keep the exact operand contract, throwing effect and lowering in agreement.
/// In particular, an available conversion ABI alone cannot authorize a call.
pub fn checked_narrowing(call: typeudon_hir::ConvertCall) -> Option<CheckedNarrowing> {
    use ScalarKind::{UdonInt, UdonLong, UdonULong};
    Some(match (call.input, call.output) {
        (UdonLong, UdonInt) => CheckedNarrowing {
            guard: IntegerGuard::Signed {
                min: i64::from(i32::MIN),
                max: i64::from(i32::MAX),
            },
            faults: const { &[converter!(&[UdonLong], Output::Plain(UdonInt))] },
        },
        (UdonULong, UdonInt) => CheckedNarrowing {
            guard: IntegerGuard::Unsigned {
                max: i32::MAX as u64,
            },
            faults: const { &[converter!(&[UdonULong], Output::Plain(UdonInt))] },
        },
        (UdonULong, UdonLong) => CheckedNarrowing {
            guard: IntegerGuard::Unsigned {
                max: i64::MAX as u64,
            },
            faults: const { &[converter!(&[UdonULong], Output::Plain(UdonLong))] },
        },
        _ => return None,
    })
}

/// The selected Double-to-Int32 conversion rounds to even and may overflow.
/// The actual operand must be proved finite, integral and within Int32.
pub(crate) static CONVERT_NUMBER_TO_INT: &[Signature] = &[answering(
    new(Receiver::None, &[Operand::NumberInInt32], 1),
    Output::Plain(ScalarKind::UdonInt),
)];
pub(crate) static TO_INT: &[Signature] = &[converter!(
    &[
        ScalarKind::Number,
        ScalarKind::UdonInt,
        ScalarKind::BigInt,
        ScalarKind::UdonLong,
    ],
    Output::Plain(ScalarKind::UdonInt)
)];
/// NaN and the infinities give zero and a finite number is clamped, so no input reaches a native
/// fault.
pub(crate) static TRUNC_TO_INT: &[Signature] = &[converter!(
    &[ScalarKind::Number],
    Output::Plain(ScalarKind::UdonInt)
)];
pub(crate) static TO_FLOAT: &[Signature] = &[converter!(
    &[ScalarKind::Number, ScalarKind::Single],
    Output::Plain(ScalarKind::Single)
)];
pub(crate) static TO_DOUBLE: &[Signature] = &[converter!(NUMBER_CARRIERS, NUMBER)];
pub(crate) static TO_BYTE: &[Signature] = &[converter!(
    NUMBER_CARRIERS,
    Output::Plain(ScalarKind::UdonByte)
)];
pub(crate) static TO_UINT: &[Signature] =
    &[converter!(UINT_INPUTS, Output::Plain(ScalarKind::UdonUInt))];
pub(crate) static TO_LONG: &[Signature] = &[converter!(
    BIGINT_CARRIERS,
    Output::Plain(ScalarKind::UdonLong)
)];
pub(crate) static TO_ULONG: &[Signature] = &[converter!(
    BIGINT_CARRIERS,
    Output::Plain(ScalarKind::UdonULong)
)];

/// The lookup tests the count before it reads the key list, and an empty map answers `undefined`.
pub(crate) static MAP_FIRST_KEY: &[Signature] = &[answering(
    new(Receiver::MapOfScalarKeys, &[], 0),
    Output::HostMapFirstKey,
)];
/// The lowering reads the key list and, for the values, the table, so a null map is the only
/// fault.
pub(crate) static MAP_ITEMS: &[Signature] = &[answering(new(Map, &[], 0), Output::HostMapItems)];
pub(crate) static DEBUG_LOG: &[Signature] = &[answering(
    new(Receiver::Any, &[Primitive], 1),
    Output::Untracked,
)];
pub(crate) static PROMISE: &[Signature] = &[answering(
    Signature {
        rest: Some(AnyOperand),
        ..new(Receiver::Any, &[], 0)
    },
    Output::Untracked,
)];

/// The compiler-owned packet projection issued only for a proved Error payload.
pub(crate) static OWNED_ERROR_PROJECTION: &[Signature] = &[answering(
    new(Receiver::Builtin(BuiltinKind::ReasonPacket), &[], 0),
    Output::Builtin(BuiltinKind::Error),
)];

/// A checked lexical packet projection reads its actual object cell.
pub(crate) static OWNED_OBJECT_PROJECTION: &[Signature] =
    &[answering(new(Receiver::Any, &[], 0), Output::CaughtObject)];

/// A verified internal cell discriminator is an actual Boolean.
pub(crate) static OWNED_BOOLEAN_READ: &[Signature] = &[answering(
    new(Receiver::Any, &[], 0),
    Output::Plain(ScalarKind::Boolean),
)];
pub(crate) static OWNED_TEXT_READ: &[Signature] = &[answering(
    new(Receiver::Any, &[], 0),
    Output::Plain(ScalarKind::String),
)];

/// The length is read from each backing array, so any present array reverses in place.
pub(crate) static REVERSE: &[Signature] = &[new(Array, &[], 0)];
/// The receiver is the result of a `map` and the operand its source. Both are read, and the
/// receiver grows as `push` grows it.
pub(crate) static PUSH_HOLE: &[Signature] = &[answering(
    new(Array, &[Operand::PresentArray], 1),
    Output::Untracked,
)];
/// A proof the backend makes while compiling: nothing is emitted.
pub(crate) static REQUIRE: &[Signature] =
    &[answering(new(Receiver::Any, &[], 0), Output::Untracked)];
/// No signature: a `try` body may not contain the operation unless `analysis::exceptions` has a
/// rule of its own for it.
pub(crate) static UNDECLARED: &[Signature] = &[];
