//! What compile-time folding knows about each Udon value type: one row per type. A type with no
//! row is a reference or a type folding does not know, and every question answers no for it.
use crate::ustr::UStr;
use crate::value::{Color, Quaternion, Value, Vector2, Vector3, Vector4};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// A .NET primitive.
    Primitive,
    Text,
    /// A platform enum, held as its Int32.
    Enum,
    Struct,
}

/// The header spelling of a value. A string stays borrowed until the caller has room to spell it.
pub enum Spelled<'a> {
    Scalar(String),
    Utf16(&'a UStr),
}

type Read = fn(&str) -> Result<Value, String>;
type Write = for<'a> fn(&'a Value) -> Option<Spelled<'a>>;

pub struct UdonType {
    /// The name a header heap entry declares, such as `SystemInt32`.
    pub udon: &'static str,
    /// The .NET name, such as `System.Int32`.
    pub core: &'static str,
    pub class: Class,
    pub zero: fn() -> Value,
    /// Whether a declaration of this type can start from the value.
    pub holds: fn(&Value) -> bool,
    /// The value of a header initializer; `None` where folding cannot read one.
    pub read: Option<Read>,
    /// The header initializer of a value; `None` where the header has no form for it.
    pub write: Option<Write>,
    /// Whether no other slot can change the value a slot of this type holds, so that a run may
    /// take it as fixed. It says nothing about an extern given that slot: a struct's own method
    /// changes the slot in place (see [`operand_is_fixed`]).
    pub replaced_whole: bool,
    /// An integer that an equality extern compares exactly, so a fold may be keyed on it. An enum
    /// value looks like one, and no other type does.
    pub exact_integer: bool,
    /// The .NET name of an array of this type, where a header may start one as a constant the
    /// program copies from.
    pub constant_array: Option<&'static str>,
    /// Whether the initializer text spells the zero of the type.
    pub spells_zero: fn(&str) -> bool,
}

impl UdonType {
    pub fn named(udon: &str) -> Option<&'static Self> {
        TYPES.iter().find(|row| row.udon == udon)
    }

    pub fn of_core(core: &str) -> Option<&'static Self> {
        TYPES.iter().find(|row| row.core == core)
    }

    /// The type of a value that says it by itself. A null says none, and a value two types share
    /// answers with the plain one: `UInt16` before `Char`, `Int32` before an enum.
    pub fn of(value: &Value) -> Option<&'static Self> {
        if matches!(value, Value::Null) {
            return None;
        }
        TYPES.iter().find(|row| (row.holds)(value))
    }
}

/// The type of a primitive or string whose value goes into a header and reads back from it.
pub fn round_tripping_scalar(value: &Value) -> Option<&'static UdonType> {
    UdonType::of(value).filter(|row| {
        row.read.is_some()
            && row.write.is_some()
            && matches!(row.class, Class::Primitive | Class::Text)
    })
}

/// Whether an extern given a slot that holds `value` cannot change what the slot holds: the value
/// is a primitive or an immutable string.
pub fn operand_is_fixed(value: &Value) -> bool {
    UdonType::of(value).is_some_and(|row| matches!(row.class, Class::Primitive | Class::Text))
}

/// Everything a value of fixed size is made of, bit for bit, behind a tag of its variant, so that
/// `0.0` and `-0.0` differ. `None` for a value that holds or shares something else.
pub fn state_bits(value: &Value) -> Option<(u8, [u32; 6])> {
    let wide = |tag, parts: &[f32]| {
        let mut bits = [0; 6];
        for (bit, part) in bits.iter_mut().zip(parts) {
            *bit = part.to_bits();
        }
        (tag, bits)
    };
    let long = |tag, value: u64| (tag, [value as u32, (value >> 32) as u32, 0, 0, 0, 0]);
    Some(match value {
        Value::Null => long(0, 0),
        Value::Bool(v) => long(1, u64::from(*v)),
        Value::U8(v) => long(2, u64::from(*v)),
        Value::I8(v) => long(3, *v as u64),
        Value::I16(v) => long(4, *v as u64),
        Value::U16(v) => long(5, u64::from(*v)),
        Value::I32(v) => long(6, *v as u64),
        Value::U32(v) => long(7, u64::from(*v)),
        Value::I64(v) => long(8, *v as u64),
        Value::U64(v) => long(9, *v),
        Value::F32(v) => long(10, u64::from(v.to_bits())),
        Value::F64(v) => long(11, v.to_bits()),
        Value::Vector2(v) => wide(12, &[v.x, v.y]),
        Value::Vector3(v) => wide(13, &[v.x, v.y, v.z]),
        Value::Vector4(v) => wide(14, &[v.x, v.y, v.z, v.w]),
        Value::Quaternion(v) => wide(15, &[v.x, v.y, v.z, v.w]),
        Value::Color(v) => wide(16, &[v.r, v.g, v.b, v.a]),
        Value::Bounds(v) => wide(
            17,
            &[
                v.center.x,
                v.center.y,
                v.center.z,
                v.extents.x,
                v.extents.y,
                v.extents.z,
            ],
        ),
        _ => return None,
    })
}

/// A 32-bit float lane written as eight hexadecimal digits of its bits.
fn lane(text: &str) -> Result<u32, String> {
    if text.len() != 8 {
        return Err("invalid float bits".into());
    }
    u32::from_str_radix(text, 16).map_err(|_| "invalid float bits".into())
}

/// `N` comma-separated float lanes.
fn lanes<const N: usize>(text: &str) -> Result<[f32; N], String> {
    let parts: Vec<&str> = text.split(',').collect();
    if parts.len() != N {
        return Err("invalid vector lanes".into());
    }
    let mut out = [0.0; N];
    for (slot, part) in out.iter_mut().zip(parts) {
        *slot = f32::from_bits(lane(part)?);
    }
    Ok(out)
}

fn bits(lanes: &[f32]) -> String {
    lanes
        .iter()
        .map(|lane| format!("{:08x}", lane.to_bits()))
        .collect::<Vec<_>>()
        .join(",")
}

fn integer<T: std::str::FromStr>(text: &str, error: &str) -> Result<T, String> {
    text.parse().map_err(|_| error.to_owned())
}

fn zero_integer(text: &str) -> bool {
    text.parse::<i128>() == Ok(0)
}

fn zero_bits(text: &str) -> bool {
    u64::from_str_radix(text, 16) == Ok(0)
}

fn never(_: &str) -> bool {
    false
}

/// The spelling of the values of one variant.
macro_rules! write {
    ($pattern:pat => $text:expr) => {
        Some(|value| match value {
            $pattern => Some(Spelled::Scalar($text)),
            _ => None,
        })
    };
}

/// A type the header neither starts nor spells.
const fn unspelled(
    udon: &'static str,
    core: &'static str,
    zero: fn() -> Value,
    holds: fn(&Value) -> bool,
) -> UdonType {
    UdonType {
        udon,
        core,
        class: Class::Primitive,
        zero,
        holds,
        read: None,
        write: None,
        replaced_whole: true,
        exact_integer: false,
        constant_array: None,
        spells_zero: never,
    }
}

/// A struct of float lanes.
const fn lanes_type(
    udon: &'static str,
    core: &'static str,
    zero: fn() -> Value,
    holds: fn(&Value) -> bool,
    read: Read,
    write: Write,
) -> UdonType {
    UdonType {
        udon,
        core,
        class: Class::Struct,
        zero,
        holds,
        read: Some(read),
        write: Some(write),
        replaced_whole: true,
        exact_integer: false,
        constant_array: None,
        spells_zero: never,
    }
}

pub static TYPES: &[UdonType] = &[
    UdonType {
        udon: "SystemBoolean",
        core: "System.Boolean",
        class: Class::Primitive,
        zero: || Value::Bool(false),
        holds: |value| matches!(value, Value::Bool(_)),
        read: Some(|text| match text {
            "true" => Ok(Value::Bool(true)),
            "false" => Ok(Value::Bool(false)),
            _ => Err("invalid boolean".into()),
        }),
        write: write!(Value::Bool(v) => v.to_string()),
        replaced_whole: true,
        exact_integer: false,
        constant_array: Some("System.Boolean[]"),
        spells_zero: |text| text.parse::<bool>() == Ok(false),
    },
    UdonType {
        udon: "SystemByte",
        core: "System.Byte",
        class: Class::Primitive,
        zero: || Value::U8(0),
        holds: |value| matches!(value, Value::U8(_)),
        read: None,
        write: write!(Value::U8(v) => v.to_string()),
        replaced_whole: true,
        exact_integer: false,
        constant_array: None,
        spells_zero: zero_integer,
    },
    unspelled(
        "SystemSByte",
        "System.SByte",
        || Value::I8(0),
        |value| matches!(value, Value::I8(_)),
    ),
    unspelled(
        "SystemInt16",
        "System.Int16",
        || Value::I16(0),
        |value| matches!(value, Value::I16(_)),
    ),
    unspelled(
        "SystemUInt16",
        "System.UInt16",
        || Value::U16(0),
        |value| matches!(value, Value::U16(_)),
    ),
    unspelled(
        "SystemChar",
        "System.Char",
        || Value::U16(0),
        |value| matches!(value, Value::U16(_)),
    ),
    UdonType {
        udon: "SystemInt32",
        core: "System.Int32",
        class: Class::Primitive,
        zero: || Value::I32(0),
        holds: |value| matches!(value, Value::I32(_)),
        read: Some(|text| integer(text, "invalid integer").map(Value::I32)),
        write: write!(Value::I32(v) => v.to_string()),
        replaced_whole: true,
        exact_integer: true,
        constant_array: Some("System.Int32[]"),
        spells_zero: zero_integer,
    },
    UdonType {
        udon: "SystemUInt32",
        core: "System.UInt32",
        class: Class::Primitive,
        zero: || Value::U32(0),
        holds: |value| matches!(value, Value::U32(_)),
        read: Some(|text| integer(text, "invalid unsigned integer").map(Value::U32)),
        write: write!(Value::U32(v) => v.to_string()),
        replaced_whole: true,
        exact_integer: true,
        constant_array: None,
        spells_zero: zero_integer,
    },
    UdonType {
        udon: "SystemInt64",
        core: "System.Int64",
        class: Class::Primitive,
        zero: || Value::I64(0),
        holds: |value| matches!(value, Value::I64(_)),
        read: Some(|text| integer(text, "invalid integer").map(Value::I64)),
        write: write!(Value::I64(v) => v.to_string()),
        replaced_whole: true,
        exact_integer: true,
        constant_array: None,
        spells_zero: zero_integer,
    },
    UdonType {
        udon: "SystemUInt64",
        core: "System.UInt64",
        class: Class::Primitive,
        zero: || Value::U64(0),
        holds: |value| matches!(value, Value::U64(_)),
        read: Some(|text| integer(text, "invalid unsigned integer").map(Value::U64)),
        write: write!(Value::U64(v) => v.to_string()),
        replaced_whole: true,
        exact_integer: true,
        constant_array: None,
        spells_zero: zero_integer,
    },
    UdonType {
        udon: "SystemSingle",
        core: "System.Single",
        class: Class::Primitive,
        zero: || Value::F32(0.0),
        holds: |value| matches!(value, Value::F32(_)),
        read: Some(|text| lane(text).map(|bits| Value::F32(f32::from_bits(bits)))),
        write: write!(Value::F32(v) => bits(&[*v])),
        replaced_whole: true,
        exact_integer: false,
        constant_array: None,
        spells_zero: zero_bits,
    },
    UdonType {
        udon: "SystemDouble",
        core: "System.Double",
        class: Class::Primitive,
        zero: || Value::F64(0.0),
        holds: |value| matches!(value, Value::F64(_)),
        read: Some(|text| {
            if text.len() != 16 {
                return Err("unsupported initializer type: SystemDouble".into());
            }
            u64::from_str_radix(text, 16)
                .map(|bits| Value::F64(f64::from_bits(bits)))
                .map_err(|_| "invalid double bits".into())
        }),
        write: write!(Value::F64(v) => format!("{:016x}", v.to_bits())),
        replaced_whole: true,
        exact_integer: false,
        constant_array: Some("System.Double[]"),
        spells_zero: zero_bits,
    },
    UdonType {
        udon: "SystemString",
        core: "System.String",
        class: Class::Text,
        zero: || Value::Null,
        holds: |value| matches!(value, Value::String(_) | Value::Null),
        read: Some(|text| Ok(Value::String(text.into()))),
        write: Some(|value| match value {
            Value::String(text) => Some(Spelled::Utf16(text)),
            _ => None,
        }),
        replaced_whole: true,
        exact_integer: false,
        constant_array: None,
        spells_zero: never,
    },
    UdonType {
        udon: "SystemStringComparison",
        core: "System.StringComparison",
        class: Class::Enum,
        zero: || Value::I32(0),
        holds: |value| matches!(value, Value::I32(_)),
        read: Some(|text| integer(text, "invalid enum value").map(Value::I32)),
        write: write!(Value::I32(v) => v.to_string()),
        replaced_whole: false,
        exact_integer: false,
        constant_array: None,
        spells_zero: never,
    },
    lanes_type(
        "UnityEngineVector2",
        "UnityEngine.Vector2",
        || Value::Vector2(Default::default()),
        |value| matches!(value, Value::Vector2(_)),
        |text| lanes::<2>(text).map(|[x, y]| Value::Vector2(Vector2 { x, y })),
        |value| match value {
            Value::Vector2(v) => Some(Spelled::Scalar(bits(&[v.x, v.y]))),
            _ => None,
        },
    ),
    lanes_type(
        "UnityEngineVector3",
        "UnityEngine.Vector3",
        || Value::Vector3(Default::default()),
        |value| matches!(value, Value::Vector3(_)),
        |text| lanes::<3>(text).map(|[x, y, z]| Value::Vector3(Vector3 { x, y, z })),
        |value| match value {
            Value::Vector3(v) => Some(Spelled::Scalar(bits(&[v.x, v.y, v.z]))),
            _ => None,
        },
    ),
    lanes_type(
        "UnityEngineVector4",
        "UnityEngine.Vector4",
        || Value::Vector4(Default::default()),
        |value| matches!(value, Value::Vector4(_)),
        |text| lanes::<4>(text).map(|[x, y, z, w]| Value::Vector4(Vector4 { x, y, z, w })),
        |value| match value {
            Value::Vector4(v) => Some(Spelled::Scalar(bits(&[v.x, v.y, v.z, v.w]))),
            _ => None,
        },
    ),
    lanes_type(
        "UnityEngineQuaternion",
        "UnityEngine.Quaternion",
        || Value::Quaternion(Default::default()),
        |value| matches!(value, Value::Quaternion(_)),
        |text| lanes::<4>(text).map(|[x, y, z, w]| Value::Quaternion(Quaternion { x, y, z, w })),
        |value| match value {
            Value::Quaternion(v) => Some(Spelled::Scalar(bits(&[v.x, v.y, v.z, v.w]))),
            _ => None,
        },
    ),
    lanes_type(
        "UnityEngineColor",
        "UnityEngine.Color",
        || Value::Color(Default::default()),
        |value| matches!(value, Value::Color(_)),
        |text| lanes::<4>(text).map(|[r, g, b, a]| Value::Color(Color { r, g, b, a })),
        |value| match value {
            Value::Color(v) => Some(Spelled::Scalar(bits(&[v.r, v.g, v.b, v.a]))),
            _ => None,
        },
    ),
    UdonType {
        udon: "UnityEngineBounds",
        core: "UnityEngine.Bounds",
        class: Class::Struct,
        zero: || Value::Bounds(Default::default()),
        holds: |value| matches!(value, Value::Bounds(_)),
        read: None,
        write: None,
        replaced_whole: false,
        exact_integer: false,
        constant_array: None,
        spells_zero: never,
    },
];
