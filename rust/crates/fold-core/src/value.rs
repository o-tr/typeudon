//! Values held in heap slots and array elements.
//!
//! A slot's .NET type lives beside the value (`heap::TypeDescriptor`), so one Rust
//! variant can stand for several .NET types of the same representation: `U16` holds
//! both `System.Char` and `System.UInt16`.

use crate::containers::Array;
use crate::ustr::UStr;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    U8(u8),
    I8(i8),
    I16(i16),
    U16(u16),
    I32(i32),
    U32(u32),
    I64(i64),
    U64(u64),
    F32(f32),
    F64(f64),
    String(UStr),
    Array(Array),
    Vector2(Vector2),
    Vector3(Vector3),
    Vector4(Vector4),
    Quaternion(Quaternion),
    Color(Color),
    Bounds(Bounds),
    DateTimeOffset(DateTimeOffset),
    DateTime(DateTime),
    /// `CultureInfo.InvariantCulture`, the only culture the host models.
    CultureInfo,
}

impl Value {
    pub fn string(text: &str) -> Self {
        Self::String(text.into())
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Vector2 {
    pub x: f32,
    pub y: f32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Vector3 {
    pub x: f32,
    pub y: f32,
    pub z: f32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Vector4 {
    pub x: f32,
    pub y: f32,
    pub z: f32,
    pub w: f32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Quaternion {
    pub x: f32,
    pub y: f32,
    pub z: f32,
    pub w: f32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Color {
    pub r: f32,
    pub g: f32,
    pub b: f32,
    pub a: f32,
}

/// `UnityEngine.Bounds` as its public members describe it: a center and half the size.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Bounds {
    pub center: Vector3,
    pub extents: Vector3,
}

/// `System.DateTime` of kind UTC: 100 ns ticks since 0001-01-01T00:00:00.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct DateTime {
    pub ticks: i64,
}

/// `System.DateTimeOffset`: a UTC instant in 100 ns ticks and the offset from UTC.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct DateTimeOffset {
    pub utc_ticks: i64,
    pub offset_ticks: i64,
}
