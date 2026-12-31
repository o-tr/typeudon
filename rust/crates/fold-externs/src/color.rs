//! `UnityEngine.Color`: components `(r, g, b, a)`. Named colors are the values printed on the
//! reference page; `yellow` is never folded because its page rounds them, so it is read at run time. Members whose behavior the pages do not state (the HDR overload
//! of `HSVToRGB`, constructors with an omitted alpha, equality operators) are never folded.

use crate::mathf::ops as scalar;
use crate::vector::ops as vector;
use crate::{Operands, Row, Value};

fn lanes(c: [f32; 4]) -> Option<Value> {
    c.iter().all(|x| x.is_finite()).then_some(Value::Color(c))
}

fn lane(a: &[Value], i: usize) -> Option<Value> {
    match a {
        [Value::Color(c)] => c[i].is_finite().then_some(Value::F32(c[i])),
        _ => None,
    }
}

fn component_wise(a: [f32; 4], b: [f32; 4], op: fn(f32, f32) -> f32) -> Option<Value> {
    lanes([
        op(a[0], b[0]),
        op(a[1], b[1]),
        op(a[2], b[2]),
        op(a[3], b[3]),
    ])
}

/// `HSVToRGB` for `h`, `s`, `v` in [0, 1]: sector `floor(6h) mod 6` of the hexcone, so `h = 1`
/// is `h = 0`; the result is opaque. Inside that domain no output clamp can matter.
fn hsv_to_rgb(h: f32, s: f32, v: f32) -> Option<Value> {
    let unit = |x: f32| (0.0..=1.0).contains(&x);
    if !(unit(h) && unit(s) && unit(v)) {
        return None;
    }
    let (h, s, v) = (f64::from(h), f64::from(s), f64::from(v));
    let scaled = h * 6.0;
    let sector = scaled.floor();
    let f = scaled - sector;
    let p = v * (1.0 - s);
    let q = v * (1.0 - s * f);
    let t = v * (1.0 - s * (1.0 - f));
    let (r, g, b) = match (sector as i64).rem_euclid(6) {
        0 => (v, t, p),
        1 => (q, v, p),
        2 => (p, v, t),
        3 => (p, q, v),
        4 => (t, p, v),
        _ => (v, p, q),
    };
    lanes([r as f32, g as f32, b as f32, 1.0])
}

macro_rules! row {
    ($operands:ident, $sig:expr, $fold:expr) => {
        Row {
            signature: concat!("UnityEngineColor.__", $sig),
            purity: typeudon_fold_vm::Purity::Pure,
            fold: $fold,
            operands: Operands::$operands,
        }
    };
}

macro_rules! named {
    ($name:literal, $c:expr) => {
        row!(
            Listed,
            concat!("get_", $name, "__UnityEngineColor"),
            Some(|_| Some(Value::Color($c)))
        )
    };
}

pub static ROWS: &[Row] = &[
    row!(
        ReceiverAndListed,
        "Equals__SystemObject__SystemBoolean",
        None
    ),
    row!(
        Listed,
        "ctor__SystemSingle_SystemSingle_SystemSingle_SystemSingle__UnityEngineColor",
        Some(|a| match a {
            [Value::F32(r), Value::F32(g), Value::F32(b), Value::F32(al)] =>
                lanes([*r, *g, *b, *al]),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "get_r__SystemSingle",
        Some(|a| lane(a, 0))
    ),
    row!(
        ReceiverAndListed,
        "get_g__SystemSingle",
        Some(|a| lane(a, 1))
    ),
    row!(
        ReceiverAndListed,
        "get_b__SystemSingle",
        Some(|a| lane(a, 2))
    ),
    row!(
        ReceiverAndListed,
        "get_a__SystemSingle",
        Some(|a| lane(a, 3))
    ),
    named!("white", [1.0, 1.0, 1.0, 1.0]),
    named!("black", [0.0, 0.0, 0.0, 1.0]),
    named!("red", [1.0, 0.0, 0.0, 1.0]),
    named!("green", [0.0, 1.0, 0.0, 1.0]),
    named!("blue", [0.0, 0.0, 1.0, 1.0]),
    named!("cyan", [0.0, 1.0, 1.0, 1.0]),
    named!("magenta", [1.0, 0.0, 1.0, 1.0]),
    row!(Listed, "get_yellow__UnityEngineColor", None),
    named!("gray", [0.5, 0.5, 0.5, 1.0]),
    named!("grey", [0.5, 0.5, 0.5, 1.0]),
    named!("clear", [0.0, 0.0, 0.0, 0.0]),
    row!(
        Listed,
        "op_Addition__UnityEngineColor_UnityEngineColor__UnityEngineColor",
        Some(|a| match a {
            [Value::Color(x), Value::Color(y)] => component_wise(*x, *y, |p, q| p + q),
            _ => None,
        })
    ),
    row!(
        Listed,
        "op_Subtraction__UnityEngineColor_UnityEngineColor__UnityEngineColor",
        Some(|a| match a {
            [Value::Color(x), Value::Color(y)] => component_wise(*x, *y, |p, q| p - q),
            _ => None,
        })
    ),
    row!(
        Listed,
        "op_Multiply__UnityEngineColor_UnityEngineColor__UnityEngineColor",
        Some(|a| match a {
            [Value::Color(x), Value::Color(y)] => component_wise(*x, *y, |p, q| p * q),
            _ => None,
        })
    ),
    row!(
        Listed,
        "op_Multiply__UnityEngineColor_SystemSingle__UnityEngineColor",
        Some(|a| match a {
            [Value::Color(x), Value::F32(s)] => vector::mul(*x, *s).and_then(lanes),
            _ => None,
        })
    ),
    row!(
        Listed,
        "op_Multiply__SystemSingle_UnityEngineColor__UnityEngineColor",
        Some(|a| match a {
            [Value::F32(s), Value::Color(x)] => vector::mul(*x, *s).and_then(lanes),
            _ => None,
        })
    ),
    row!(
        Listed,
        "op_Division__UnityEngineColor_SystemSingle__UnityEngineColor",
        Some(|a| match a {
            [Value::Color(x), Value::F32(s)] => vector::div(*x, *s).and_then(lanes),
            _ => None,
        })
    ),
    row!(
        Listed,
        "Lerp__UnityEngineColor_UnityEngineColor_SystemSingle__UnityEngineColor",
        Some(|a| match a {
            [Value::Color(x), Value::Color(y), Value::F32(t)] =>
                vector::lerp(*x, *y, *t).and_then(lanes),
            _ => None,
        })
    ),
    row!(
        Listed,
        "LerpUnclamped__UnityEngineColor_UnityEngineColor_SystemSingle__UnityEngineColor",
        Some(|a| match a {
            [Value::Color(x), Value::Color(y), Value::F32(t)] =>
                vector::lerp_unclamped(*x, *y, *t).and_then(lanes),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "get_maxColorComponent__SystemSingle",
        Some(|a| match a {
            [Value::Color(c)] => scalar::max_f(c[0], c[1])
                .and_then(|m| scalar::max_f(m, c[2]))
                .map(Value::F32),
            _ => None,
        })
    ),
    row!(
        Listed,
        "HSVToRGB__SystemSingle_SystemSingle_SystemSingle__UnityEngineColor",
        Some(|a| match a {
            [Value::F32(h), Value::F32(s), Value::F32(v)] => hsv_to_rgb(*h, *s, *v),
            _ => None,
        })
    ),
    row!(ReceiverAndListed, "get_gamma__UnityEngineColor", None),
    row!(ReceiverAndListed, "get_linear__UnityEngineColor", None),
    row!(
        ReceiverAndListed,
        "Equals__UnityEngineColor__SystemBoolean",
        Some(|a| match a {
            [Value::Color(x), Value::Color(y)] if x.iter().chain(y).all(|c| c.is_finite()) =>
                Some(Value::Bool(x == y)),
            _ => None,
        })
    ),
    // Never folded.
    row!(
        Listed,
        "ctor__SystemSingle_SystemSingle_SystemSingle__UnityEngineColor",
        None
    ),
    row!(
        Listed,
        "HSVToRGB__SystemSingle_SystemSingle_SystemSingle_SystemBoolean__UnityEngineColor",
        None
    ),
    row!(ReceiverAndListed, "get_grayscale__SystemSingle", None),
    row!(
        Listed,
        "op_Equality__UnityEngineColor_UnityEngineColor__SystemBoolean",
        None
    ),
    row!(
        Listed,
        "op_Inequality__UnityEngineColor_UnityEngineColor__SystemBoolean",
        None
    ),
];
