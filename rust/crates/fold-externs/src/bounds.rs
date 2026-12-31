//! `UnityEngine.Bounds`, `(center, size)` with `extents = size / 2`, `min = center - extents`,
//! `max = center + extents` in binary32. A negative or NaN size component (inverted extents) is
//! outside every row's domain; equality is never folded.

use crate::mathf::ops::all_finite;
use crate::mathf::ops::within_2_ulp;
use crate::{Operands, Row, Value};

type V3 = [f32; 3];

fn valid_size(v: V3) -> Option<V3> {
    (v.iter().all(|c| c.is_finite() && *c >= 0.0)).then_some(v)
}

fn finite3(v: V3) -> Option<V3> {
    v.iter().all(|c| c.is_finite()).then_some(v)
}

/// `(min, max)` of a box with finite center and non-negative finite size.
fn corners(center: V3, size: V3) -> Option<(V3, V3)> {
    if !all_finite(&center) || !all_finite(&size) || size.iter().any(|c| *c < 0.0) {
        return None;
    }
    let extents = size.map(|c| c * 0.5);
    let min = finite3([
        center[0] - extents[0],
        center[1] - extents[1],
        center[2] - extents[2],
    ])?;
    let max = finite3([
        center[0] + extents[0],
        center[1] + extents[1],
        center[2] + extents[2],
    ])?;
    Some((min, max))
}

fn split(b: [f32; 6]) -> (V3, V3) {
    ([b[0], b[1], b[2]], [b[3], b[4], b[5]])
}

fn closest_point(b: [f32; 6], p: V3) -> Option<V3> {
    let (center, size) = split(b);
    let (min, max) = corners(center, size)?;
    if !all_finite(&p) {
        return None;
    }
    Some([0, 1, 2].map(|i| {
        if p[i] < min[i] {
            min[i]
        } else if p[i] > max[i] {
            max[i]
        } else {
            p[i]
        }
    }))
}

fn sqr_distance(b: [f32; 6], p: V3) -> Option<f32> {
    let c = closest_point(b, p)?;
    let d = [p[0] - c[0], p[1] - c[1], p[2] - c[2]];
    crate::vector::ops::dot(d, d)
}

/// Closed box; a coordinate within 2 ulp of a face is a guard (boundary inclusion in binary32
/// follows from the rounded faces).
fn contains(b: [f32; 6], p: V3) -> Option<bool> {
    let (center, size) = split(b);
    let (min, max) = corners(center, size)?;
    if !all_finite(&p) || (0..3).any(|i| within_2_ulp(p[i], min[i]) || within_2_ulp(p[i], max[i])) {
        return None;
    }
    Some((0..3).all(|i| min[i] <= p[i] && p[i] <= max[i]))
}

fn intersects(a: [f32; 6], b: [f32; 6]) -> Option<bool> {
    let ((ac, asz), (bc, bsz)) = (split(a), split(b));
    let ((amin, amax), (bmin, bmax)) = (corners(ac, asz)?, corners(bc, bsz)?);
    if (0..3).any(|i| within_2_ulp(amin[i], bmax[i]) || within_2_ulp(amax[i], bmin[i])) {
        return None;
    }
    Some((0..3).all(|i| amin[i] <= bmax[i] && amax[i] >= bmin[i]))
}

macro_rules! row {
    ($operands:ident, $sig:expr, $fold:expr) => {
        Row {
            signature: concat!("UnityEngineBounds.__", $sig),
            purity: typeudon_fold_vm::Purity::Pure,
            fold: $fold,
            operands: Operands::$operands,
        }
    };
}

pub static ROWS: &[Row] = &[
    row!(
        Listed,
        "ctor__UnityEngineVector3_UnityEngineVector3__UnityEngineBounds",
        Some(|a| match a {
            [Value::Vec3(c), Value::Vec3(s)]
                if all_finite(c) && all_finite(s) && s.iter().all(|x| *x >= 0.0) =>
            {
                Some(Value::Bounds([c[0], c[1], c[2], s[0], s[1], s[2]]))
            }
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "get_center__UnityEngineVector3",
        Some(|a| match a {
            [Value::Bounds(b)] => valid_size(split(*b).1)
                .and(finite3(split(*b).0))
                .map(Value::Vec3),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "get_size__UnityEngineVector3",
        Some(|a| match a {
            [Value::Bounds(b)] => valid_size(split(*b).1).map(Value::Vec3),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "get_extents__UnityEngineVector3",
        Some(|a| match a {
            [Value::Bounds(b)] => valid_size(split(*b).1)
                .and_then(|s| finite3(s.map(|c| c * 0.5)))
                .map(Value::Vec3),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "ClosestPoint__UnityEngineVector3__UnityEngineVector3",
        Some(|a| match a {
            [Value::Bounds(b), Value::Vec3(p)] => closest_point(*b, *p).map(Value::Vec3),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "SqrDistance__UnityEngineVector3__SystemSingle",
        Some(|a| match a {
            [Value::Bounds(b), Value::Vec3(p)] => sqr_distance(*b, *p).map(Value::F32),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "Contains__UnityEngineVector3__SystemBoolean",
        Some(|a| match a {
            [Value::Bounds(b), Value::Vec3(p)] => contains(*b, *p).map(Value::Bool),
            _ => None,
        })
    ),
    row!(
        ReceiverAndListed,
        "Intersects__UnityEngineBounds__SystemBoolean",
        Some(|a| match a {
            [Value::Bounds(x), Value::Bounds(y)] => intersects(*x, *y).map(Value::Bool),
            _ => None,
        })
    ),
];
