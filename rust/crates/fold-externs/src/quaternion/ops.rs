//! Quaternion arithmetic with components `(x, y, z, w)`. Members that recover or build an angle
//! with a trigonometric function (`Euler`, `Angle`, `FromToRotation`) are not folded.

use crate::vector::ops as vector;

fn finite(x: f32) -> Option<f32> {
    x.is_finite().then_some(x)
}

/// `|n^2 - 1| <= 2^-22`.
fn is_unit(q: [f32; 4]) -> bool {
    vector::sqr_magnitude(q).is_some_and(|n2| (f64::from(n2) - 1.0).abs() <= 1.0 / 4_194_304.0)
}

fn sum4(terms: [f32; 4]) -> Option<f32> {
    let mut acc = finite(terms[0])?;
    for t in &terms[1..] {
        acc = finite(acc + finite(*t)?)?;
    }
    Some(acc)
}

/// Hamilton product; `a * b` applies `b` first.
pub fn multiply(a: [f32; 4], b: [f32; 4]) -> Option<[f32; 4]> {
    let [ax, ay, az, aw] = a;
    let [bx, by, bz, bw] = b;
    Some([
        sum4([aw * bx, ax * bw, ay * bz, -(az * by)])?,
        sum4([aw * by, -(ax * bz), ay * bw, az * bx])?,
        sum4([aw * bz, ax * by, -(ay * bx), az * bw])?,
        sum4([aw * bw, -(ax * bx), -(ay * by), -(az * bz)])?,
    ])
}

/// `v + 2w (u x v) + 2 u x (u x v)` with `u = (x, y, z)`; defined for a unit quaternion.
pub fn rotate(q: [f32; 4], v: [f32; 3]) -> Option<[f32; 3]> {
    if !is_unit(q) {
        return None;
    }
    let u = [q[0], q[1], q[2]];
    let c = vector::cross(u, v)?;
    let uc = vector::cross(u, c)?;
    let step = |i: usize| finite(v[i] + finite(2.0 * q[3] * c[i])? + finite(2.0 * uc[i])?);
    Some([step(0)?, step(1)?, step(2)?])
}

/// The conjugate; the inverse of a non-unit quaternion divides by its norm and is not folded.
pub fn inverse(q: [f32; 4]) -> Option<[f32; 4]> {
    is_unit(q).then_some([-q[0], -q[1], -q[2], q[3]])
}

/// `q / |q|`; the zero quaternion is a guard here, unlike the zero vector.
pub fn normalized(q: [f32; 4]) -> Option<[f32; 4]> {
    if q.iter().all(|c| *c == 0.0) {
        return None;
    }
    vector::normalized(q)
}

/// `normalize((1 - t) a + t b)`. Flipping `b` when `a . b < 0` is not documented, so only
/// `a . b > 0` folds.
pub fn lerp_unclamped(a: [f32; 4], b: [f32; 4], t: f32) -> Option<[f32; 4]> {
    if !t.is_finite() || vector::dot(a, b)? <= 0.0 {
        return None;
    }
    let s = finite(1.0 - t)?;
    let mut mix = [0.0; 4];
    for i in 0..4 {
        mix[i] = finite(finite(s * a[i])? + finite(t * b[i])?)?;
    }
    let norm2 = vector::sqr_magnitude(mix)?;
    (norm2 > 1e-10).then(|| normalized(mix)).flatten()
}

pub fn lerp(a: [f32; 4], b: [f32; 4], t: f32) -> Option<[f32; 4]> {
    t.is_finite()
        .then(|| lerp_unclamped(a, b, t.clamp(0.0, 1.0)))
        .flatten()
}
