//! Component-wise and fixed-formula vector operations over `[f32; N]`. As for `Mathf`, every
//! function returns `None` where the member's class puts the input in its guard, and where
//! a binary32 intermediate or the result is not finite.

use crate::mathf::{kernels, ops as scalar};

fn finite(x: f32) -> Option<f32> {
    x.is_finite().then_some(x)
}

fn each<const N: usize>(f: impl Fn(usize) -> Option<f32>) -> Option<[f32; N]> {
    let mut out = [0.0; N];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = f(i)?;
    }
    Some(out)
}

pub fn add<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<[f32; N]> {
    each(|i| finite(a[i] + b[i]))
}

pub fn sub<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<[f32; N]> {
    each(|i| finite(a[i] - b[i]))
}

pub fn neg<const N: usize>(a: [f32; N]) -> Option<[f32; N]> {
    each(|i| finite(-a[i]))
}

pub fn mul<const N: usize>(a: [f32; N], s: f32) -> Option<[f32; N]> {
    each(|i| finite(a[i] * s))
}

pub fn div<const N: usize>(a: [f32; N], s: f32) -> Option<[f32; N]> {
    each(|i| finite(a[i] / s))
}

pub fn scale<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<[f32; N]> {
    each(|i| finite(a[i] * b[i]))
}

pub fn div_each<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<[f32; N]> {
    each(|i| finite(a[i] / b[i]))
}

pub fn min<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<[f32; N]> {
    each(|i| scalar::min_f(a[i], b[i]))
}

pub fn max<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<[f32; N]> {
    each(|i| scalar::max_f(a[i], b[i]))
}

pub fn lerp<const N: usize>(a: [f32; N], b: [f32; N], t: f32) -> Option<[f32; N]> {
    each(|i| scalar::lerp(a[i], b[i], t))
}

pub fn lerp_unclamped<const N: usize>(a: [f32; N], b: [f32; N], t: f32) -> Option<[f32; N]> {
    each(|i| scalar::lerp_unclamped(a[i], b[i], t))
}

/// Sum of products, left to right.
pub fn dot<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<f32> {
    let mut acc = finite(a[0] * b[0])?;
    for i in 1..N {
        acc = finite(acc + finite(a[i] * b[i])?)?;
    }
    Some(acc)
}

pub fn sqr_magnitude<const N: usize>(v: [f32; N]) -> Option<f32> {
    dot(v, v)
}

/// A component this large or small makes the squared length overflow or underflow in binary32
/// in a way the written formula and the exact length disagree about.
fn norm_representable<const N: usize>(v: [f32; N]) -> bool {
    v.iter()
        .all(|c| c.is_finite() && c.abs() <= 1e19 && (*c == 0.0 || c.abs() >= 1e-19))
}

pub fn magnitude<const N: usize>(v: [f32; N]) -> Option<f32> {
    norm_representable(v)
        .then(|| sqr_magnitude(v))
        .flatten()
        .map(f32::sqrt)
}

pub fn distance<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<f32> {
    magnitude(sub(a, b)?)
}

/// `v / |v|`, exactly the zero vector for the zero vector. A magnitude below 1e-3 is not folded: the
/// binary32 squared length loses most of its digits there, so the runtime computes it instead.
pub fn normalized<const N: usize>(v: [f32; N]) -> Option<[f32; N]> {
    if v.iter().all(|c| *c == 0.0) {
        return Some([0.0; N]);
    }
    let m = magnitude(v)?;
    (m >= 1e-3)
        .then_some(m)
        .and_then(|m| each(|i| finite(v[i] / m)))
}

pub fn clamp_magnitude<const N: usize>(v: [f32; N], max_length: f32) -> Option<[f32; N]> {
    if !max_length.is_finite() || max_length.is_sign_negative() {
        return None;
    }
    let m = magnitude(v)?;
    if scalar::within_2_ulp(m, max_length) {
        return None;
    }
    if m > max_length {
        let k = finite(max_length / m)?;
        return each(|i| finite(v[i] * k));
    }
    Some(v)
}

pub fn move_towards<const N: usize>(
    current: [f32; N],
    target: [f32; N],
    max_delta: f32,
) -> Option<[f32; N]> {
    if !max_delta.is_finite() || max_delta.is_sign_negative() {
        return None;
    }
    let d = sub(target, current)?;
    let m = magnitude(d)?;
    if scalar::within_2_ulp(m, max_delta) {
        return None;
    }
    if m <= max_delta {
        return Some(target);
    }
    each(|i| finite(current[i] + finite(d[i] / m)? * max_delta))
}

/// `d - 2 (d . n) n`; the formula is total, a unit `n` is not required.
pub fn reflect<const N: usize>(d: [f32; N], n: [f32; N]) -> Option<[f32; N]> {
    let k = finite(2.0 * dot(d, n)?)?;
    each(|i| finite(d[i] - finite(k * n[i])?))
}

/// `n (v . n) / (n . n)`. A squared length of `n` below 1e-10, which includes zero, is not folded:
/// binary32 products lose most of their digits there, so the runtime computes it instead.
pub fn project<const N: usize>(v: [f32; N], n: [f32; N]) -> Option<[f32; N]> {
    let nn = dot(n, n)?;
    if nn.is_nan() || nn < 1e-10 {
        return None;
    }
    let vn = dot(v, n)?;
    each(|i| finite(finite(n[i] * vn)? / nn))
}

pub fn project_on_plane<const N: usize>(v: [f32; N], n: [f32; N]) -> Option<[f32; N]> {
    sub(v, project(v, n)?)
}

pub fn cross(a: [f32; 3], b: [f32; 3]) -> Option<[f32; 3]> {
    let part = |p: f32, q: f32, r: f32, s: f32| finite(finite(p * q)? - finite(r * s)?);
    Some([
        part(a[1], b[2], a[2], b[1])?,
        part(a[2], b[0], a[0], b[2])?,
        part(a[0], b[1], a[1], b[0])?,
    ])
}

pub fn perpendicular(v: [f32; 2]) -> Option<[f32; 2]> {
    // (-y, x): rotates 90 degrees counter-clockwise.
    finite_lanes([-v[1], v[0]])
}

/// A NaN or an infinity is a result the fold never produces, whichever row carries it.
pub fn finite_lanes<const N: usize>(v: [f32; N]) -> Option<[f32; N]> {
    v.iter().all(|c| c.is_finite()).then_some(v)
}

/// Unsigned angle in degrees, `acos(clamp(a.b / (|a||b|), -1, 1))`, evaluated in binary64 from
/// binary32 inputs. Vectors of squared length at most 1e-6 and cosines within 1e-3 of +-1
/// (where `acos` is ill-conditioned) are not folded.
pub fn angle<const N: usize>(a: [f32; N], b: [f32; N]) -> Option<f32> {
    let (aa, bb, ab) = (sqr_magnitude(a)?, sqr_magnitude(b)?, dot(a, b)?);
    if aa.is_nan() || bb.is_nan() || aa <= 1e-6 || bb <= 1e-6 || !(aa * bb).is_finite() {
        return None;
    }
    let cos = f64::from(ab) / (f64::from(aa).sqrt() * f64::from(bb).sqrt());
    if cos.abs() > 1.0 - 1e-3 {
        return None;
    }
    Some((kernels::acos(cos) * 180.0 / core::f64::consts::PI) as f32)
}

fn signed(angle: f32, sign_source: f32) -> Option<f32> {
    // Exactly colinear vectors give a zero sign, which the Vector3.SignedAngle page of the Unity scripting reference (https://docs.unity.com/en-us/engine/current/script-reference/unityengine/vector3/signedangle) leaves open.
    (sign_source != 0.0 && sign_source.is_finite())
        .then(|| if sign_source < 0.0 { -angle } else { angle })
}

pub fn signed_angle3(from: [f32; 3], to: [f32; 3], axis: [f32; 3]) -> Option<f32> {
    signed(angle(from, to)?, dot(axis, cross(from, to)?)?)
}

pub fn signed_angle2(from: [f32; 2], to: [f32; 2]) -> Option<f32> {
    let side = finite(finite(from[0] * to[1])? - finite(from[1] * to[0])?)?;
    signed(angle(from, to)?, side)
}

/// Index 0..N-1; anything else throws in Unity.
pub fn item<const N: usize>(v: [f32; N], index: i32) -> Option<f32> {
    usize::try_from(index)
        .ok()
        .and_then(|i| v.get(i).copied())
        .and_then(finite)
}
