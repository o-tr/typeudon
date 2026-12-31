//! Evaluators of the `Mathf` rows. Every function returns `None` where the input is outside the member's
//! domain, and where any binary32 intermediate or the result is not
//! finite (a NaN or an infinity is never produced, so its sign and payload never matter).

use super::kernels;

/// Rounds once from binary64; transcendental results must be normal (a subnormal result is
/// flushed on some targets, so its value is not the same everywhere).
fn normal(r: f64) -> Option<f32> {
    let r = r as f32;
    r.is_normal().then_some(r)
}

fn finite(r: f32) -> Option<f32> {
    r.is_finite().then_some(r)
}

/// `-0` where the formula decides a zero's sign only by rounding direction: not folded.
fn unsigned_zero(r: f32) -> Option<f32> {
    (!(r == 0.0 && r.is_sign_negative())).then_some(r)
}

pub(crate) fn all_finite(xs: &[f32]) -> bool {
    xs.iter().all(|x| x.is_finite())
}

/// Two zeros of opposite sign compare equal but are different values.
fn zero_tie(a: f32, b: f32) -> bool {
    a == 0.0 && b == 0.0 && a.is_sign_negative() != b.is_sign_negative()
}

/// Position of a binary32 value in the total order of finite values, both zeros at 0.
fn ordered(x: f32) -> i64 {
    let bits = i64::from(x.to_bits() & 0x7fff_ffff);
    if x.is_sign_negative() { -bits } else { bits }
}

pub(crate) fn within_2_ulp(a: f32, b: f32) -> bool {
    ordered(a).abs_diff(ordered(b)) <= 2
}

pub fn sqrt(x: f32) -> Option<f32> {
    (x.is_finite() && x >= 0.0).then(|| x.sqrt())
}

pub fn abs(x: f32) -> Option<f32> {
    x.is_finite().then(|| x.abs())
}

pub fn floor(x: f32) -> Option<f32> {
    x.is_finite().then(|| x.floor())
}

pub fn ceil(x: f32) -> Option<f32> {
    x.is_finite().then(|| x.ceil())
}

/// Round half to even; an infinity passes through.
pub fn round(x: f32) -> Option<f32> {
    (!x.is_nan()).then(|| x.round_ties_even())
}

fn to_int(r: f32) -> Option<i32> {
    (-2_147_483_648.0..2_147_483_648.0)
        .contains(&r)
        .then_some(r as i32)
}

pub fn round_to_int(x: f32) -> Option<i32> {
    if !x.is_finite() {
        return None;
    }
    to_int(x.round_ties_even())
}

pub fn floor_to_int(x: f32) -> Option<i32> {
    if !x.is_finite() {
        return None;
    }
    to_int(x.floor())
}

pub fn ceil_to_int(x: f32) -> Option<i32> {
    if !x.is_finite() {
        return None;
    }
    to_int(x.ceil())
}

pub fn abs_int(x: i32) -> Option<i32> {
    x.checked_abs()
}

pub fn min_f(a: f32, b: f32) -> Option<f32> {
    (all_finite(&[a, b]) && !zero_tie(a, b)).then_some(if a < b { a } else { b })
}

pub fn max_f(a: f32, b: f32) -> Option<f32> {
    (all_finite(&[a, b]) && !zero_tie(a, b)).then_some(if a > b { a } else { b })
}

pub fn clamp_f(v: f32, lo: f32, hi: f32) -> Option<f32> {
    if !all_finite(&[v, lo, hi])
        || lo > hi
        || zero_tie(v, lo)
        || zero_tie(v, hi)
        || zero_tie(lo, hi)
    {
        return None;
    }
    Some(if v < lo {
        lo
    } else if v > hi {
        hi
    } else {
        v
    })
}

pub fn clamp_i(v: i32, lo: i32, hi: i32) -> Option<i32> {
    (lo <= hi).then(|| v.clamp(lo, hi))
}

/// `Clamp(v, 0, 1)` as written; a `-0` input is the sign-of-zero case of `clamp_f`.
pub fn clamp01(v: f32) -> Option<f32> {
    clamp_f(v, 0.0, 1.0).and_then(unsigned_zero)
}

fn clamp01_raw(v: f32) -> f32 {
    v.clamp(0.0, 1.0)
}

pub fn sign(x: f32) -> Option<f32> {
    // The Mathf.Sign page (https://docs.unity.com/en-us/engine/current/script-reference/unityengine/mathf/sign) documents -1 for negative and 1 for 0 or greater; it does not mention -0.
    (x.is_finite() && !(x == 0.0 && x.is_sign_negative())).then(|| if x < 0.0 { -1.0 } else { 1.0 })
}

/// `a + (b - a) t` with the documented exact endpoints. Away from the endpoints, the formula, the
/// form `a (1 - t) + b t` and the exact value agree to a few ulp only when the sum does not
/// cancel: fold when `|a| + |(b - a) t|` is at most four times `|result|` (zero only if both
/// terms are zero). A guard stated as a ratio of the endpoints would
/// exclude `a = 0`, the commonest form, though nothing cancels there.
fn lerp_unclamped_core(a: f32, b: f32, t: f32) -> Option<f32> {
    if !all_finite(&[a, b, t]) {
        return None;
    }
    if t == 0.0 {
        return Some(a);
    }
    if t == 1.0 {
        return Some(b);
    }
    let step = finite(finite(b - a)? * t)?;
    let r = finite(a + step)?;
    (f64::from(a.abs()) + f64::from(step.abs()) <= 4.0 * f64::from(r.abs())
        || (a == 0.0 && step == 0.0 && r == 0.0))
        .then_some(r)
}

pub fn lerp(a: f32, b: f32, t: f32) -> Option<f32> {
    t.is_finite()
        .then(|| clamp01_raw(t))
        .and_then(|t| lerp_unclamped_core(a, b, t))
}

pub fn lerp_unclamped(a: f32, b: f32, t: f32) -> Option<f32> {
    lerp_unclamped_core(a, b, t)
}

pub fn inverse_lerp(a: f32, b: f32, v: f32) -> Option<f32> {
    if !all_finite(&[a, b, v]) || a == b {
        return None;
    }
    let q = finite(finite(v - a)? / finite(b - a)?)?;
    unsigned_zero(clamp01_raw(q))
}

pub fn move_towards(current: f32, target: f32, max_delta: f32) -> Option<f32> {
    if !all_finite(&[current, target, max_delta]) || max_delta.is_sign_negative() {
        return None;
    }
    let d = finite(target - current)?;
    if within_2_ulp(d.abs(), max_delta) {
        return None;
    }
    if d.abs() <= max_delta {
        return Some(target);
    }
    finite(current + (if d < 0.0 { -1.0 } else { 1.0 }) * max_delta)
}

pub fn repeat(t: f32, length: f32) -> Option<f32> {
    if !all_finite(&[t, length]) || length <= 0.0 {
        return None;
    }
    let q = finite(t / length)?;
    if q.abs() > 1_048_576.0 {
        return None;
    }
    let r = finite(t - finite(q.floor() * length)?)?;
    // A rounded quotient can leave the result outside [0, length).
    (r >= 0.0 && r < length)
        .then_some(r)
        .and_then(unsigned_zero)
}

// The composition below is this project's own, from the textbook triangle wave: with period 2L the wave is L minus the
// distance of `repeat(t, 2L)` from L. The pages document the range, not this formula, and the guard admits an input only
// when the composition lands inside [0, L], so no result rests on the formula beyond that.
pub fn ping_pong(t: f32, length: f32) -> Option<f32> {
    // The Mathf.PingPong page (https://docs.unity.com/en-us/engine/current/script-reference/unityengine/mathf/pingpong) shows only non-negative `t` ("self-incrementing, such as Time.time"); the `Repeat` it
    // rests on calls negative input undefined.
    if t < 0.0 {
        return None;
    }
    let doubled = finite(length * 2.0)?;
    let r = finite(length - finite(repeat(t, doubled)? - length)?.abs())?;
    (r >= 0.0 && r <= length)
        .then_some(r)
        .and_then(unsigned_zero)
}

// Own composition: the shortest signed difference is the difference wrapped to [0, 360) and then moved to (-180, 180]
// by subtracting a full turn above 180. The tie at 180 is excluded below, where either direction is a valid answer.
pub fn delta_angle(current: f32, target: f32) -> Option<f32> {
    if !all_finite(&[current, target]) {
        return None;
    }
    let d = repeat(finite(target - current)?, 360.0)?;
    // Documented range is (-180, 180]; near the tie the choice is the formula's rounding.
    if (d - 180.0).abs() <= 1e-3 {
        return None;
    }
    finite(if d > 180.0 { d - 360.0 } else { d })
}

// Own composition: linear interpolation along the shortest signed difference, `a + delta * clamp01(t)`.
pub fn lerp_angle(a: f32, b: f32, t: f32) -> Option<f32> {
    let delta = delta_angle(a, b)?;
    finite(a + finite(delta * clamp01(t)?)?)
}

// Own composition: move_towards applied to the target reached by the shortest signed difference, `current + delta`.
pub fn move_towards_angle(current: f32, target: f32, max_delta: f32) -> Option<f32> {
    let delta = delta_angle(current, target)?;
    // The step is judged against the wrapped difference itself too: `current + delta` rounds it.
    move_towards(0.0, delta, max_delta)?;
    move_towards(current, finite(current + delta)?, max_delta)
}

pub fn is_power_of_two(v: i32) -> Option<bool> {
    (v > 0).then(|| v & (v - 1) == 0)
}

pub fn next_power_of_two(v: i32) -> Option<i32> {
    // 2^31 is not an `int`.
    (v > 0 && v <= 1 << 30).then(|| (v as u32).next_power_of_two() as i32)
}

pub fn closest_power_of_two(v: i32) -> Option<i32> {
    // Above 2^30 the next power of two is not an `int`.
    if v <= 0 || v > 1 << 30 {
        return None;
    }
    let below = 1i64 << (31 - v.leading_zeros());
    let v = i64::from(v);
    let (to_below, to_above) = (v - below, 2 * below - v);
    if to_below == to_above {
        return None;
    }
    let closest = if to_below < to_above {
        below
    } else {
        2 * below
    };
    i32::try_from(closest).ok()
}

/// Largest |argument| of `sin`, `cos`, `tan` for which the reduction error is far below a ulp
/// of the binary32 result.
const TRIG_LIMIT: f32 = 1e5;

pub fn sin(x: f32) -> Option<f32> {
    if x == 0.0 {
        return Some(x);
    }
    (x.is_finite() && x.abs() <= TRIG_LIMIT)
        .then(|| kernels::sin_cos(f64::from(x)).0)
        .and_then(normal)
}

pub fn cos(x: f32) -> Option<f32> {
    (x.is_finite() && x.abs() <= TRIG_LIMIT)
        .then(|| kernels::sin_cos(f64::from(x)).1)
        .and_then(normal)
}

pub fn tan(x: f32) -> Option<f32> {
    if x == 0.0 {
        return Some(x);
    }
    (x.is_finite() && x.abs() <= TRIG_LIMIT)
        .then(|| {
            let (s, c) = kernels::sin_cos(f64::from(x));
            s / c
        })
        .and_then(normal)
}

pub fn asin(x: f32) -> Option<f32> {
    if x == 0.0 {
        return Some(x);
    }
    (x.is_finite() && x.abs() <= 1.0)
        .then(|| kernels::asin(f64::from(x)))
        .and_then(normal)
}

pub fn acos(x: f32) -> Option<f32> {
    if x == 1.0 {
        return Some(0.0);
    }
    (x.is_finite() && x.abs() <= 1.0)
        .then(|| kernels::acos(f64::from(x)))
        .and_then(normal)
}

pub fn atan(x: f32) -> Option<f32> {
    if x == 0.0 {
        return Some(x);
    }
    x.is_finite()
        .then(|| kernels::atan(f64::from(x)))
        .and_then(normal)
}

pub fn atan2(y: f32, x: f32) -> Option<f32> {
    if !all_finite(&[y, x]) {
        return None;
    }
    let r = kernels::atan2(f64::from(y), f64::from(x)) as f32;
    // Zero results are the exact IEEE cases (`y` zero, `x` positive); `atan2` of a nonzero `y`
    // is never zero in binary32 here.
    (r.is_normal() || (r == 0.0 && y == 0.0)).then_some(r)
}

/// `e^x` where the result is a normal binary32 (the kernel's range is far wider).
fn exp_f64(x: f64) -> Option<f64> {
    (-87.34..88.73).contains(&x).then(|| kernels::exp(x))
}

fn exp_normal(x: f64) -> Option<f32> {
    exp_f64(x).and_then(normal)
}

pub fn exp(x: f32) -> Option<f32> {
    if !x.is_finite() {
        return None;
    }
    exp_normal(f64::from(x))
}

/// `Log(0)` is `-inf` and `Log(+inf)` is `+inf` by IEEE-754.
pub fn log(x: f32) -> Option<f32> {
    if x == 0.0 {
        return Some(f32::NEG_INFINITY);
    }
    if x == f32::INFINITY {
        return Some(x);
    }
    if x == 1.0 {
        return Some(0.0);
    }
    (x.is_finite() && x > 0.0)
        .then(|| kernels::ln(f64::from(x)))
        .and_then(normal)
}

pub fn log10(x: f32) -> Option<f32> {
    if x == 0.0 {
        return Some(f32::NEG_INFINITY);
    }
    if x == f32::INFINITY {
        return Some(x);
    }
    if x == 1.0 {
        return Some(0.0);
    }
    (x.is_finite() && x > 0.0)
        .then(|| kernels::log10(f64::from(x)))
        .and_then(normal)
}

pub fn log_base(v: f32, base: f32) -> Option<f32> {
    if !all_finite(&[v, base]) || v <= 0.0 || base <= 0.0 || base == 1.0 {
        return None;
    }
    if v == 1.0 {
        // 0 / ln(base): +0 for base > 1, and a negative zero otherwise.
        return (base > 1.0).then_some(0.0);
    }
    normal(kernels::ln(f64::from(v)) / kernels::ln(f64::from(base)))
}

pub fn pow(x: f32, y: f32) -> Option<f32> {
    if !all_finite(&[x, y]) || x <= 0.0 {
        return None;
    }
    exp_normal(f64::from(y) * kernels::ln(f64::from(x)))
}
