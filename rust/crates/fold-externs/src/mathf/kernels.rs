//! Elementary functions in binary64 from series and argument reduction, rounded once to binary32
//! by the callers. Only `+ - * /`, `sqrt`, `floor`, `round` and bit manipulation are used, all
//! exact under IEEE-754, so the result is identical on every host. The series are truncated well
//! below binary64 rounding error; the binary32 result is within one ulp of the true value for the
//! argument ranges the callers admit.

use core::f64::consts::{FRAC_2_PI, FRAC_PI_2, LN_2, LN_10, SQRT_2};

/// `pi/2` as three non-overlapping parts (the Cody-Waite argument reduction technique), so that `k * P1` and `k * P2` are exact for |k| < 2^20:
/// the first two are the leading 33 bits of `pi/2` and the next 33 bits, the third the remainder rounded to binary64.
/// They follow from that rule alone: recompute them from `pi` with exact rational arithmetic.
const PIO2_1: f64 = f64::from_bits(0x3ff9_21fb_5440_0000);
const PIO2_2: f64 = f64::from_bits(0x3dd0_b461_1a60_0000);
const PIO2_3: f64 = f64::from_bits(0x3ba3_198a_2e03_7073);

/// `e^x` for |x| < 150. The caller rejects larger arguments: the result would not be a normal
/// binary32 anyway.
pub fn exp(x: f64) -> f64 {
    // x = k ln2 + r. `hi` has trailing zero bits, so `k * hi` is exact for small k.
    let hi = f64::from_bits(LN_2.to_bits() & !0x0fff_ffff);
    let lo = LN_2 - hi;
    let k = (x / LN_2).round();
    let r = (x - k * hi) - k * lo;
    let mut term = 1.0;
    let mut sum = 1.0;
    for n in 1..=18 {
        term *= r / f64::from(n);
        sum += term;
    }
    sum * f64::from_bits(((k as i64 + 1023) as u64) << 52)
}

/// `ln x` for a positive normal binary64.
pub fn ln(x: f64) -> f64 {
    let bits = x.to_bits();
    let mut e = ((bits >> 52) & 0x7ff) as i64 - 1023;
    let mut m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | (1023 << 52));
    if m > SQRT_2 {
        m *= 0.5;
        e += 1;
    }
    // ln m = 2 atanh(s), s = (m-1)/(m+1), |s| <= 0.172.
    let s = (m - 1.0) / (m + 1.0);
    let z = s * s;
    let mut acc = 0.0;
    for k in (0..20).rev() {
        acc = 1.0 / f64::from(2 * k + 1) + z * acc;
    }
    e as f64 * LN_2 + 2.0 * s * acc
}

pub fn log10(x: f64) -> f64 {
    ln(x) / LN_10
}

/// `sin` and `cos` of `x` for |x| <= 1e5, with the quadrant folded in.
pub fn sin_cos(x: f64) -> (f64, f64) {
    let k = (x * FRAC_2_PI).round();
    let r = ((x - k * PIO2_1) - k * PIO2_2) - k * PIO2_3;
    let z = r * r;
    let mut sin = r;
    let mut term = r;
    for n in 1..=13 {
        term *= -z / f64::from(2 * n * (2 * n + 1));
        sin += term;
    }
    let mut cos = 1.0;
    term = 1.0;
    for n in 1..=13 {
        term *= -z / f64::from((2 * n - 1) * (2 * n));
        cos += term;
    }
    match (k as i64).rem_euclid(4) {
        0 => (sin, cos),
        1 => (cos, -sin),
        2 => (-sin, -cos),
        _ => (-cos, sin),
    }
}

/// `atan x` for a finite binary64.
pub fn atan(x: f64) -> f64 {
    let a = x.abs();
    let (arg, invert) = if a > 1.0 { (1.0 / a, true) } else { (a, false) };
    // atan a = 2 atan(a / (1 + sqrt(1 + a^2))), three times: |a| <= tan(pi/32) = 0.0985.
    let mut t = arg;
    for _ in 0..3 {
        t /= 1.0 + (1.0 + t * t).sqrt();
    }
    let z = t * t;
    // atan t = t * sum_k (-z)^k / (2k+1), Horner from the last term.
    let mut acc = 0.0;
    for k in (0..14).rev() {
        acc = 1.0 / f64::from(2 * k + 1) - z * acc;
    }
    let mut small = 8.0 * t * acc;
    if invert {
        small = FRAC_PI_2 - small;
    }
    small.copysign(x)
}

/// `atan2(y, x)` for finite binary64 arguments, IEEE-754 special values for zeros.
pub fn atan2(y: f64, x: f64) -> f64 {
    if x == 0.0 {
        if y == 0.0 {
            let pi = 2.0 * FRAC_PI_2;
            return if x.is_sign_negative() {
                pi.copysign(y)
            } else {
                0.0f64.copysign(y)
            };
        }
        return FRAC_PI_2.copysign(y);
    }
    let base = atan(y / x);
    if x > 0.0 {
        base
    } else {
        base + (2.0 * FRAC_PI_2).copysign(y)
    }
}

/// `asin x` for |x| <= 1.
pub fn asin(x: f64) -> f64 {
    if x.abs() == 1.0 {
        return FRAC_PI_2.copysign(x);
    }
    atan(x / (1.0 - x * x).sqrt())
}

/// `acos x` for |x| <= 1.
pub fn acos(x: f64) -> f64 {
    atan2((1.0 - x * x).sqrt(), x)
}
