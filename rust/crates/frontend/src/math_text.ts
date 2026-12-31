// Math functions Udon has no extern for, written as compositions of the ones it has (Exp, Log,
// Sqrt). ECMAScript leaves the digits of these functions to the implementation; each helper is
// within a few ulp of the exact value, and keeps the special values (NaN, infinities, signed zero).
// biome-ignore lint/suspicious/noApproximativeNumericConstant: the compiled helper cannot rely on Math.LN2 being available as a constant
const __typeudon_math_ln2 = 0.6931471805599453;

// log(1 + x) as x * log(u) / (u - 1) with u = 1 + x, which keeps the rounding error of 1 + x out
// of the result for a small x.
export function __typeudon_math_log1p(x: number): number {
  if (x !== x || x === Infinity) {
    return x;
  }
  if (x < -1) {
    return NaN;
  }
  if (x === -1) {
    return -Infinity;
  }
  const u = 1 + x;
  if (u === 1) {
    return x;
  }
  return Math.log(u) * (x / (u - 1));
}

// exp(x) - 1 as (u - 1) * x / log(u) with u = exp(x), for the same reason.
export function __typeudon_math_expm1(x: number): number {
  if (x !== x || x === Infinity) {
    return x;
  }
  if (x === -Infinity) {
    return -1;
  }
  const u = Math.exp(x);
  if (u === 1) {
    return x;
  }
  if (u === Infinity) {
    return u;
  }
  const less = u - 1;
  if (less === -1) {
    return -1;
  }
  return less * (x / Math.log(u));
}

// The quotient of the logarithms can miss a power of two by an ulp (29 for 2 ** 29), which changes
// `Math.ceil` and `% 1` of the result, so a power of two answers its exponent, and its neighbours
// stay on their side of it.
export function __typeudon_math_log2(x: number): number {
  const quotient = Math.log(x) / __typeudon_math_ln2;
  const exponent = Math.round(quotient);
  const power = Math.pow(2, exponent);
  if (power === x) {
    return exponent;
  }
  return x < power ? Math.min(quotient, exponent) : Math.max(quotient, exponent);
}

// asinh(a) = log(a + sqrt(a * a + 1)), written through log1p for a small a, and as log(2a) for a
// large one, where a * a would overflow. The sign is that of x.
export function __typeudon_math_asinh(x: number): number {
  if (x !== x || x === Infinity || x === -Infinity || x === 0) {
    return x;
  }
  const a = x < 0 ? -x : x;
  let result = 0;
  if (a > 1e8) {
    result = Math.log(a) + __typeudon_math_ln2;
  } else {
    result = __typeudon_math_log1p(a + (a * a) / (1 + Math.sqrt(1 + a * a)));
  }
  return x < 0 ? -result : result;
}

// acosh(x) = log(x + sqrt(x * x - 1)) for x >= 1, as log1p of t + sqrt(2t + t * t) with t = x - 1.
export function __typeudon_math_acosh(x: number): number {
  if (x !== x || x < 1) {
    return NaN;
  }
  if (x === Infinity) {
    return x;
  }
  if (x > 1e8) {
    return Math.log(x) + __typeudon_math_ln2;
  }
  const t = x - 1;
  return __typeudon_math_log1p(t + Math.sqrt(2 * t + t * t));
}

// atanh(x) = log((1 + x) / (1 - x)) / 2, as log1p(2a / (1 - a)) / 2 for a = |x|.
export function __typeudon_math_atanh(x: number): number {
  if (x !== x || x > 1 || x < -1) {
    return NaN;
  }
  if (x === 1 || x === -1) {
    return x === 1 ? Infinity : -Infinity;
  }
  if (x === 0) {
    return x;
  }
  const a = x < 0 ? -x : x;
  const result = 0.5 * __typeudon_math_log1p((2 * a) / (1 - a));
  return x < 0 ? -result : result;
}

// The cube root: exp(log(a) / 3), then two Newton steps on y * y * y = a. A magnitude near the
// ends of the range is scaled by a power of two (exact) so that y * y * y neither underflows nor
// overflows, and the result is scaled back by the cube root of that power.
export function __typeudon_math_cbrt(x: number): number {
  if (x !== x || x === 0 || x === Infinity || x === -Infinity) {
    return x;
  }
  let a = x < 0 ? -x : x;
  let scale = 1;
  if (a < 1e-300) {
    a = a * 2.037035976334486e90;
    scale = 1 / 1.2676506002282294e30;
  } else if (a > 1e300) {
    a = a * 4.909093465297727e-91;
    scale = 1.2676506002282294e30;
  }
  let y = Math.exp(Math.log(a) / 3);
  y = y - (y * y * y - a) / (3 * y * y);
  y = y - (y * y * y - a) / (3 * y * y);
  const result = y * scale;
  return x < 0 ? -result : result;
}

// The Math.max and Math.min of a call with a spread, over the array of its arguments. The fold uses
// the two-argument Math.max, so the result is the variadic one: NaN as soon as one argument is NaN,
// +0 over -0, and -Infinity (Infinity for min) for no arguments, written 1 / 0 because a module may
// declare an Infinity of its own. The product by 1 turns the undefined of a hole into the NaN Node's
// call gives, and leaves every number, -0 included, as it was.
export function __typeudon_math_max_of(values: number[]): number {
  let result = -(1 / 0);
  for (const value of values) {
    result = Math.max(result, value * 1);
  }
  return result;
}

export function __typeudon_math_min_of(values: number[]): number {
  let result = 1 / 0;
  for (const value of values) {
    result = Math.min(result, value * 1);
  }
  return result;
}
