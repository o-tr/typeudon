import { UnmeasuredBehaviorError } from "./VrcJsonParser.js";

/*
 * The `Mathf` members that are comparisons, exact integer steps or a few binary32 operations, written from the
 * definitions in the public Unity scripting reference. Where that documentation gives no result for an input
 * (a NaN or out-of-range conversion to int, a power of two of a value outside 1 to 2^30, a tie in
 * `ClosestPowerOfTwo`) the call is refused with `UnmeasuredBehaviorError`. NaN operands of the other members and a
 * `maxDelta` below zero follow the formulas below and carry no promise of matching Unity. Every argument is a number already rounded to binary32, or an int32 held as a number.
 *
 * The members whose rounding depends on the order of evaluation (interpolation, `Repeat` ...) are answered by the
 * backend (`mathfRuleOf` in UnityBackend.ts).
 */

/** `Mathf.Clamp`: below `min` gives `min`, otherwise above `max` gives `max`, otherwise `value`. */
export function mathfClamp(value: number, min: number, max: number): number {
  if (value < min) return min;
  if (value > max) return max;
  return value;
}

/** `Mathf.Clamp01`: `Clamp(value, 0, 1)`. */
export function mathfClamp01(value: number): number {
  return mathfClamp(value, 0, 1);
}

/** `Mathf.Sign`: 1 when the value is positive or zero, -1 otherwise (a NaN fails `>= 0`). */
export function mathfSign(value: number): number {
  if (value >= 0) return 1;
  return -1;
}

/** `Mathf.Min`: the second operand unless the first is smaller. */
export function mathfMin(a: number, b: number): number {
  if (a < b) return a;
  return b;
}

/** `Mathf.Max`: the second operand unless the first is larger. */
export function mathfMax(a: number, b: number): number {
  if (a > b) return a;
  return b;
}

const INT32_MIN = -2147483648;
const INT32_LIMIT = 2147483648;

/** A float already rounded to an integer, as an int. A NaN or a value outside the int range has no documented result and is refused. */
export function mathfToInt(value: number): number {
  if (value >= INT32_MIN && value < INT32_LIMIT) return Math.trunc(value);
  throw new UnmeasuredBehaviorError(
    "a NaN or out-of-range float converted to int",
  );
}

/** `Mathf.MoveTowards`: step from `current` towards `to` by at most `maxDelta`, in binary32. */
export function mathfMoveTowards(
  current: number,
  to: number,
  maxDelta: number,
): number {
  const gap = Math.fround(to - current);
  if (Math.abs(gap) <= maxDelta) return to;
  return Math.fround(current + mathfSign(gap) * maxDelta);
}

/**
 * `Mathf.IsPowerOfTwo`: no bit of a positive `value` is shared with `value - 1`. The page
 * (https://docs.unity.com/en-us/engine/current/script-reference/unityengine/mathf/ispoweroftwo) states no result for zero or a negative
 * value, so those are refused.
 */
export function mathfIsPowerOfTwo(value: number): boolean {
  if (!(value > 0)) {
    throw new UnmeasuredBehaviorError("IsPowerOfTwo of a value below 1");
  }
  return (value & (value - 1)) === 0;
}

/**
 * `Mathf.NextPowerOfTwo`: round `value - 1` up to a run of one bits, then add one. A value of zero or below, and a
 * value above 2^30, have no documented result and are refused.
 */
export function mathfNextPowerOfTwo(value: number): number {
  if (!(value >= 1 && value <= 2 ** 30)) {
    throw new UnmeasuredBehaviorError(
      "NextPowerOfTwo of a value outside 1 to 2^30",
    );
  }
  let bits = (value - 1) >>> 0;
  for (let shift = 1; shift < 32; shift *= 2) bits |= bits >>> shift;
  return (bits + 1) | 0;
}

/** `Mathf.ClosestPowerOfTwo`: the nearer of the next power of two and half of it. The documentation does not say which wins a tie, so a tie is refused. */
export function mathfClosestPowerOfTwo(value: number): number {
  const upper = mathfNextPowerOfTwo(value);
  const lower = upper >> 1;
  const belowDistance = (value - lower) | 0;
  const aboveDistance = (upper - value) | 0;
  if (belowDistance === aboveDistance && lower !== upper) {
    throw new UnmeasuredBehaviorError(
      "ClosestPowerOfTwo of a value halfway between two powers of two",
    );
  }
  return belowDistance < aboveDistance ? lower : upper;
}
