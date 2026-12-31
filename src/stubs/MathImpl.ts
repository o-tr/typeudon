import { UnmeasuredBehaviorError } from "./VrcJsonParser.js";

/*
 * The binary32 `Mathf` trigonometric, exponential and logarithm members and the binary64 `System.Math.Pow`, with their
 * textbook meaning. They promise the mathematical value, not Unity's last-bit results: no compatibility with Unity's
 * rounding is guaranteed. The arguments are numbers already rounded to the type the member takes.
 */

/**
 * The binary32 members: the ECMAScript function evaluated in binary64, rounded once to binary32. ECMAScript and the
 * public documentation agree on the special values of these members.
 */
export const mathfSin = (x: number): number => Math.fround(Math.sin(x));
export const mathfCos = (x: number): number => Math.fround(Math.cos(x));
export const mathfTan = (x: number): number => Math.fround(Math.tan(x));
export const mathfAsin = (x: number): number => Math.fround(Math.asin(x));
export const mathfAcos = (x: number): number => Math.fround(Math.acos(x));
export const mathfAtan = (x: number): number => Math.fround(Math.atan(x));
export const mathfAtan2 = (y: number, x: number): number =>
  Math.fround(Math.atan2(y, x));
export const mathfExp = (x: number): number => Math.fround(Math.exp(x));
export const mathfLog = (x: number): number => Math.fround(Math.log(x));
export const mathfLog10 = (x: number): number => Math.fround(Math.log10(x));

/**
 * `Mathf.Log(f, p)` as https://docs.unity.com/en-us/engine/current/script-reference/unityengine/mathf/log states it: NaN when `f` is
 * negative or `p` is negative, 0, 1 or Infinity; `f` of 0 gives -Infinity for a base above 1 and +Infinity for a base in (0, 1); `f` of
 * Infinity gives +Infinity for a base above 1. A NaN operand, and `f` of Infinity with a base in (0, 1), have no stated result and are
 * refused. The rest is the quotient of the two natural logarithms in binary64, rounded to binary32.
 */
export function mathfLogBase(value: number, base: number): number {
  if (Number.isNaN(value) || Number.isNaN(base)) {
    throw new UnmeasuredBehaviorError("Mathf.Log of a NaN operand");
  }
  if (value < 0 || base <= 0 || base === 1 || base === Infinity) return NaN;
  if (value === 0) return base > 1 ? -Infinity : Infinity;
  if (value === Infinity) {
    if (base > 1) return Infinity;
    throw new UnmeasuredBehaviorError(
      "Mathf.Log of Infinity in a base between 0 and 1",
    );
  }
  return Math.fround(Math.log(value) / Math.log(base));
}

/**
 * `Mathf.Pow(f, p)`: the page https://docs.unity.com/en-us/engine/current/script-reference/unityengine/mathf/pow documents finite operands and
 * the results of 2 to the power of plus or minus Infinity. NaN operands, and any other infinite operand, have no stated result and are refused.
 */
export function mathfPowChecked(x: number, y: number): number {
  const infinite = (v: number) => v === Infinity || v === -Infinity;
  if (Number.isNaN(x) || Number.isNaN(y)) {
    throw new UnmeasuredBehaviorError("Mathf.Pow of a NaN operand");
  }
  if (infinite(x) || (infinite(y) && x !== 2)) {
    throw new UnmeasuredBehaviorError("Mathf.Pow of an infinite operand");
  }
  return Math.fround(x ** y);
}

/**
 * `System.Math.Pow(x, y)`. The public documentation lists the special operands: `pow(x, ±0)` and `pow(1, y)` are 1 for
 * every `y` including NaN, and `pow(-1, ±Infinity)` is 1 where ECMAScript has NaN. The remaining operand pairs have
 * the ECMAScript result of `x ** y`.
 */
export function systemMathPow(x: number, y: number): number {
  if (y === 0 || x === 1) return 1;
  if (x === -1 && (y === Infinity || y === -Infinity)) return 1;
  return x ** y;
}
