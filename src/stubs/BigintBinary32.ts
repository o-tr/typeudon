/** Round a bigint to binary32 significand precision, ties to even, without a binary64 double-rounding detour.
 * The caller selects the exponent policy: System.Convert clips to binary32, while the older exported
 * DataContainer helper historically retains the rounded magnitude even beyond the binary32 exponent limit.
 */
export function roundBigintToBinary32(
  value: bigint,
  limitExponent: boolean,
): number {
  const magnitude = value < 0n ? -value : value;
  if (magnitude < 2n ** 53n) return Math.fround(Number(value));
  const shift = BigInt(magnitude.toString(2).length - 24);
  let kept = magnitude >> shift;
  const rest = magnitude - (kept << shift);
  const half = 1n << (shift - 1n);
  if (rest > half || (rest === half && (kept & 1n) === 1n)) kept += 1n;
  const rounded = Number(kept) * 2 ** Number(shift);
  const signed = value < 0n ? -rounded : rounded;
  return limitExponent ? Math.fround(signed) : signed;
}
