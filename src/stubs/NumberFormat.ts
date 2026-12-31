/**
 * How a .NET runtime prints a number: `float.ToString()` and `double.ToString()`. That Unity's Mono prints the same
 * way is not established here. The general format rules are those of the .NET documentation of `Single.ToString()` and
 * `Double.ToString()` (https://learn.microsoft.com/dotnet/api/system.single.tostring and
 * https://learn.microsoft.com/dotnet/api/system.double.tostring); the documentation does not pin every digit, so the
 * last digits carry no bit-exact claim. A negative zero prints as 0.
 */

/** `float.ToString()` as .NET Framework documents it (the default precision of seven digits; the exponent rule follows the standard numeric format string pages): seven significant digits, exponent form outside (1e-5, 1e7). */
export function formatSingle(value: number): string {
  return formatGeneral(Math.fround(value), 7);
}

/** `double.ToString()` as .NET Framework documents it (the default precision of fifteen digits; the exponent rule follows the standard numeric format string pages): fifteen significant digits, exponent form outside (1e-5, 1e15), negative zero as 0. */
export function formatDouble(value: number): string {
  return formatGeneral(value, 15);
}

/** The shared general format, after conversion to the chosen numeric storage. */
function formatGeneral(value: number, precision: number): string {
  if (Number.isNaN(value)) {
    return "NaN";
  }
  if (!Number.isFinite(value)) {
    return value > 0 ? "Infinity" : "-Infinity";
  }
  if (value === 0) {
    return "0";
  }
  const exponential = value.toExponential(precision - 1);
  const separator = exponential.indexOf("e");
  const exponent = Number(exponential.slice(separator + 1));
  if (exponent <= -5 || exponent >= precision) {
    const mantissa = exponential.slice(0, separator);
    const digits = String(Math.abs(exponent)).padStart(2, "0");
    return `${Number(mantissa)}E${exponent < 0 ? "-" : "+"}${digits}`;
  }
  return String(Number(value.toPrecision(precision)));
}

/**
 * The text `StringBuilder.Append` appends for a number. A float and a double are the same number at run time, so
 * the overload cannot be read from the value: a value that is exactly a single is taken for a float, which is how
 * every `toUdonFloat` result arrives, and any other for a double. A double that happens to be exactly a single
 * (1e10, 2 ** 100) therefore prints as a float, where a double prints with fifteen digits.
 */
export function formatNumber(value: number): string {
  return Number.isNaN(value) || Math.fround(value) === value
    ? formatSingle(value)
    : formatDouble(value);
}
