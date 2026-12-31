// The Number-to-string conversion the backend calls when it cannot prove the operand's text.
// It is Burger and Dybvig's free-format shortest round-trip printing (Dragon4) over base-2^24 limbs,
// laid out by ECMAScript Number::toString. Why not the host's Double.ToString: it is not specified
// to give the shortest round-trip text ECMAScript requires, so the text is built from integer arithmetic. Every top-level name
// carries the reserved prefix; a project that also declares one fails as a duplicate declaration.
// Biome's self-comparison rule does not apply to the NaN checks below.
// Why not a module constant: this source is added after the program, so a module initializer that
// prints a number would read the constant before it is declared. Only hoisted function
// declarations are written here; the limb base 2^24 is written out as 16777216.

// Limb vectors are dense and zero-extended for arithmetic on unequal lengths.
// Packed numeric results and digit buffers use the same read within their bounds.
function __typeudon_number_text_at(values: number[], index: number): number {
  if (index < 0 || index >= values.length) return 0;
  return values[index] ?? 0;
}

function __typeudon_number_text_mulSmall(a: number[], factor: number): void {
  let carry = 0;
  for (let i = 0; i < a.length; i++) {
    const v = __typeudon_number_text_at(a, i) * factor + carry;
    const low = v % 16777216;
    a[i] = low;
    carry = (v - low) / 16777216;
  }
  while (carry > 0) {
    const low = carry % 16777216;
    a.push(low);
    carry = (carry - low) / 16777216;
  }
}

function __typeudon_number_text_addBig(a: number[], b: number[]): number[] {
  const out: number[] = [];
  let carry = 0;
  const n = a.length > b.length ? a.length : b.length;
  for (let i = 0; i < n; i++) {
    const x = __typeudon_number_text_at(a, i);
    const y = __typeudon_number_text_at(b, i);
    let v = x + y + carry;
    carry = 0;
    if (v >= 16777216) {
      v -= 16777216;
      carry = 1;
    }
    out.push(v);
  }
  if (carry > 0) out.push(carry);
  return out;
}

function __typeudon_number_text_trimmed(a: number[]): number {
  let n = a.length;
  while (n > 0 && __typeudon_number_text_at(a, n - 1) === 0) n--;
  return n;
}

function __typeudon_number_text_compare(a: number[], b: number[]): number {
  const la = __typeudon_number_text_trimmed(a);
  const lb = __typeudon_number_text_trimmed(b);
  if (la !== lb) return la < lb ? -1 : 1;
  for (let i = la - 1; i >= 0; i--) {
    const x = __typeudon_number_text_at(a, i);
    const y = __typeudon_number_text_at(b, i);
    if (x !== y) return x < y ? -1 : 1;
  }
  return 0;
}

function __typeudon_number_text_subBig(a: number[], b: number[]): void {
  let borrow = 0;
  for (let i = 0; i < a.length; i++) {
    let v = __typeudon_number_text_at(a, i) - __typeudon_number_text_at(b, i) - borrow;
    borrow = 0;
    if (v < 0) {
      v += 16777216;
      borrow = 1;
    }
    a[i] = v;
  }
}

function __typeudon_number_text_fromNumber(n: number): number[] {
  const a: number[] = [];
  let rest = n;
  while (rest > 0) {
    const low = rest % 16777216;
    a.push(low);
    rest = (rest - low) / 16777216;
  }
  return a;
}

function __typeudon_number_text_shiftLeft(a: number[], bits: number): number[] {
  const limbs = (bits - (bits % 24)) / 24;
  const out: number[] = [];
  for (let i = 0; i < limbs; i++) out.push(0);
  for (let i = 0; i < a.length; i++) out.push(__typeudon_number_text_at(a, i));
  const rest = bits % 24;
  if (rest > 0) __typeudon_number_text_mulSmall(out, 2 ** rest);
  return out;
}

function __typeudon_number_text_copyOf(a: number[]): number[] {
  const out: number[] = [];
  for (let i = 0; i < a.length; i++) out.push(__typeudon_number_text_at(a, i));
  return out;
}

function __typeudon_number_text_multiplyByPowerOfTen(a: number[], power: number): void {
  let rest = power;
  while (rest >= 7) {
    __typeudon_number_text_mulSmall(a, 10000000);
    rest -= 7;
  }
  if (rest > 0) __typeudon_number_text_mulSmall(a, 10 ** rest);
}

// x = mant * 2^e for a positive finite x, with mant an integer below 2^53, and whether x is a
// power of two whose lower neighbour is closer than its upper one: [mant, e, isPower].
function __typeudon_number_text_decompose(x: number): number[] {
  let mant = 0;
  let e = 0;
  let isPower = false;
  if (x < 2.2250738585072014e-308) {
    mant = x * 4.49423283715579e307 * 4503599627370496; // times 2^1022 then 2^52: 2^1074 in two exact steps
    e = -1074;
  } else {
    let scaled = x;
    let exp2 = 0;
    for (let j = 9; j >= 0; j--) {
      const big = 2 ** 2 ** j;
      if (scaled >= big) {
        scaled /= big;
        exp2 += 2 ** j;
      }
    }
    for (let j = 9; j >= 0; j--) {
      const big = 2 ** 2 ** j;
      if (scaled < 1 && scaled * big < 2) {
        scaled *= big;
        exp2 -= 2 ** j;
      }
    }
    // now 1 <= scaled < 2 and x = scaled * 2^exp2
    mant = scaled * 4503599627370496;
    e = exp2 - 52;
    isPower = mant === 4503599627370496 && e > -1074;
  }
  return [mant, e, isPower ? 1 : 0];
}

// A safe integer past Int32 as two Int32 halves: the upper digits and nine lower ones.
function __typeudon_number_text_wideInteger(value: number): string {
  const low = value % 1000000000;
  const tail = `${((low < 0 ? -low : low) + 1000000000) | 0}`;
  return `${((value - low) / 1000000000) | 0}${tail.slice(1, 10)}`;
}

// The text of whole / 10^places for a positive safe integer `whole` that is not a multiple of
// 10^places, where the value is at least 1e-6.
function __typeudon_number_text_point(whole: number, places: number): string {
  let rest = whole;
  let point = places;
  while (rest % 10 === 0) {
    rest /= 10;
    point--;
  }
  const digits =
    rest <= 2147483647 ? `${rest | 0}` : __typeudon_number_text_wideInteger(rest);
  const head = digits.length - point;
  if (head > 0) return `${digits.slice(0, head)}.${digits.slice(head, digits.length)}`;
  return `0.${"000000".slice(0, -head)}${digits}`;
}

// The sign and decimal digits of a decimal exponent: "+0", "-7", "+308".
function __typeudon_number_text_exponent(ex: number): string {
  const DIGITS = "0123456789";
  const mag = ex < 0 ? -ex : ex;
  const hundreds = (mag - (mag % 100)) / 100;
  const tens = ((mag % 100) - (mag % 10)) / 10;
  return (
    (ex < 0 ? "-" : "+") +
    (hundreds > 0 ? DIGITS.slice(hundreds, hundreds + 1) : "") +
    (hundreds > 0 || tens > 0 ? DIGITS.slice(tens, tens + 1) : "") +
    DIGITS.slice(mag % 10, (mag % 10) + 1)
  );
}

export function __typeudon_number_text(value: number): string {
  // Why first: integers are the common case and the limbs below cost thousands of instructions for
  // each. `| 0` gives the value an integer type the host prints exactly, and either zero sign as "0".
  if (value % 1 === 0 && value >= -2147483648 && value <= 2147483647) return `${value | 0}`;
  if (value !== value) return "NaN";
  if (value === Infinity) return "Infinity";
  if (value === -Infinity) return "-Infinity";
  if (value >= -9007199254740991 && value <= 9007199254740991 && value % 1 === 0) {
    return __typeudon_number_text_wideInteger(value);
  }
  let negative = false;
  let x = value;
  if (x < 0) {
    negative = true;
    x = -x;
  }
  // Two decimals of at most 15 significant digits never read as the same double (DBL_DIG is 15),
  // so one that reads back as x is the shortest text of x and the only candidate of its length.
  // The test is exact: `whole` and `unit` (up to 10^22) are exact, and one division rounds once.
  // A decimal the rounded product misses is left to the limbs. Below 1e-6 the layout changes.
  if (x >= 0.000001 && x < 999999999999999) {
    let unit = 1;
    for (let places = 1; places <= 21; places++) {
      unit *= 10;
      const scaled = x * unit;
      if (scaled >= 999999999999999) break;
      const whole = Math.floor(scaled + 0.5);
      if (whole / unit === x) {
        const text = __typeudon_number_text_point(whole, places);
        return negative ? `-${text}` : text;
      }
    }
  }
  const parts = __typeudon_number_text_decompose(x);
  const mant = __typeudon_number_text_at(parts, 0);
  const e = __typeudon_number_text_at(parts, 1);
  const isPower = __typeudon_number_text_at(parts, 2) === 1;
  const even = mant % 2 === 0;
  let r = __typeudon_number_text_fromNumber(mant);
  let s: number[] = [];
  let mp: number[] = [];
  let mm: number[] = [];
  if (e >= 0) {
    if (!isPower) {
      r = __typeudon_number_text_shiftLeft(r, e + 1);
      s = __typeudon_number_text_fromNumber(2);
      mp = __typeudon_number_text_fromNumber(1);
      mp = __typeudon_number_text_shiftLeft(mp, e);
      mm = __typeudon_number_text_copyOf(mp);
    } else {
      r = __typeudon_number_text_shiftLeft(r, e + 2);
      s = __typeudon_number_text_fromNumber(4);
      mp = __typeudon_number_text_fromNumber(1);
      mp = __typeudon_number_text_shiftLeft(mp, e + 1);
      mm = __typeudon_number_text_fromNumber(1);
      mm = __typeudon_number_text_shiftLeft(mm, e);
    }
  } else if (!isPower) {
    r = __typeudon_number_text_shiftLeft(r, 1);
    s = __typeudon_number_text_fromNumber(1);
    s = __typeudon_number_text_shiftLeft(s, -e + 1);
    mp = __typeudon_number_text_fromNumber(1);
    mm = __typeudon_number_text_fromNumber(1);
  } else {
    r = __typeudon_number_text_shiftLeft(r, 2);
    s = __typeudon_number_text_fromNumber(1);
    s = __typeudon_number_text_shiftLeft(s, -e + 2);
    mp = __typeudon_number_text_fromNumber(2);
    mm = __typeudon_number_text_fromNumber(1);
  }
  // The decimal exponent estimate uses the bit length of the mantissa, 53 unless subnormal.
  let bits = 53;
  if (mant < 4503599627370496) {
    bits = 0;
    let probeBits = mant;
    while (probeBits >= 1) {
      probeBits = (probeBits - (probeBits % 2)) / 2;
      bits++;
    }
  }
  let k = Math.ceil(((e + bits - 1) * 0.30102999566398114) - 1e-10);
  if (k >= 0) __typeudon_number_text_multiplyByPowerOfTen(s, k);
  else {
    __typeudon_number_text_multiplyByPowerOfTen(r, -k);
    __typeudon_number_text_multiplyByPowerOfTen(mp, -k);
    __typeudon_number_text_multiplyByPowerOfTen(mm, -k);
  }
  const probe = __typeudon_number_text_addBig(r, mp);
  const order = __typeudon_number_text_compare(probe, s);
  if (even ? order >= 0 : order > 0) k++;
  else {
    __typeudon_number_text_mulSmall(r, 10);
    __typeudon_number_text_mulSmall(mp, 10);
    __typeudon_number_text_mulSmall(mm, 10);
  }
  const DIGITS = "0123456789";
  let digits = "";
  let count = 0;
  for (;;) {
    let d = 0;
    while (__typeudon_number_text_compare(r, s) >= 0) {
      __typeudon_number_text_subBig(r, s);
      d++;
    }
    const low = __typeudon_number_text_compare(r, mm);
    const tc1 = even ? low <= 0 : low < 0;
    const up = __typeudon_number_text_addBig(r, mp);
    const high = __typeudon_number_text_compare(up, s);
    const tc2 = even ? high >= 0 : high > 0;
    if (!tc1 && !tc2) {
      digits += DIGITS.slice(d, d + 1);
      count++;
      __typeudon_number_text_mulSmall(r, 10);
      __typeudon_number_text_mulSmall(mp, 10);
      __typeudon_number_text_mulSmall(mm, 10);
      continue;
    }
    if (!tc1 && tc2) d++;
    else if (tc1 && tc2) {
      const twice = __typeudon_number_text_copyOf(r);
      __typeudon_number_text_mulSmall(twice, 2);
      const half = __typeudon_number_text_compare(twice, s);
      if (half > 0 || (half === 0 && d % 2 === 1)) d++;
    }
    digits += DIGITS.slice(d, d + 1);
    count++;
    break;
  }
  const n = k;
  const kk = count;
  const ZEROS = "000000000000000000000";
  let out = "";
  if (kk <= n && n <= 21) out = digits + ZEROS.slice(0, n - kk);
  else if (0 < n && n <= 21) out = `${digits.slice(0, n)}.${digits.slice(n, kk)}`;
  else if (-6 < n && n <= 0) out = `0.${ZEROS.slice(0, -n)}${digits}`;
  else {
    const ex = n - 1;
    const mantissa = kk === 1 ? digits : `${digits.slice(0, 1)}.${digits.slice(1, kk)}`;
    const exponentText = __typeudon_number_text_exponent(ex);
    out = `${mantissa}e${exponentText}`;
  }
  return negative ? `-${out}` : out;
}

// The quotient limbs of a divided by d (d at most 2^24), most significant first, then the remainder.
function __typeudon_number_text_divSmall(a: number[], d: number): number[] {
  const out: number[] = [];
  let rem = 0;
  for (let i = a.length - 1; i >= 0; i--) {
    const v = rem * 16777216 + __typeudon_number_text_at(a, i);
    const low = v % d;
    out.push((v - low) / d);
    rem = low;
  }
  out.push(rem);
  return out;
}

// Limbs in ascending order from a most-significant-first list that ends in a remainder.
function __typeudon_number_text_quotient(divided: number[]): number[] {
  const out: number[] = [];
  for (let i = divided.length - 2; i >= 0; i--) out.push(__typeudon_number_text_at(divided, i));
  return out;
}

// floor(a / 2^bits).
function __typeudon_number_text_shiftRight(a: number[], bits: number): number[] {
  const drop = (bits - (bits % 24)) / 24;
  let rest: number[] = [];
  for (let i = 0; i < a.length; i++) {
    if (i >= drop) rest.push(__typeudon_number_text_at(a, i));
  }
  const remaining = bits % 24;
  if (remaining > 0) {
    rest = __typeudon_number_text_quotient(
      __typeudon_number_text_divSmall(rest, 2 ** remaining),
    );
  }
  return rest;
}

// The decimal digits of a, "0" for zero.
function __typeudon_number_text_decimal(a: number[]): string {
  const DIGITS = "0123456789";
  let rest = __typeudon_number_text_copyOf(a);
  let text = "";
  while (__typeudon_number_text_trimmed(rest) > 0) {
    const divided = __typeudon_number_text_divSmall(rest, 10000000);
    let chunk = __typeudon_number_text_at(divided, divided.length - 1);
    rest = __typeudon_number_text_quotient(divided);
    let part = "";
    for (let i = 0; i < 7; i++) {
      const digit = chunk % 10;
      part = DIGITS.slice(digit, digit + 1) + part;
      chunk = (chunk - digit) / 10;
    }
    text = part + text;
  }
  let start = 0;
  while (start < text.length - 1 && text.slice(start, start + 1) === "0") start++;
  return text.length === 0 ? "0" : text.slice(start, text.length);
}

// Number.prototype.toFixed for 0 <= digits <= 100: the integer n that makes n / 10^digits closest
// to x, the larger one on a tie, computed exactly on x = mant * 2^e.
export function __typeudon_number_fixed(value: number, digits: number): string {
  if (value !== value) return "NaN";
  let negative = false;
  let x = value;
  if (x < 0) {
    negative = true;
    x = -x;
  }
  if (x >= 1e21) return (negative ? "-" : "") + __typeudon_number_text(x);
  let m = "0";
  if (x !== 0) {
    const parts = __typeudon_number_text_decompose(x);
    const e = __typeudon_number_text_at(parts, 1);
    let n = __typeudon_number_text_fromNumber(__typeudon_number_text_at(parts, 0));
    __typeudon_number_text_multiplyByPowerOfTen(n, digits);
    if (e >= 0) {
      n = __typeudon_number_text_shiftLeft(n, e);
    } else {
      // Adding half of the divisor before dividing rounds a tie up.
      const half = __typeudon_number_text_shiftLeft(__typeudon_number_text_fromNumber(1), -e - 1);
      n = __typeudon_number_text_shiftRight(__typeudon_number_text_addBig(n, half), -e);
    }
    m = __typeudon_number_text_decimal(n);
  }
  if (digits !== 0) {
    const ZEROS = "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000";
    let k = m.length;
    if (k <= digits) {
      m = ZEROS.slice(0, digits + 1 - k) + m;
      k = digits + 1;
    }
    m = `${m.slice(0, k - digits)}.${m.slice(k - digits, k)}`;
  }
  return negative ? `-${m}` : m;
}

// Divides a by 10^power exactly, rounding toward zero, as repeated divisions by 10^7 and a rest.
function __typeudon_number_text_divideByPowerOfTen(a: number[], power: number): number[] {
  let rest = power;
  let current = __typeudon_number_text_copyOf(a);
  while (rest >= 7) {
    current = __typeudon_number_text_quotient(__typeudon_number_text_divSmall(current, 10000000));
    rest -= 7;
  }
  if (rest > 0) {
    current = __typeudon_number_text_quotient(
      __typeudon_number_text_divSmall(current, 10 ** rest),
    );
  }
  return current;
}

// The integer closest to x / 10^k for a positive finite x = mant * 2^e, the larger on a tie, as
// limbs: (2 * A + D) / (2 * D) with A the numerator and D the power-of-two and power-of-ten
// denominator, divided by 2^(a+1) and then by 10^k in turn (each a floor of a floor).
function __typeudon_number_text_scaled(mant: number, e: number, k: number): number[] {
  let numerator = __typeudon_number_text_fromNumber(mant);
  if (k < 0) __typeudon_number_text_multiplyByPowerOfTen(numerator, -k);
  if (e >= 0) numerator = __typeudon_number_text_shiftLeft(numerator, e);
  const twoPower = e < 0 ? -e : 0;
  const tenPower = k > 0 ? k : 0;
  if (twoPower === 0 && tenPower === 0) return numerator;
  // 2 * A + D, where D = 2^twoPower * 10^tenPower.
  let denominator = __typeudon_number_text_fromNumber(1);
  if (tenPower > 0) __typeudon_number_text_multiplyByPowerOfTen(denominator, tenPower);
  denominator = __typeudon_number_text_shiftLeft(denominator, twoPower);
  const doubled = __typeudon_number_text_shiftLeft(numerator, 1);
  const total = __typeudon_number_text_addBig(doubled, denominator);
  const halved = __typeudon_number_text_shiftRight(total, twoPower + 1);
  return __typeudon_number_text_divideByPowerOfTen(halved, tenPower);
}

// The decimal exponent and then the `count` significant digits (as numbers) of a positive finite x,
// rounded to nearest with ties to the larger: [exponent, d0, d1, ...].
function __typeudon_number_text_significant(x: number, count: number): number[] {
  const parts = __typeudon_number_text_decompose(x);
  const mant = __typeudon_number_text_at(parts, 0);
  const e = __typeudon_number_text_at(parts, 1);
  // The binary exponent of x (the mantissa of a subnormal is shorter) gives a decimal exponent
  // within one of the true one.
  let bits = 0;
  let probe = mant;
  while (probe >= 1) {
    probe = (probe - (probe % 2)) / 2;
    bits++;
  }
  let exponent = Math.floor((e + bits - 1) * 0.30102999566398114);
  let digits = "";
  for (let attempt = 0; attempt < 4; attempt++) {
    const n = __typeudon_number_text_scaled(mant, e, exponent - (count - 1));
    digits = __typeudon_number_text_decimal(n);
    if (digits.length < count) exponent -= 1;
    else if (digits.length > count) exponent += 1;
    else break;
  }
  const out: number[] = [exponent];
  for (let i = 0; i < count; i++) out.push(digits.charCodeAt(i) - 48);
  return out;
}

// The digits parts[from .. to) of a significant-digits list, as text.
function __typeudon_number_text_digitText(parts: number[], from: number, to: number): string {
  const DIGITS = "0123456789";
  let text = "";
  for (let i = from; i < to; i++) {
    const digit = __typeudon_number_text_at(parts, i);
    text += DIGITS.slice(digit, digit + 1);
  }
  return text;
}

// Number.prototype.toExponential for 0 <= digits <= 100.
export function __typeudon_number_exponential(value: number, digits: number): string {
  const ZEROS = "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000";
  if (value !== value) return "NaN";
  let negative = false;
  let x = value;
  if (x < 0) {
    negative = true;
    x = -x;
  }
  let text = "";
  if (x === Infinity) {
    text = "Infinity";
  } else if (x === 0) {
    text = `0${digits > 0 ? `.${ZEROS.slice(0, digits)}` : ""}e+0`;
  } else {
    const parts = __typeudon_number_text_significant(x, digits + 1);
    text =
      __typeudon_number_text_digitText(parts, 1, 2) +
      (digits > 0 ? `.${__typeudon_number_text_digitText(parts, 2, digits + 2)}` : "") +
      "e" +
      __typeudon_number_text_exponent(__typeudon_number_text_at(parts, 0));
  }
  return negative ? `-${text}` : text;
}

// Number.prototype.toPrecision for 1 <= precision <= 100.
export function __typeudon_number_precision(value: number, precision: number): string {
  const ZEROS = "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000";
  if (value !== value) return "NaN";
  let negative = false;
  let x = value;
  if (x < 0) {
    negative = true;
    x = -x;
  }
  let text = "";
  if (x === Infinity) {
    text = "Infinity";
  } else if (x === 0) {
    text = `0${precision > 1 ? `.${ZEROS.slice(0, precision - 1)}` : ""}`;
  } else {
    const parts = __typeudon_number_text_significant(x, precision);
    const exponent = __typeudon_number_text_at(parts, 0);
    if (exponent < -6 || exponent >= precision) {
      text =
        __typeudon_number_text_digitText(parts, 1, 2) +
        (precision > 1 ? `.${__typeudon_number_text_digitText(parts, 2, precision + 1)}` : "") +
        "e" +
        __typeudon_number_text_exponent(exponent);
    } else if (exponent === precision - 1) {
      text = __typeudon_number_text_digitText(parts, 1, precision + 1);
    } else if (exponent >= 0) {
      text =
        __typeudon_number_text_digitText(parts, 1, exponent + 2) +
        "." +
        __typeudon_number_text_digitText(parts, exponent + 2, precision + 1);
    } else {
      text =
        "0." +
        ZEROS.slice(0, -(exponent + 1)) +
        __typeudon_number_text_digitText(parts, 1, precision + 1);
    }
  }
  return negative ? `-${text}` : text;
}

// a * factor + add as new limbs, built by appending. Why not mulSmall: a write through an index
// widens the storage of every array that may reach it, which would change the kind of arrays the
// rest of the printer relies on.
function __typeudon_number_text_mulAddSmall(a: number[], factor: number, add: number): number[] {
  const out: number[] = [];
  let carry = add;
  for (let i = 0; i < a.length; i++) {
    const v = __typeudon_number_text_at(a, i) * factor + carry;
    const low = v % 16777216;
    out.push(low);
    carry = (v - low) / 16777216;
  }
  while (carry > 0) {
    const low = carry % 16777216;
    out.push(low);
    carry = (carry - low) / 16777216;
  }
  return out;
}

// The limbs of the decimal integer written by `digits`.
function __typeudon_number_text_fromDigits(digits: string): number[] {
  let a: number[] = [];
  let i = 0;
  while (i < digits.length) {
    const take = digits.length - i < 7 ? digits.length - i : 7;
    let chunk = 0;
    for (let j = 0; j < take; j++) chunk = chunk * 10 + (digits.charCodeAt(i + j) - 48);
    a = __typeudon_number_text_mulAddSmall(a, 10 ** take, chunk);
    i += take;
  }
  return a;
}

// a * 10^power as new limbs.
function __typeudon_number_text_scaleByPowerOfTen(a: number[], power: number): number[] {
  let current = __typeudon_number_text_mulAddSmall(a, 1, 0);
  let rest = power;
  while (rest >= 7) {
    current = __typeudon_number_text_mulAddSmall(current, 10000000, 0);
    rest -= 7;
  }
  if (rest > 0) current = __typeudon_number_text_mulAddSmall(current, 10 ** rest, 0);
  return current;
}

// The number of bits of a.
function __typeudon_number_text_bitLength(a: number[]): number {
  const n = __typeudon_number_text_trimmed(a);
  if (n === 0) return 0;
  let top = __typeudon_number_text_at(a, n - 1);
  let bits = (n - 1) * 24;
  while (top >= 1) {
    top = (top - (top % 2)) / 2;
    bits++;
  }
  return bits;
}

// The value of a, which must be exact in a double (at most 53 bits).
function __typeudon_number_text_toDouble(a: number[]): number {
  let value = 0;
  for (let i = a.length - 1; i >= 0; i--) value = value * 16777216 + __typeudon_number_text_at(a, i);
  return value;
}

// quantity * 2^(-shift) rounded to the nearest double, ties to even, where `sticky` says that the
// true value is a little above `quantity`.
function __typeudon_number_text_roundToDouble(quantity: number[], shift: number, sticky: boolean): number {
  const length = __typeudon_number_text_bitLength(quantity);
  if (length === 0) return 0;
  let drop = length - 53;
  // A subnormal has fewer bits: the unit of the last place is 2^-1074.
  if (drop - shift < -1074) drop = shift - 1074;
  let mantissa = 0;
  if (drop <= 0) {
    mantissa = __typeudon_number_text_toDouble(quantity);
    drop = 0;
  } else {
    const kept = __typeudon_number_text_shiftRight(quantity, drop - 1);
    const roundBit = __typeudon_number_text_at(kept, 0) % 2;
    const whole = __typeudon_number_text_shiftRight(kept, 1);
    const lower = __typeudon_number_text_shiftLeft(kept, drop - 1);
    const inexact = __typeudon_number_text_compare(lower, quantity) !== 0 || sticky;
    mantissa = __typeudon_number_text_toDouble(whole);
    if (roundBit === 1 && (inexact || mantissa % 2 === 1)) mantissa += 1;
  }
  return mantissa * 2 ** (drop - shift);
}

// The double nearest to digits * 10^exponent, for a nonempty digit string without leading zeros.
function __typeudon_number_text_fromDecimal(digits: string, exponent: number): number {
  const magnitude = digits.length + exponent;
  if (magnitude > 310) return Infinity;
  if (magnitude <= -325) return 0;
  const integer = __typeudon_number_text_fromDigits(digits);
  if (exponent >= 0) {
    return __typeudon_number_text_roundToDouble(
      __typeudon_number_text_scaleByPowerOfTen(integer, exponent),
      0,
      false,
    );
  }
  const power = -exponent;
  const length = __typeudon_number_text_bitLength(integer);
  // Enough bits survive the division for the rounding, and a subnormal still keeps its unit.
  let shift = 56 + Math.ceil(power * 3.3219280948873626) + 1 - length;
  if (shift < 1080) shift = 1080;
  const numerator = __typeudon_number_text_shiftLeft(integer, shift);
  const quantity = __typeudon_number_text_divideByPowerOfTen(numerator, power);
  // The division left a remainder when multiplying the quotient back falls short of the numerator.
  const back = __typeudon_number_text_scaleByPowerOfTen(quantity, power);
  const sticky = __typeudon_number_text_compare(back, numerator) !== 0;
  return __typeudon_number_text_roundToDouble(quantity, shift, sticky);
}

// StrWhiteSpaceChar: white space and line terminators. `trim` removes exactly these, so asking it
// keeps one list of them.
function __typeudon_number_text_isSpace(c: number): boolean {
  return String.fromCharCode(c).trim().length === 0;
}

// Reads a decimal literal (`digits[.digits][e[+-]digits]`, `.digits`, `digits.`) at `at` and
// returns [magnitude, end], with end === at when there is no digit to read.
function __typeudon_number_text_scanDecimal(text: string, at0: number): number[] {
  const end = text.length;
  let at = at0;
  let any = false;
  let point = false;
  let fraction = 0;
  // The significant digits as an integer, which is exact while there are at most 15 of them.
  let small = 0;
  let significant = 0;
  while (at < end) {
    const c = text.charCodeAt(at);
    if (c >= 48 && c <= 57) {
      any = true;
      if (point) fraction++;
      if (significant > 0 || c !== 48) {
        significant++;
        if (significant <= 15) small = small * 10 + (c - 48);
      }
    } else if (c === 46 && !point) {
      point = true;
    } else {
      break;
    }
    at++;
  }
  if (!any) return [0, at0];
  const mantissaEnd = at;
  let exponent = 0;
  if (at < end && (text.charCodeAt(at) === 101 || text.charCodeAt(at) === 69)) {
    let probe = at + 1;
    let exponentNegative = false;
    if (probe < end && text.charCodeAt(probe) === 43) probe++;
    else if (probe < end && text.charCodeAt(probe) === 45) {
      exponentNegative = true;
      probe++;
    }
    if (probe < end && text.charCodeAt(probe) >= 48 && text.charCodeAt(probe) <= 57) {
      // The exponent stops growing at 1e15, far above any digit count of a string and still exact
      // as a double, so it can be added to the scale of the digits without losing the sum.
      while (probe < end && text.charCodeAt(probe) >= 48 && text.charCodeAt(probe) <= 57) {
        if (exponent < 1000000000000000) exponent = exponent * 10 + (text.charCodeAt(probe) - 48);
        probe++;
      }
      if (exponentNegative) exponent = -exponent;
      at = probe;
    }
  }
  if (significant === 0) return [0, at];
  // Clinger's fast path: the digits and a power of ten up to 10^22 are both exact doubles, so the
  // one multiplication or division rounds the decimal's value once. Why not `10 ** n`: ECMAScript
  // does not require it to be exact.
  const power = exponent - fraction;
  if (significant <= 15 && power >= -22 && power <= 22) {
    let unit = 1;
    for (let j = power < 0 ? -power : power; j > 0; j--) unit *= 10;
    return [power < 0 ? small / unit : small * unit, at];
  }
  return [__typeudon_number_text_longDecimal(text, at0, mantissaEnd, exponent), at];
}

// The double nearest to the mantissa text[from, to) (digits and at most one point, with a nonzero
// digit) times 10^exponent.
function __typeudon_number_text_longDecimal(
  text: string,
  from: number,
  to: number,
  exponent: number,
): number {
  // Only the first 800 significant digits are kept; a nonzero tail becomes one more digit, which
  // moves the value past no rounding boundary (those have at most 767 digits).
  let digits = "";
  let point = false;
  let scale = 0;
  let tail = false;
  for (let at = from; at < to; at++) {
    const c = text.charCodeAt(at);
    if (c === 46) {
      point = true;
    } else if (digits.length < 800) {
      if (digits.length > 0 || c !== 48) digits += text.slice(at, at + 1);
      if (point) scale -= 1;
    } else {
      if (!point) scale += 1;
      if (c !== 48) tail = true;
    }
  }
  if (tail) {
    digits += "1";
    scale -= 1;
  }
  return __typeudon_number_text_fromDecimal(digits, scale + exponent);
}

// Number.parseFloat: the longest prefix of the text, after white space, that reads as a decimal
// literal or Infinity, rounded correctly; NaN when there is none.
export function __typeudon_number_parse(text: string): number {
  const end = text.length;
  let at = 0;
  while (at < end && __typeudon_number_text_isSpace(text.charCodeAt(at))) at++;
  let negative = false;
  if (at < end && text.charCodeAt(at) === 43) at++;
  else if (at < end && text.charCodeAt(at) === 45) {
    negative = true;
    at++;
  }
  if (text.slice(at, at + 8) === "Infinity") return negative ? -Infinity : Infinity;
  const read = __typeudon_number_text_scanDecimal(text, at);
  if (__typeudon_number_text_at(read, 1) === at) return NaN;
  const magnitude = __typeudon_number_text_at(read, 0);
  return negative ? -magnitude : magnitude;
}

// The value of the digits of `text` from `from` in `radix`, or NaN when one is not a digit of it
// or there are none.
function __typeudon_number_text_radixValue(text: string, from: number, radix: number): number {
  if (from >= text.length) return NaN;
  let limbs: number[] = [];
  for (let i = from; i < text.length; i++) {
    const c = text.charCodeAt(i);
    let digit = 99;
    if (c >= 48 && c <= 57) digit = c - 48;
    else if (c >= 97 && c <= 122) digit = c - 87;
    else if (c >= 65 && c <= 90) digit = c - 55;
    if (digit >= radix) return NaN;
    limbs = __typeudon_number_text_mulAddSmall(limbs, radix, digit);
  }
  return __typeudon_number_text_roundToDouble(limbs, 0, false);
}

// Number(text) and +text: the text without its white space reads as a whole as a StringNumericLiteral
// (a decimal literal with an optional sign, Infinity, or an unsigned 0x, 0o or 0b integer), the empty
// text is 0, and anything else is NaN.
export function __typeudon_number_from_string(text: string): number {
  let start = 0;
  let end = text.length;
  while (start < end && __typeudon_number_text_isSpace(text.charCodeAt(start))) start++;
  while (end > start && __typeudon_number_text_isSpace(text.charCodeAt(end - 1))) end--;
  if (start === end) return 0;
  const body = text.slice(start, end);
  if (body.length > 1 && body.charCodeAt(0) === 48) {
    const marker = body.charCodeAt(1) | 32;
    if (marker === 120) return __typeudon_number_text_radixValue(body, 2, 16);
    if (marker === 111) return __typeudon_number_text_radixValue(body, 2, 8);
    if (marker === 98) return __typeudon_number_text_radixValue(body, 2, 2);
  }
  let at = 0;
  let negative = false;
  if (body.charCodeAt(0) === 43) at = 1;
  else if (body.charCodeAt(0) === 45) {
    negative = true;
    at = 1;
  }
  if (body.slice(at, body.length) === "Infinity") return negative ? -Infinity : Infinity;
  const read = __typeudon_number_text_scanDecimal(body, at);
  const parsedEnd = __typeudon_number_text_at(read, 1);
  if (parsedEnd === at || parsedEnd !== body.length) return NaN;
  const magnitude = __typeudon_number_text_at(read, 0);
  return negative ? -magnitude : magnitude;
}

// parseInt(text, radix) for any number radix: leading white space, a sign, for radix 16 (or 0) an
// optional 0x or 0X, then the longest run of digits of the radix; NaN when there is none or the
// radix after ToInt32 is neither 0 (ten) nor 2 to 36. The digits are accumulated exactly in limbs
// and rounded once. For a radix other than 2, 4, 8, 10, 16 or 32 ECMAScript lets an implementation
// approximate a value above 2^53; this one is exact there, as V8 is for those radices.
export function __typeudon_number_parse_int(text: string, radix: number): number {
  const end = text.length;
  let at = 0;
  while (at < end && __typeudon_number_text_isSpace(text.charCodeAt(at))) at++;
  let negative = false;
  if (at < end && text.charCodeAt(at) === 43) at++;
  else if (at < end && text.charCodeAt(at) === 45) {
    negative = true;
    at++;
  }
  // ToInt32(radix); zero selects ten, or sixteen after a 0x prefix, and a radix outside 2 to 36 gives NaN.
  let base = radix | 0;
  if (base !== 0 && (base < 2 || base > 36)) return NaN;
  if ((base === 16 || base === 0) && at + 1 < end && text.charCodeAt(at) === 48 && (text.charCodeAt(at + 1) | 32) === 120) {
    at += 2;
    base = 16;
  } else if (base === 0) base = 10;
  let limbs: number[] = [];
  let digits = 0;
  while (at < end) {
    const c = text.charCodeAt(at);
    let digit = 99;
    if (c >= 48 && c <= 57) digit = c - 48;
    else if (c >= 97 && c <= 122) digit = c - 87;
    else if (c >= 65 && c <= 90) digit = c - 55;
    if (digit >= base) break;
    limbs = __typeudon_number_text_mulAddSmall(limbs, base, digit);
    digits++;
    at++;
  }
  if (digits === 0) return NaN;
  const value = __typeudon_number_text_roundToDouble(limbs, 0, false);
  return negative ? -value : value;
}

// The digits of a in `radix` (2 to 36), "0" for zero, by repeated division with remainder.
function __typeudon_number_radix_integer(a: number[], radix: number): string {
  const DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz";
  let rest = __typeudon_number_text_copyOf(a);
  let text = "";
  while (__typeudon_number_text_trimmed(rest) > 0) {
    const divided = __typeudon_number_text_divSmall(rest, radix);
    const digit = __typeudon_number_text_at(divided, divided.length - 1);
    rest = __typeudon_number_text_quotient(divided);
    text = DIGITS.slice(digit, digit + 1) + text;
  }
  return text.length === 0 ? "0" : text;
}

// BigInt.prototype.toString(radix) for an integer radix from 2 to 36, from the canonical decimal
// text of the bigint ("-" sign for negatives, no leading zeros).
export function __typeudon_bigint_radix(text: string, radix: number): string {
  const negative = text.charCodeAt(0) === 45;
  let limbs: number[] = [];
  for (let i = negative ? 1 : 0; i < text.length; i++) {
    limbs = __typeudon_number_text_mulAddSmall(limbs, 10, text.charCodeAt(i) - 48);
  }
  const digits = __typeudon_number_radix_integer(limbs, radix);
  return negative ? "-" + digits : digits;
}

// Number.prototype.toString(radix) for an integer radix from 2 to 36. ECMAScript fixes only the
// spelling (digits, a point, a leading minus, "NaN", "Infinity") and that a radix of 10 prints as
// ToString does; it leaves the digits of a fraction to the implementation, asking only that the
// result identify the number. The integer part is therefore exact, and the fraction is the shortest
// digit string that reads back as the same number (the free-format generation of the decimal
// printer above, in base `radix`), with a last digit that rounds up carrying into the digits before.
export function __typeudon_number_radix(value: number, radix: number): string {
  if (value !== value) return "NaN";
  if (value === Infinity) return "Infinity";
  if (value === -Infinity) return "-Infinity";
  if (value === 0) return "0";
  if (radix === 10) return __typeudon_number_text(value);
  const DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz";
  let negative = false;
  let x = value;
  if (x < 0) {
    negative = true;
    x = -x;
  }
  const parts = __typeudon_number_text_decompose(x);
  const mant = __typeudon_number_text_at(parts, 0);
  const e = __typeudon_number_text_at(parts, 1);
  const isPower = __typeudon_number_text_at(parts, 2) === 1;
  const even = mant % 2 === 0;
  let whole: number[] = [];
  let fractionText = "";
  if (e >= 0) {
    whole = __typeudon_number_text_shiftLeft(__typeudon_number_text_fromNumber(mant), e);
  } else {
    whole = __typeudon_number_text_shiftRight(__typeudon_number_text_fromNumber(mant), -e);
    // x = r / s, with the neighbours at r - mm and r + mp in the same units: a power of two has
    // a closer neighbour below.
    const scale = isPower ? 2 : 1;
    const shift = -e + scale;
    const r = __typeudon_number_text_shiftLeft(__typeudon_number_text_fromNumber(mant), scale);
    const s = __typeudon_number_text_shiftLeft(__typeudon_number_text_fromNumber(1), shift);
    const mp = __typeudon_number_text_fromNumber(isPower ? 2 : 1);
    const mm = __typeudon_number_text_fromNumber(1);
    __typeudon_number_text_subBig(r, __typeudon_number_text_shiftLeft(whole, shift));
    const fraction: number[] = [];
    if (__typeudon_number_text_trimmed(r) > 0) {
      for (;;) {
        __typeudon_number_text_mulSmall(r, radix);
        __typeudon_number_text_mulSmall(mp, radix);
        __typeudon_number_text_mulSmall(mm, radix);
        let d = 0;
        while (__typeudon_number_text_compare(r, s) >= 0) {
          __typeudon_number_text_subBig(r, s);
          d++;
        }
        const low = __typeudon_number_text_compare(r, mm);
        const stopLow = even ? low <= 0 : low < 0;
        const up = __typeudon_number_text_addBig(r, mp);
        const high = __typeudon_number_text_compare(up, s);
        const stopHigh = even ? high >= 0 : high > 0;
        if (!stopLow && !stopHigh) {
          fraction.push(d);
          continue;
        }
        if (!stopLow && stopHigh) d++;
        else if (stopLow && stopHigh) {
          const twice = __typeudon_number_text_copyOf(r);
          __typeudon_number_text_mulSmall(twice, 2);
          const half = __typeudon_number_text_compare(twice, s);
          if (half > 0 || (half === 0 && d % 2 === 1)) d++;
        }
        fraction.push(d);
        break;
      }
      // A last digit of `radix` is a carry into the digits before it, and into the integer part
      // when every digit before it is the largest one.
      let end = fraction.length;
      let bump = false;
      if (__typeudon_number_text_at(fraction, end - 1) === radix) {
        end--;
        bump = true;
        while (bump && end > 0) {
          if (__typeudon_number_text_at(fraction, end - 1) + 1 === radix) end--;
          else break;
        }
        if (end === 0) {
          whole = __typeudon_number_text_addBig(whole, __typeudon_number_text_fromNumber(1));
          bump = false;
        }
      }
      while (!bump && end > 0 && __typeudon_number_text_at(fraction, end - 1) === 0) end--;
      for (let i = 0; i < end; i++) {
        const digit = __typeudon_number_text_at(fraction, i) + (bump && i === end - 1 ? 1 : 0);
        fractionText += DIGITS.slice(digit, digit + 1);
      }
    }
  }
  const text = __typeudon_number_radix_integer(whole, radix) + (fractionText.length > 0 ? `.${fractionText}` : "");
  return negative ? `-${text}` : text;
}

// The array `JSON.stringify` writes for an array of numbers: a number that is not finite
// is `null`, and the others are printed as the number printer prints them.
export function __typeudon_json_numbers(values: number[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: number | undefined = values[i];
    result +=
      value === (void 0) || value - value !== 0 ? "null" : __typeudon_number_text(value);
  }
  return `${result}]`;
}

// Not the plain-array helper: a null-holed array is a different type, so it cannot be passed there.
export function __typeudon_json_numbers_or_null(values: (number | null)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: number | null | undefined = values[i];
    result +=
      value === null || value === (void 0) || value - value !== 0
        ? "null"
        : __typeudon_number_text(value);
  }
  return `${result}]`;
}

// An array that may hold `undefined` as well is another representation, so it has its own helper;
// `JSON.stringify` writes both `null` and `undefined` as `null` inside an array.
export function __typeudon_json_numbers_nullable(values: (number | null | undefined)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: number | null | undefined = values[i];
    result +=
      value === null || value === (void 0) || value - value !== 0
        ? "null"
        : __typeudon_number_text(value);
  }
  return `${result}]`;
}

// An array of numbers that may hold `undefined` and never `null`: the unset presence flag is the
// `undefined`, which `JSON.stringify` writes as `null` inside an array, like a hole.
export function __typeudon_json_numbers_undefined(values: (number | undefined)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: number | undefined = values[i];
    result +=
      value === (void 0) || value - value !== 0 ? "null" : __typeudon_number_text(value);
  }
  return `${result}]`;
}

// The array `JSON.stringify` writes for an array of arrays of numbers.
export function __typeudon_json_number_rows(rows: number[][]): string {
  let result = "[";
  for (let i = 0; i < rows.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const row: number[] | undefined = rows[i];
    result += row === (void 0) ? "null" : __typeudon_json_numbers(row);
  }
  return `${result}]`;
}

// The array `JSON.stringify` writes for an array of arrays of arrays of numbers.
export function __typeudon_json_number_cubes(cubes: number[][][]): string {
  let result = "[";
  for (let i = 0; i < cubes.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const rows: number[][] | undefined = cubes[i];
    result += rows === (void 0) ? "null" : __typeudon_json_number_rows(rows);
  }
  return `${result}]`;
}

export function __typeudon_json_number_hypercubes(hypercubes: number[][][][]): string {
  let result = "[";
  for (let i = 0; i < hypercubes.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const cubes: number[][][] | undefined = hypercubes[i];
    result += cubes === (void 0) ? "null" : __typeudon_json_number_cubes(cubes);
  }
  return `${result}]`;
}

// The canonical decimal text of a finite integral Number. The caller supplies the ECMAScript
// relational threshold (floor or ceiling); no shortest round-trip formatting is involved.
export function __typeudon_number_integer_text(value: number): string {
  const negative = value < 0;
  const magnitude = negative ? -value : value;
  const text = __typeudon_number_text_decimal(__typeudon_number_text_fromNumber(magnitude));
  return negative ? "-" + text : text;
}
