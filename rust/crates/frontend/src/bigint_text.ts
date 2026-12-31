// Arbitrary-precision bigint arithmetic the backend calls for `+`, `-` and `*`. A bigint is
// held as canonical decimal text ("-" sign for negatives, no leading zeros, "0" never negative), and
// these functions compute on base-10 digit arrays, least significant first, so that no
// Number-to-text conversion or host parsing is needed. Why not limbs of 10^7: a digit array needs
// no conversion at the boundaries and the products stay far below 2^53. Every top-level name
// carries the reserved prefix; a project that also declares one fails as a duplicate declaration. The four entry points are exported only so that the unused-function pass keeps them.

// Digit vectors are dense and zero-extended for arithmetic on unequal lengths.
function __typeudon_bigint_at(values: number[], index: number): number {
  if (index < 0 || index >= values.length) return 0;
  return values[index] ?? 0;
}

function __typeudon_bigint_digits(text: string, start: number): number[] {
  const digits: number[] = [];
  for (let i = text.length - 1; i >= start; i--) {
    digits.push(text.charCodeAt(i) - 48);
  }
  // The magnitude of zero is the empty array, which every function below assumes.
  while (
    digits.length > 0 &&
    __typeudon_bigint_at(digits, digits.length - 1) === 0
  ) {
    digits.pop();
  }
  return digits;
}

function __typeudon_bigint_cmp(a: number[], b: number[]): number {
  if (a.length !== b.length) {
    return a.length < b.length ? -1 : 1;
  }
  for (let i = a.length - 1; i >= 0; i--) {
    const x = __typeudon_bigint_at(a, i);
    const y = __typeudon_bigint_at(b, i);
    if (x !== y) {
      return x < y ? -1 : 1;
    }
  }
  return 0;
}

function __typeudon_bigint_add_mag(a: number[], b: number[]): number[] {
  const out: number[] = [];
  let carry = 0;
  const n = a.length > b.length ? a.length : b.length;
  for (let i = 0; i < n; i++) {
    const x = __typeudon_bigint_at(a, i);
    const y = __typeudon_bigint_at(b, i);
    const v = x + y + carry;
    if (v >= 10) {
      out.push(v - 10);
      carry = 1;
    } else {
      out.push(v);
      carry = 0;
    }
  }
  if (carry > 0) {
    out.push(carry);
  }
  return out;
}

// a - b for |a| >= |b|, without leading zeros.
function __typeudon_bigint_sub_mag(a: number[], b: number[]): number[] {
  const out: number[] = [];
  let borrow = 0;
  for (let i = 0; i < a.length; i++) {
    let v = __typeudon_bigint_at(a, i) - __typeudon_bigint_at(b, i) - borrow;
    if (v < 0) {
      v += 10;
      borrow = 1;
    } else {
      borrow = 0;
    }
    out.push(v);
  }
  while (out.length > 0 && __typeudon_bigint_at(out, out.length - 1) === 0) {
    out.pop();
  }
  return out;
}

// One row of the schoolbook product: b * digit, shifted left by `shift` digits. Why rows added
// together instead of one in-place accumulator: the accumulator needs indexed writes, whose bounds
// the compiler cannot prove here, and a row is built with `push` alone.
function __typeudon_bigint_row(
  b: number[],
  digit: number,
  shift: number,
): number[] {
  const out: number[] = [];
  for (let i = 0; i < shift; i++) {
    out.push(0);
  }
  let carry = 0;
  for (let j = 0; j < b.length; j++) {
    const v = __typeudon_bigint_at(b, j) * digit + carry;
    carry = Math.floor(v / 10);
    out.push(v - carry * 10);
  }
  if (carry > 0) {
    out.push(carry);
  }
  return out;
}

function __typeudon_bigint_mul_mag(a: number[], b: number[]): number[] {
  let total: number[] = [];
  if (b.length === 0) {
    return total;
  }
  for (let i = 0; i < a.length; i++) {
    const digit = __typeudon_bigint_at(a, i);
    if (digit !== 0) {
      total = __typeudon_bigint_add_mag(
        total,
        __typeudon_bigint_row(b, digit, i),
      );
    }
  }
  return total;
}

// Schoolbook long division of magnitudes: the quotient or the remainder of a / b, b non-empty.
// Each step brings down the next digit of a and counts how often b fits (at most nine times).
function __typeudon_bigint_divmod_mag(
  a: number[],
  b: number[],
  wantRemainder: boolean,
): number[] {
  let remainder: number[] = [];
  const quotientMsb: number[] = [];
  for (let i = a.length - 1; i >= 0; i--) {
    remainder = [__typeudon_bigint_at(a, i)].concat(remainder);
    while (
      remainder.length > 0 &&
      __typeudon_bigint_at(remainder, remainder.length - 1) === 0
    ) {
      remainder.pop();
    }
    let count = 0;
    while (__typeudon_bigint_cmp(remainder, b) >= 0) {
      remainder = __typeudon_bigint_sub_mag(remainder, b);
      count++;
    }
    quotientMsb.push(count);
  }
  if (wantRemainder) {
    return remainder;
  }
  const quotient: number[] = [];
  for (let i = quotientMsb.length - 1; i >= 0; i--) {
    quotient.push(__typeudon_bigint_at(quotientMsb, i));
  }
  while (
    quotient.length > 0 &&
    __typeudon_bigint_at(quotient, quotient.length - 1) === 0
  ) {
    quotient.pop();
  }
  return quotient;
}

function __typeudon_bigint_text(
  negative: boolean,
  magnitude: number[],
): string {
  if (magnitude.length === 0) {
    return "0";
  }
  let text = negative ? "-" : "";
  for (let i = magnitude.length - 1; i >= 0; i--) {
    text += String.fromCharCode(48 + __typeudon_bigint_at(magnitude, i));
  }
  return text;
}

function __typeudon_bigint_signed_add(
  leftNegative: boolean,
  a: number[],
  rightNegative: boolean,
  b: number[],
): string {
  if (leftNegative === rightNegative) {
    return __typeudon_bigint_text(
      leftNegative,
      __typeudon_bigint_add_mag(a, b),
    );
  }
  const order = __typeudon_bigint_cmp(a, b);
  if (order === 0) {
    return "0";
  }
  return order > 0
    ? __typeudon_bigint_text(leftNegative, __typeudon_bigint_sub_mag(a, b))
    : __typeudon_bigint_text(rightNegative, __typeudon_bigint_sub_mag(b, a));
}

// The value of a canonical bigint text of at most 15 characters, which is exact in a double: the
// sum or difference of two of them stays below 2 ** 53. Why a loop over the whole string: the
// analysis proves the index of a character read only inside the bounds of such a loop.
function __typeudon_bigint_small(text: string): number {
  let n = 0;
  let negative = false;
  for (let i = 0; i < text.length; i++) {
    const code = text.charCodeAt(i);
    if (code === 45) {
      negative = true;
    } else {
      n = n * 10 + (code - 48);
    }
  }
  return negative ? -n : n;
}

// The canonical text of a safe integer. Why not `${v}`: that links the general number printer,
// which costs far more instructions than these digits.
function __typeudon_bigint_small_text(v: number): string {
  if (v === 0) {
    return "0";
  }
  let m = v < 0 ? -v : v;
  let text = "";
  while (m > 0) {
    const q = Math.floor(m / 10);
    text = String.fromCharCode(48 + (m - q * 10)) + text;
    m = q;
  }
  return v < 0 ? "-" + text : text;
}

export function __typeudon_bigint_add(x: string, y: string): string {
  if (x.length < 16 && y.length < 16) {
    return __typeudon_bigint_small_text(
      __typeudon_bigint_small(x) + __typeudon_bigint_small(y),
    );
  }
  const leftNegative = x.charCodeAt(0) === 45;
  const rightNegative = y.charCodeAt(0) === 45;
  return __typeudon_bigint_signed_add(
    leftNegative,
    __typeudon_bigint_digits(x, leftNegative ? 1 : 0),
    rightNegative,
    __typeudon_bigint_digits(y, rightNegative ? 1 : 0),
  );
}

export function __typeudon_bigint_sub(x: string, y: string): string {
  if (x.length < 16 && y.length < 16) {
    return __typeudon_bigint_small_text(
      __typeudon_bigint_small(x) - __typeudon_bigint_small(y),
    );
  }
  const leftNegative = x.charCodeAt(0) === 45;
  const rightNegative = y.charCodeAt(0) === 45;
  return __typeudon_bigint_signed_add(
    leftNegative,
    __typeudon_bigint_digits(x, leftNegative ? 1 : 0),
    !rightNegative,
    __typeudon_bigint_digits(y, rightNegative ? 1 : 0),
  );
}

export function __typeudon_bigint_mul(x: string, y: string): string {
  const leftNegative = x.charCodeAt(0) === 45;
  const rightNegative = y.charCodeAt(0) === 45;
  return __typeudon_bigint_text(
    leftNegative !== rightNegative,
    __typeudon_bigint_mul_mag(
      __typeudon_bigint_digits(x, leftNegative ? 1 : 0),
      __typeudon_bigint_digits(y, rightNegative ? 1 : 0),
    ),
  );
}

export function __typeudon_bigint_neg(x: string): string {
  if (x === "0") {
    return "0";
  }
  return x.charCodeAt(0) === 45 ? x.substring(1) : `-${x}`;
}

// Node truncates the quotient toward zero and gives the remainder the dividend's sign. A zero
// divisor is a RangeError there and these functions cannot raise one, so the backend calls them
// only with a divisor it has proved non-zero.
export function __typeudon_bigint_div(x: string, y: string): string {
  const leftNegative = x.charCodeAt(0) === 45;
  const rightNegative = y.charCodeAt(0) === 45;
  const divisor = __typeudon_bigint_digits(y, rightNegative ? 1 : 0);
  return __typeudon_bigint_text(
    leftNegative !== rightNegative,
    __typeudon_bigint_divmod_mag(
      __typeudon_bigint_digits(x, leftNegative ? 1 : 0),
      divisor,
      false,
    ),
  );
}

export function __typeudon_bigint_rem(x: string, y: string): string {
  const leftNegative = x.charCodeAt(0) === 45;
  const rightNegative = y.charCodeAt(0) === 45;
  const divisor = __typeudon_bigint_digits(y, rightNegative ? 1 : 0);
  return __typeudon_bigint_text(
    leftNegative,
    __typeudon_bigint_divmod_mag(
      __typeudon_bigint_digits(x, leftNegative ? 1 : 0),
      divisor,
      true,
    ),
  );
}

// x ** e by repeated squaring. Why a number and not the text the public function takes: the loop halves the exponent, which text cannot do without the long division that a count of at most 2 ** 53 does not need.
function __typeudon_bigint_pow_places(x: string, e: number): string {
  let result = "1";
  let base = x;
  let n = e;
  while (n > 0) {
    if (n % 2 === 1) {
      result = __typeudon_bigint_mul(result, base);
    }
    n = Math.floor(n / 2);
    if (n > 0) {
      base = __typeudon_bigint_mul(base, base);
    }
  }
  return result;
}

// x ** e for an exponent given as the canonical decimal text of a non-negative bigint, which the
// backend has proved (a negative one is a RangeError in Node, raised by the check in front of
// the statement). The bases 0, 1 and -1 have a result for any exponent, which depends only on the
// last digit of its text, so they do not read it as a number that loses its parity past 2 ** 53;
// any other base with such an exponent exhausts the VM where Node throws a RangeError.
export function __typeudon_bigint_pow(x: string, e: string): string {
  let last = 0;
  for (let i = 0; i < e.length; i++) {
    last = e.charCodeAt(i) - 48;
  }
  if (e === "0") {
    return "1";
  }
  if (x === "0" || x === "1") {
    return x;
  }
  if (x === "-1") {
    return last % 2 === 0 ? "1" : "-1";
  }
  return __typeudon_bigint_pow_places(x, __typeudon_bigint_places(e));
}

// x << n and x >> n for a shift count given as the canonical text of a bigint of any size, which
// is how the backend passes a literal, a proved count and an unproved one alike. A negative count
// shifts the other way. A left shift is a product with 2 ** n; a right shift is the quotient
// rounded toward negative infinity, so a negative value with a remainder goes one further down
// than the truncating division.
function __typeudon_bigint_shl_places(x: string, n: number): string {
  return __typeudon_bigint_mul(x, __typeudon_bigint_pow_places("2", n));
}

function __typeudon_bigint_shr_places(x: string, n: number): string {
  const divisor = __typeudon_bigint_pow_places("2", n);
  const quotient = __typeudon_bigint_div(x, divisor);
  if (x.charCodeAt(0) === 45 && __typeudon_bigint_rem(x, divisor) !== "0") {
    return __typeudon_bigint_sub(quotient, "1");
  }
  return quotient;
}

// The number that the digits of `text` read as, a leading minus sign ignored, which is exact up to
// 2 ** 53 and only grows beyond it: a count that large is past the length of any value that can
// be held. Why no start index: the analysis proves the index of a character read only inside the
// bounds of a loop over the whole string.
function __typeudon_bigint_places(text: string): number {
  let n = 0;
  for (let i = 0; i < text.length; i++) {
    const code = text.charCodeAt(i);
    if (code !== 45) {
      n = n * 10 + (code - 48);
    }
  }
  return n;
}

function __typeudon_bigint_shift(x: string, n: string, left: boolean): string {
  const negative = n.charCodeAt(0) === 45;
  const places = __typeudon_bigint_places(n);
  if (left !== negative) {
    if (x === "0") {
      return "0";
    }
    return __typeudon_bigint_shl_places(x, places);
  }
  // A value of L decimal digits has fewer than 4 * L bits, so shifting it right by that many
  // places or more leaves only its sign.
  if (places > 4 * x.length) {
    return x.charCodeAt(0) === 45 ? "-1" : "0";
  }
  return __typeudon_bigint_shr_places(x, places);
}

export function __typeudon_bigint_shl(x: string, n: string): string {
  return __typeudon_bigint_shift(x, n, true);
}

export function __typeudon_bigint_shr(x: string, n: string): string {
  return __typeudon_bigint_shift(x, n, false);
}

export function __typeudon_bigint_not(x: string): string {
  return __typeudon_bigint_sub(__typeudon_bigint_neg(x), "1");
}

// The limbs of a non-negative value, 24 bits each, least significant first, by dividing its digit
// array by 2^24 until it is empty. Why 24 bits: the carry stays below 2^24, so carry * 10 + digit
// is below 10 * 2^24 and each quotient is a single decimal digit, and a limb is a 32-bit-safe
// integer for the bitwise operators.
function __typeudon_bigint_limbs(text: string): number[] {
  let digits = __typeudon_bigint_digits(text, 0);
  const limbs: number[] = [];
  while (digits.length > 0) {
    const quotientMsb: number[] = [];
    let carry = 0;
    for (let i = digits.length - 1; i >= 0; i--) {
      const value = carry * 10 + __typeudon_bigint_at(digits, i);
      const quotient = Math.floor(value / 16777216);
      quotientMsb.push(quotient);
      carry = value - quotient * 16777216;
    }
    limbs.push(carry);
    const next: number[] = [];
    let leading = true;
    for (let i = 0; i < quotientMsb.length; i++) {
      const digit = __typeudon_bigint_at(quotientMsb, i);
      if (leading && digit === 0) {
        continue;
      }
      leading = false;
      next.push(digit);
    }
    digits = [];
    for (let i = next.length - 1; i >= 0; i--) {
      digits.push(__typeudon_bigint_at(next, i));
    }
  }
  return limbs;
}

// The decimal text of limbs of 24 bits, least significant first: each step multiplies the digit
// array by 2^24 and adds the next limb from the top.
function __typeudon_bigint_from_limbs(limbs: number[]): string {
  const magnitude: number[] = [];
  for (let i = limbs.length - 1; i >= 0; i--) {
    let carry = __typeudon_bigint_at(limbs, i);
    for (let k = 0; k < magnitude.length; k++) {
      const value = __typeudon_bigint_at(magnitude, k) * 16777216 + carry;
      carry = Math.floor(value / 10);
      magnitude[k] = value - carry * 10;
    }
    while (carry > 0) {
      const rest = Math.floor(carry / 10);
      magnitude.push(carry - rest * 10);
      carry = rest;
    }
  }
  return __typeudon_bigint_text(false, magnitude);
}

// a & b, a | b (operation 1) or a ^ b (operation 2) of two non-negative values.
function __typeudon_bigint_bitwise_nonnegative(
  a: string,
  b: string,
  operation: number,
): string {
  const x = __typeudon_bigint_limbs(a);
  const y = __typeudon_bigint_limbs(b);
  const length = x.length > y.length ? x.length : y.length;
  const out: number[] = [];
  for (let i = 0; i < length; i++) {
    const p = __typeudon_bigint_at(x, i);
    const q = __typeudon_bigint_at(y, i);
    if (operation === 0) {
      out.push(p & q);
    } else if (operation === 1) {
      out.push(p | q);
    } else {
      out.push(p ^ q);
    }
  }
  return __typeudon_bigint_from_limbs(out);
}

function __typeudon_bigint_negative(x: string): boolean {
  return x.charCodeAt(0) === 45;
}

// Negative values read as infinitely sign-extended two's complement, so each case is reduced to
// non-negative operands with ~m = -m - 1 and De Morgan: a & b = b - (b & ~a) when only a is
// negative, ~(~a | ~b) when both are, and so on.
export function __typeudon_bigint_and(a: string, b: string): string {
  const aNegative = __typeudon_bigint_negative(a);
  const bNegative = __typeudon_bigint_negative(b);
  if (!aNegative && !bNegative) {
    return __typeudon_bigint_bitwise_nonnegative(a, b, 0);
  }
  if (aNegative && bNegative) {
    return __typeudon_bigint_not(
      __typeudon_bigint_bitwise_nonnegative(
        __typeudon_bigint_not(a),
        __typeudon_bigint_not(b),
        1,
      ),
    );
  }
  const negative = aNegative ? a : b;
  const plain = aNegative ? b : a;
  return __typeudon_bigint_sub(
    plain,
    __typeudon_bigint_bitwise_nonnegative(
      plain,
      __typeudon_bigint_not(negative),
      0,
    ),
  );
}

export function __typeudon_bigint_or(a: string, b: string): string {
  const aNegative = __typeudon_bigint_negative(a);
  const bNegative = __typeudon_bigint_negative(b);
  if (!aNegative && !bNegative) {
    return __typeudon_bigint_bitwise_nonnegative(a, b, 1);
  }
  if (aNegative && bNegative) {
    return __typeudon_bigint_not(
      __typeudon_bigint_bitwise_nonnegative(
        __typeudon_bigint_not(a),
        __typeudon_bigint_not(b),
        0,
      ),
    );
  }
  const negative = aNegative ? a : b;
  const plain = aNegative ? b : a;
  const complement = __typeudon_bigint_not(negative);
  return __typeudon_bigint_not(
    __typeudon_bigint_sub(
      complement,
      __typeudon_bigint_bitwise_nonnegative(complement, plain, 0),
    ),
  );
}

export function __typeudon_bigint_xor(a: string, b: string): string {
  const aNegative = __typeudon_bigint_negative(a);
  const bNegative = __typeudon_bigint_negative(b);
  if (!aNegative && !bNegative) {
    return __typeudon_bigint_bitwise_nonnegative(a, b, 2);
  }
  if (aNegative && bNegative) {
    return __typeudon_bigint_bitwise_nonnegative(
      __typeudon_bigint_not(a),
      __typeudon_bigint_not(b),
      2,
    );
  }
  const negative = aNegative ? a : b;
  const plain = aNegative ? b : a;
  return __typeudon_bigint_not(
    __typeudon_bigint_bitwise_nonnegative(
      __typeudon_bigint_not(negative),
      plain,
      2,
    ),
  );
}
