// The string helper for `JSON.stringify` of a string: the text between quotes with the
// escapes JSON.stringify writes. `"` and `\` are escaped, the control characters below U+0020
// are `\b \t \n \f \r` or `\u00xx`, and a lone surrogate is `\udxxx` (well-formed
// JSON.stringify), so a surrogate pair stays as it is. Hex digits are lower case.
export function __typeudon_json_string(text: string): string {
  const digits = "0123456789abcdef";
  let result = '"';
  for (let i = 0; i < text.length; i++) {
    const unit = text.charCodeAt(i);
    if (unit === 34) {
      result += '\\"';
    } else if (unit === 92) {
      result += "\\\\";
    } else if (unit === 8) {
      result += "\\b";
    } else if (unit === 9) {
      result += "\\t";
    } else if (unit === 10) {
      result += "\\n";
    } else if (unit === 12) {
      result += "\\f";
    } else if (unit === 13) {
      result += "\\r";
    } else if (unit < 32) {
      result += `\\u00${digits.charAt(unit >> 4)}${digits.charAt(unit & 15)}`;
    } else if (unit >= 0xd800 && unit <= 0xdbff) {
      const next = i + 1 < text.length ? text.charCodeAt(i + 1) : 0;
      if (next >= 0xdc00 && next <= 0xdfff) {
        result += text.charAt(i) + text.charAt(i + 1);
        i++;
      } else {
        result +=
          "\\u" +
          digits.charAt(unit >> 12) +
          digits.charAt((unit >> 8) & 15) +
          digits.charAt((unit >> 4) & 15) +
          digits.charAt(unit & 15);
      }
    } else if (unit >= 0xdc00 && unit <= 0xdfff) {
      result +=
        "\\u" +
        digits.charAt(unit >> 12) +
        digits.charAt((unit >> 8) & 15) +
        digits.charAt((unit >> 4) & 15) +
        digits.charAt(unit & 15);
    } else {
      result += text.charAt(i);
    }
  }
  return `${result}"`;
}
// The string helper the backend calls for `[...text]`. An element is a code point, which
// the `for...of` over a string yields: a high surrogate and the low one that follows are one
// element, and any other unit is one alone. The entry point is exported only so that the
// unused-function pass keeps it, as with the bigint helpers.
export function __typeudon_string_chars(text: string): string[] {
  const chars: string[] = [];
  for (const ch of text) {
    chars.push(ch);
  }
  return chars;
}

// The arrays `JSON.stringify` writes for an array of booleans and of strings: the
// elements joined by commas between brackets. Their elements are never `undefined`, which an
// array writes as `null`, because the element type is not nullable.
// `text.padStart(length, fill)` and `text.padEnd(length, fill)`: the text with `fill`
// repeated and cut at the right length added at the start (or the end), when `length` is more than
// the text's own. A length that is NaN or not above it, and an empty fill, leave the text as it
// is, as the specification says; a length past the longest string Node builds is a RangeError.
export function __typeudon_string_pad(
  text: string,
  length: number,
  fill: string,
  atStart: boolean,
): string {
  if (!(length > text.length) || fill.length === 0) {
    return text;
  }
  // The longest string V8 builds is 2 ** 29 - 24 units; past it Node throws, and an infinite
  // length would otherwise never finish. This is the limit the Node oracle has, not the VM's own.
  if (length > 536870888) {
    throw new RangeError("Invalid string length");
  }
  const missing = Math.floor(length) - text.length;
  let padding = "";
  while (padding.length < missing) {
    padding += fill;
  }
  padding = padding.slice(0, missing);
  return atStart ? padding + text : text + padding;
}

export function __typeudon_json_booleans(values: boolean[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: boolean | undefined = values[i];
    result += value === (void 0) ? "null" : value ? "true" : "false";
  }
  return `${result}]`;
}

export function __typeudon_json_strings(values: string[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: string | undefined = values[i];
    result += value === (void 0) ? "null" : __typeudon_json_string(value);
  }
  return `${result}]`;
}

// Not the plain-array helpers: a null-holed array is a different type, so it cannot be passed there.
export function __typeudon_json_booleans_or_null(values: (boolean | null)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: boolean | null | undefined = values[i];
    if (value === null || value === (void 0)) {
      result += "null";
    } else if (value) {
      result += "true";
    } else {
      result += "false";
    }
  }
  return `${result}]`;
}

export function __typeudon_json_strings_or_null(values: (string | null)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: string | null | undefined = values[i];
    if (value === null || value === (void 0)) {
      result += "null";
    } else {
      // `value` is already non-null here; the call argument check does not use that narrowing.
      result += __typeudon_json_string(value ?? "");
    }
  }
  return `${result}]`;
}

export function __typeudon_json_booleans_nullable(values: (boolean | null | undefined)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: boolean | null | undefined = values[i];
    if (value === null || value === (void 0)) {
      result += "null";
    } else if (value) {
      result += "true";
    } else {
      result += "false";
    }
  }
  return `${result}]`;
}

export function __typeudon_json_strings_nullable(values: (string | null | undefined)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value = values[i];
    if (value === null || value === (void 0)) {
      result += "null";
    } else {
      result += __typeudon_json_string(value);
    }
  }
  return `${result}]`;
}

export function __typeudon_json_booleans_undefined(values: (boolean | undefined)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value: boolean | undefined = values[i];
    if (value === (void 0)) {
      result += "null";
    } else if (value) {
      result += "true";
    } else {
      result += "false";
    }
  }
  return `${result}]`;
}

export function __typeudon_json_strings_undefined(values: (string | undefined)[]): string {
  let result = "[";
  const length = values.length;
  for (let i = 0; i < length; i++) {
    if (i > 0) {
      result += ",";
    }
    const value = values[i];
    if (value === (void 0)) {
      result += "null";
    } else {
      result += __typeudon_json_string(value);
    }
  }
  return `${result}]`;
}

// The arrays `JSON.stringify` writes for an array of arrays of booleans and of strings.
export function __typeudon_json_boolean_rows(rows: boolean[][]): string {
  let result = "[";
  for (let i = 0; i < rows.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const row: boolean[] | undefined = rows[i];
    result += row === (void 0) ? "null" : __typeudon_json_booleans(row);
  }
  return `${result}]`;
}

// The arrays `JSON.stringify` writes for an array of arrays of arrays of booleans and of strings.
export function __typeudon_json_boolean_cubes(cubes: boolean[][][]): string {
  let result = "[";
  for (let i = 0; i < cubes.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const rows: boolean[][] | undefined = cubes[i];
    result += rows === (void 0) ? "null" : __typeudon_json_boolean_rows(rows);
  }
  return `${result}]`;
}

export function __typeudon_json_string_cubes(cubes: string[][][]): string {
  let result = "[";
  for (let i = 0; i < cubes.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const rows: string[][] | undefined = cubes[i];
    result += rows === (void 0) ? "null" : __typeudon_json_string_rows(rows);
  }
  return `${result}]`;
}

export function __typeudon_json_boolean_hypercubes(hypercubes: boolean[][][][]): string {
  let result = "[";
  for (let i = 0; i < hypercubes.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const cubes: boolean[][][] | undefined = hypercubes[i];
    result += cubes === (void 0) ? "null" : __typeudon_json_boolean_cubes(cubes);
  }
  return `${result}]`;
}

export function __typeudon_json_string_hypercubes(hypercubes: string[][][][]): string {
  let result = "[";
  for (let i = 0; i < hypercubes.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const cubes: string[][][] | undefined = hypercubes[i];
    result += cubes === (void 0) ? "null" : __typeudon_json_string_cubes(cubes);
  }
  return `${result}]`;
}

export function __typeudon_json_string_rows(rows: string[][]): string {
  let result = "[";
  for (let i = 0; i < rows.length; i++) {
    if (i > 0) {
      result += ",";
    }
    const row: string[] | undefined = rows[i];
    result += row === (void 0) ? "null" : __typeudon_json_strings(row);
  }
  return `${result}]`;
}

// The position a relative `index` names in `length` items, not clamped. A call of it is lowered to
// the backend's conversion of position arguments, so this body is never run.
export function __typeudon_relative_position(index: number, length: number): number {
  return 0;
}

// `xs.at(index)`, one function per element kind because the helper source has no
// generics: the element at `index` counted from the end when it is negative, `undefined` outside
// the array (an infinite index lands outside it).
export function __typeudon_array_at_numbers(xs: number[], index: number): number | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}
export function __typeudon_array_at_strings(xs: string[], index: number): string | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}
export function __typeudon_array_at_booleans(xs: boolean[], index: number): boolean | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}

// The same for an array whose elements may be `null` (`T | null`, the null-hole representation)
// and for one whose elements may be `null` or `undefined` (the nullable representation): the
// parameter type must be the receiver's own representation, and one function cannot take both.
export function __typeudon_array_at_null_numbers(xs: (number | null)[], index: number): number | null | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}
export function __typeudon_array_at_null_strings(xs: (string | null)[], index: number): string | null | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}
export function __typeudon_array_at_null_booleans(xs: (boolean | null)[], index: number): boolean | null | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}
export function __typeudon_array_at_nullable_numbers(xs: (number | null | undefined)[], index: number): number | null | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}
export function __typeudon_array_at_nullable_strings(xs: (string | null | undefined)[], index: number): string | null | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}
export function __typeudon_array_at_nullable_booleans(xs: (boolean | null | undefined)[], index: number): boolean | null | undefined {
  const at = __typeudon_relative_position(index, xs.length);
  if (at < 0 || at >= xs.length) {
    return (void 0);
  }
  return xs[at];
}

// The text a `replace` or `replaceAll` match of `search` at `found` in `text` is replaced with: the
// replacement with its `$$`, `$&`, `` $` `` and `$'` expanded. Why only these four: a string
// pattern has no groups, so `$1` and `$<name>` are plain text.
export function __typeudon_string_substitute(
  text: string,
  search: string,
  found: number,
  replacement: string,
): string {
  let result = "";
  let index = 0;
  while (index < replacement.length) {
    const unit = replacement.charAt(index);
    const next = index + 1 < replacement.length ? replacement.charAt(index + 1) : "";
    if (unit === "$" && next === "$") {
      result += "$";
      index += 2;
    } else if (unit === "$" && next === "&") {
      result += search;
      index += 2;
    } else if (unit === "$" && next === "`") {
      result += text.slice(0, found);
      index += 2;
    } else if (unit === "$" && next === "'") {
      result += text.slice(found + search.length);
      index += 2;
    } else {
      result += unit;
      index += 1;
    }
  }
  return result;
}

// `text.replace(search, replacement)` over strings: the first match only, which an empty `search`
// has at the start.
export function __typeudon_string_replace(
  text: string,
  search: string,
  replacement: string,
): string {
  const found = text.indexOf(search);
  if (found < 0) {
    return text;
  }
  // Only a `$` makes the replacement anything but itself.
  const inserted =
    replacement.indexOf("$") < 0
      ? replacement
      : __typeudon_string_substitute(text, search, found, replacement);
  return text.slice(0, found) + inserted + text.slice(found + search.length);
}

// `Object.is(a, b)` of two numbers (SameValue): `NaN` is the same as `NaN`, and `+0` is not `-0`,
// which the sign of the reciprocal tells apart.
export function __typeudon_object_is_number(a: number, b: number): boolean {
  if (a === b) {
    return a !== 0 || 1 / a === 1 / b;
  }
  return a !== a && b !== b;
}

// `text.replaceAll(search, replacement)` over strings.
export function __typeudon_string_replace_all(
  text: string,
  search: string,
  replacement: string,
): string {
  let result = "";
  let from = 0;
  let at = 0;
  while (at <= text.length) {
    const found = text.indexOf(search, at);
    if (found < 0) {
      break;
    }
    result += text.slice(from, found);
    result += __typeudon_string_substitute(text, search, found, replacement);
    from = found + search.length;
    at = search.length === 0 ? found + 1 : from;
  }
  result += text.slice(from);
  return result;
}

// `xs.flat()`. Why one function per element kind: the helper source has no generics. Why
// no depth: a deeper flattening needs a result type the checker's nesting does not represent.
// Why `forEach`: like `flat` it skips a hole and visits a stored `undefined`, and it is refused
// where the program may have stored one.
export function __typeudon_array_flat_numbers(xs: number[][]): number[] {
  const result: number[] = [];
  for (const inner of xs) {
    inner.forEach((value) => {
      result.push(value);
    });
  }
  return result;
}
export function __typeudon_array_flat_strings(xs: string[][]): string[] {
  const result: string[] = [];
  for (const inner of xs) {
    inner.forEach((value) => {
      result.push(value);
    });
  }
  return result;
}
export function __typeudon_array_flat_booleans(xs: boolean[][]): boolean[] {
  const result: boolean[] = [];
  for (const inner of xs) {
    inner.forEach((value) => {
      result.push(value);
    });
  }
  return result;
}

// `String.fromCodePoint(code)` of one argument: an integer from 0 to 0x10FFFF, else a RangeError,
// built from one or two UTF-16 units. Why one argument only: Node converts and validates every
// argument before any is combined, so one call per argument would validate the second after the
// first was used.
export function __typeudon_string_from_code_point(code: number): string {
  if (!(code >= 0 && code <= 1114111 && Math.floor(code) === code)) {
    throw new RangeError("Invalid code point " + code);
  }
  if (code <= 65535) {
    return String.fromCharCode(code);
  }
  const offset = code - 65536;
  return (
    String.fromCharCode(55296 + Math.floor(offset / 1024)) +
    String.fromCharCode(56320 + (offset % 1024))
  );
}

// `String.fromCharCode(...codes)`: a hole of the spread array is `undefined`, which converts to
// code 0 as Node does.
export function __typeudon_string_from_char_codes(codes: readonly number[]): string {
  let text = "";
  for (let i = 0; i < codes.length; i++) {
    text += String.fromCharCode(codes[i] ?? 0);
  }
  return text;
}
