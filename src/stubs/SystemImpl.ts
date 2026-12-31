/**
 * The arithmetic behind `System.Convert`, `System.Int32.Parse` and `System.BitConverter`, with the .NET semantics
 * of the public documentation: a conversion to an integer type is checked, a floating-point operand
 * rounds half to even first, and NaN, an infinity or an out-of-range value throws an overflow error.
 */
import { roundBigintToBinary32 } from "./BigintBinary32.js";
import { isUint8Array, nativeTypedArrayLength } from "./NativeTypedArray.js";
import { roundHalfEven } from "./RoundHalfEven.js";

export type Operand = number | bigint | string;

export interface IntegerTarget {
  min: bigint;
  max: bigint;
}

export const INT32: IntegerTarget = { min: -(2n ** 31n), max: 2n ** 31n - 1n };
export const UINT32: IntegerTarget = { min: 0n, max: 2n ** 32n - 1n };
export const INT64: IntegerTarget = { min: -(2n ** 63n), max: 2n ** 63n - 1n };
export const UINT64: IntegerTarget = { min: 0n, max: 2n ** 64n - 1n };

function overflow(): Error {
  return new Error("System.OverflowException: conversion overflow");
}

export function toInteger(value: Operand, target: IntegerTarget): bigint {
  let integer: bigint;
  if (typeof value === "string") {
    integer = BigInt(value.charCodeAt(0));
  } else if (typeof value === "bigint") {
    integer = value;
  } else {
    if (!Number.isFinite(value)) {
      throw overflow();
    }
    const rounded = roundHalfEven(value);
    if (rounded < -(2 ** 63) || rounded >= 2 ** 64) {
      throw overflow();
    }
    integer = BigInt(rounded);
  }
  if (integer < target.min || integer > target.max) {
    throw overflow();
  }
  return integer;
}

/** A 64-bit integer as the nearest single, rounded once (a detour through a double can round twice). */
export function bigintToSingle(value: bigint): number {
  return roundBigintToBinary32(value, true);
}

export function toSingle(value: Operand): number {
  if (typeof value === "string") {
    return value.charCodeAt(0);
  }
  return typeof value === "bigint" ? bigintToSingle(value) : Math.fround(value);
}

export function toDouble(value: Operand): number {
  if (typeof value === "string") {
    return value.charCodeAt(0);
  }
  return typeof value === "bigint" ? Number(value) : value;
}

export function toBoolean(value: number | bigint): boolean {
  return typeof value === "bigint" ? value !== 0n : value !== 0;
}

/** `Int32.Parse(string)`: optional surrounding white space and sign, decimal digits only, in the Int32 range. */
export function parseInt32(text: string): bigint {
  const match = /^[\t\n\v\f\r ]*([+-]?)(\d+)[\t\n\v\f\r ]*$/.exec(text);
  if (!match) {
    throw new Error(
      text.trim() === ""
        ? "System.FormatException: the text is empty or blank, so it is not an Int32"
        : "System.FormatException: the text is not a valid Int32",
    );
  }
  const value = BigInt(match[2] as string);
  const signed = match[1] === "-" ? -value : value;
  if (signed < INT32.min || signed > INT32.max) {
    throw new Error("System.OverflowException: value out of the Int32 range");
  }
  return signed;
}

/** A CLR exception: `name` is its class, so a caller can tell one from another. */
export function clrError(name: string, detail: string): Error {
  const error = new Error(`System.${name}: ${detail}`);
  error.name = name;
  return error;
}

/**
 * `BitConverter.To*(bytes, index)`: little-endian, `width` bytes from `index`. The CLR tells the start index apart
 * from what is left of the array: a null array is an ArgumentNullException, a start outside the array an
 * ArgumentOutOfRangeException, and a valid start with too few bytes after it an ArgumentException.
 */
export function readLittleEndian(
  bytes: ArrayLike<number> | null,
  index: bigint,
  width: number,
): bigint {
  if (bytes === null) {
    throw clrError("ArgumentNullException", "value");
  }
  // A genuine native byte view has an observable physical extent, not a user-supplied length.
  const physicalLength = isUint8Array(bytes)
    ? nativeTypedArrayLength(bytes)
    : undefined;
  if (index < 0n || index >= BigInt(physicalLength ?? bytes.length)) {
    throw clrError("ArgumentOutOfRangeException", "startIndex");
  }
  const start = Number(index);
  if (start > (physicalLength ?? bytes.length) - width) {
    throw clrError("ArgumentException", "destination array is not long enough");
  }
  let value = 0n;
  for (let i = width - 1; i >= 0; i--) {
    value = (value << 8n) | BigInt((bytes[start + i] as number) & 0xff);
  }
  return value;
}

export function signed32(value: bigint): bigint {
  return BigInt.asIntN(32, value);
}
