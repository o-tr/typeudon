import type { UdonArray } from "./ArrayTypes.js";
import { systemMathPow } from "./MathImpl.js";
import {
  createNullableReferenceSlots,
  getReferenceSlot,
  referenceSlotsLength,
  setReferenceSlot,
} from "./NativeReferenceArray.js";
import { formatNumber } from "./NumberFormat.js";
import {
  clrError,
  INT32,
  INT64,
  parseInt32,
  readLittleEndian,
  signed32,
  toBoolean,
  toDouble,
  toInteger,
  toSingle,
  UINT32,
  UINT64,
} from "./SystemImpl.js";
import { UdonExtern, UdonStub } from "./UdonDecorators.js";
import type {
  UdonByte,
  UdonChar,
  UdonDouble,
  UdonFloat,
  UdonInt,
  UdonLong,
  UdonUInt,
  UdonULong,
} from "./UdonTypes.js";

// A JavaScript array is not this array: `string[]` in C# has a fixed length, starts with every slot null and faults
// on an index outside it, so it is a class of its own, as `VRCPlayerApiArray` is.
@UdonStub("System.String[]")
export class StringArray {
  readonly #slots: (string | null)[];

  constructor(length: UdonInt) {
    this.#slots = createNullableReferenceSlots<string>(length);
  }

  get Length(): UdonInt {
    return referenceSlotsLength(this.#slots);
  }

  Get(index: UdonInt): string | null {
    return getReferenceSlot(this.#slots, index);
  }

  Set(index: UdonInt, value: string | null): void {
    setReferenceSlot(this.#slots, index, value);
  }
}

/** Every non-overlapping match from the left; split and join keep a "$" in the replacement literal. */
function replaceLiteral(
  text: string,
  oldValue: string,
  newValue: string,
): string {
  if (oldValue === "") {
    throw clrError("ArgumentException", "oldValue is empty");
  }
  return text.split(oldValue).join(newValue);
}

/** Validate an exact UTF-16 code-unit range before converting its positions to number. */
function checkStringRange(text: string, start: UdonInt, length: UdonInt): void {
  if (start < 0n || length < 0n || start + length > BigInt(text.length)) {
    throw clrError("ArgumentOutOfRangeException", "length");
  }
}

// The string parameters here and in SystemStringOps are not null-checked: a null string cannot be written in a
// program the compiler accepts (a `null!` field initializer and an uninitialised field are both refused), so .NET's
// null cases (Append and Insert do nothing, Replace(null, ...) throws ArgumentNullException) have no Unity log to match.
@UdonStub("System.Text.StringBuilder")
export class StringBuilder {
  /** A string is immutable, so what ToString returned never changes under a later edit. */
  #text: string;

  constructor();
  constructor(value: string);
  constructor(value?: string) {
    this.#text = value ?? "";
  }

  Append(value: string): StringBuilder;
  Append(value: number): StringBuilder;
  Append(value: UdonInt): StringBuilder;
  Append(value: UdonFloat): StringBuilder;
  Append(value: UdonDouble): StringBuilder;
  Append(value: boolean): StringBuilder;
  Append(
    value: string | number | UdonInt | UdonFloat | UdonDouble | boolean,
  ): StringBuilder {
    if (typeof value === "string") {
      this.#text += value;
    } else if (typeof value === "boolean") {
      this.#text += value ? "True" : "False";
    } else if (typeof value === "bigint") {
      this.#text += value.toString();
    } else {
      this.#text += formatNumber(value);
    }
    return this;
  }

  ToString(): string {
    return this.#text;
  }

  @UdonExtern("Length")
  get length(): UdonInt {
    return BigInt(this.#text.length) as UdonInt;
  }

  /** Shrinks, or grows with NUL characters. */
  set length(value: UdonInt) {
    if (value < 0n) {
      throw clrError("ArgumentOutOfRangeException", "length");
    }
    const length = Number(value);
    this.#text =
      length <= this.#text.length
        ? this.#text.slice(0, length)
        : this.#text.padEnd(length, "\0");
  }

  Clear(): StringBuilder {
    this.#text = "";
    return this;
  }

  Insert(index: UdonInt, value: string): StringBuilder {
    if (index < 0n || index > BigInt(this.#text.length)) {
      throw clrError("ArgumentOutOfRangeException", "index");
    }
    const at = Number(index);
    this.#text = this.#text.slice(0, at) + value + this.#text.slice(at);
    return this;
  }

  Remove(startIndex: UdonInt, length: UdonInt): StringBuilder {
    checkStringRange(this.#text, startIndex, length);
    const start = Number(startIndex);
    this.#text =
      this.#text.slice(0, start) + this.#text.slice(start + Number(length));
    return this;
  }

  /** Every non-overlapping match from the left; split and join keep a "$" in the replacement literal. */
  Replace(oldValue: string, newValue: string): StringBuilder {
    this.#text = replaceLiteral(this.#text, oldValue, newValue);
    return this;
  }
}

@UdonStub("System.Int32")
export class Int32 {
  static Parse(value: string): UdonInt {
    return parseInt32(value) as UdonInt;
  }
}

/** Native-array operations, plus representation-preserving JavaScript number-array Copy. */
@UdonStub("System.Array")
export class SystemArray {
  /** Direct SDK Copy; invalid arguments terminate the VM, without catch/finally. */
  static CopyNative(
    source: UdonArray<UdonByte> | null,
    sourceIndex: UdonLong,
    destination: UdonArray<UdonByte> | null,
    destinationIndex: UdonLong,
    length: UdonLong,
  ): void;
  static CopyNative(
    source: UdonArray<UdonByte> | null,
    sourceIndex: UdonInt,
    destination: UdonArray<UdonByte> | null,
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static CopyNative(
    source: Uint8Array,
    sourceIndex: UdonInt,
    destination: Uint8Array,
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static CopyNative<T extends number | boolean | UdonInt>(
    source: UdonArray<T>,
    sourceIndex: UdonInt,
    destination: UdonArray<NoInfer<T>>,
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static CopyNative(
    source: Uint8Array,
    sourceIndex: UdonLong,
    destination: Uint8Array,
    destinationIndex: UdonLong,
    length: UdonLong,
  ): void;
  static CopyNative<T extends number | boolean | UdonInt>(
    source: UdonArray<T>,
    sourceIndex: UdonLong,
    destination: UdonArray<NoInfer<T>>,
    destinationIndex: UdonLong,
    length: UdonLong,
  ): void;
  static CopyNative(
    _source: unknown,
    _sourceIndex: UdonLong | UdonInt,
    _destination: unknown,
    _destinationIndex: UdonLong | UdonInt,
    _length: UdonLong | UdonInt,
  ): void {
    throw new Error("SystemArray requires the Udon runtime");
  }

  static Copy(
    sourceArray: Uint8Array,
    destinationArray: Uint8Array,
    length: UdonInt,
  ): void;
  static Copy(
    sourceArray: Uint8Array,
    sourceIndex: UdonInt,
    destinationArray: Uint8Array,
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static Copy<T extends number | boolean | UdonInt>(
    sourceArray: UdonArray<T>,
    destinationArray: UdonArray<NoInfer<T>>,
    length: UdonInt,
  ): void;
  static Copy<T extends number | boolean | UdonInt>(
    sourceArray: UdonArray<T>,
    sourceIndex: UdonInt,
    destinationArray: UdonArray<NoInfer<T>>,
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static Copy(
    sourceArray: number[],
    destinationArray: number[],
    length: UdonInt,
  ): void;
  static Copy(
    sourceArray: number[],
    sourceIndex: UdonInt,
    destinationArray: number[],
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static Copy(
    sourceArray: number[],
    destinationArray: (number | undefined)[],
    length: UdonInt,
  ): void;
  static Copy(
    sourceArray: number[],
    sourceIndex: UdonInt,
    destinationArray: (number | undefined)[],
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static Copy(
    sourceArray: (number | undefined)[],
    destinationArray: (number | undefined)[],
    length: UdonInt,
  ): void;
  static Copy(
    sourceArray: (number | undefined)[],
    sourceIndex: UdonInt,
    destinationArray: (number | undefined)[],
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  @UdonExtern("Copy")
  static Copy(
    _sourceArray: unknown,
    _destinationOrSourceIndex: unknown,
    _lengthOrDestination: unknown,
    _destinationIndex?: UdonInt,
    _length?: UdonInt,
  ): void {
    throw new Error("SystemArray requires the Udon runtime");
  }

  static ConstrainedCopy(
    sourceArray: Uint8Array,
    sourceIndex: UdonInt,
    destinationArray: Uint8Array,
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  static ConstrainedCopy<T extends number | boolean | UdonInt>(
    sourceArray: UdonArray<T>,
    sourceIndex: UdonInt,
    destinationArray: UdonArray<NoInfer<T>>,
    destinationIndex: UdonInt,
    length: UdonInt,
  ): void;
  @UdonExtern("ConstrainedCopy")
  static ConstrainedCopy(
    _sourceArray: unknown,
    _sourceIndex: UdonInt,
    _destinationArray: unknown,
    _destinationIndex: UdonInt,
    _length: UdonInt,
  ): void {
    throw new Error("SystemArray requires the Udon runtime");
  }

  static Clear(array: Uint8Array, index: UdonInt, length: UdonInt): void;
  static Clear<T extends number | boolean | UdonInt>(
    array: UdonArray<T>,
    index: UdonInt,
    length: UdonInt,
  ): void;
  @UdonExtern("Clear")
  static Clear(_array: unknown, _index: UdonInt, _length: UdonInt): void {
    throw new Error("SystemArray requires the Udon runtime");
  }

  static Reverse(array: Uint8Array): void;
  static Reverse(array: Uint8Array, index: UdonInt, length: UdonInt): void;
  static Reverse<T extends number | boolean | UdonInt>(
    array: UdonArray<T>,
  ): void;
  static Reverse<T extends number | boolean | UdonInt>(
    array: UdonArray<T>,
    index: UdonInt,
    length: UdonInt,
  ): void;
  @UdonExtern("Reverse")
  static Reverse(_array: unknown, _index?: UdonInt, _length?: UdonInt): void {
    throw new Error("SystemArray requires the Udon runtime");
  }
}

// Signature strings in this class follow the naming rule noted at the top of UdonBehaviour.ts.
/** Direct CLR byte-array access. Bounds violations fault the Udon VM. */
@UdonStub("System.Byte[]")
export class SystemByteArray {
  /** Rust-only fixed native carrier; ordinary Create retains Uint8Array semantics. */
  static CreateNative(_length: UdonInt): UdonArray<UdonByte> {
    throw new Error("requires the Udon runtime");
  }
  /**
   * Allocates zero-filled native bytes. Invalid lengths fault the VM without catch/finally.
   */
  static Create(_length: UdonInt): Uint8Array {
    throw new Error("SystemByteArray requires the Udon runtime");
  }

  /** Native index faults terminate the VM, without catch/finally. */
  static Set(
    _array: UdonArray<UdonByte> | null,
    _index: UdonInt,
    _value: UdonByte,
  ): void;
  static Set(
    _array: Uint8Array | null,
    _index: UdonInt,
    _value: UdonByte,
  ): void;
  static Set(
    _array: Uint8Array | UdonArray<UdonByte> | null,
    _index: UdonInt,
    _value: UdonByte,
  ): void {
    throw new Error("SystemByteArray requires the Udon runtime");
  }

  static Get(_array: UdonArray<UdonByte> | null, _index: UdonInt): UdonByte;
  static Get(_array: Uint8Array | null, _index: UdonInt): UdonByte;
  @UdonExtern({ signature: "SystemByteArray.__Get__SystemInt32__SystemByte" })
  static Get(
    _array: Uint8Array | UdonArray<UdonByte> | null,
    _index: UdonInt,
  ): UdonByte {
    throw new Error("SystemByteArray requires the Udon runtime");
  }
  static Length(_array: UdonArray<UdonByte> | null): UdonInt;
  static Length(_array: Uint8Array | null): UdonInt;
  @UdonExtern({ signature: "SystemByteArray.__get_Length__SystemInt32" })
  static Length(_array: Uint8Array | UdonArray<UdonByte> | null): UdonInt {
    throw new Error("SystemByteArray requires the Udon runtime");
  }
}

/** Rust-only native Boolean array capability. Invalid lengths and indices fault the VM. */
@UdonStub("System.Boolean[]")
export class SystemBooleanArray {
  static Create(_length: UdonInt): UdonArray<boolean> {
    throw new Error("requires the Udon runtime");
  }
  static Get(_array: UdonArray<boolean> | null, _index: UdonInt): boolean {
    throw new Error("requires the Udon runtime");
  }
  static Set(
    _array: UdonArray<boolean> | null,
    _index: UdonInt,
    _value: boolean,
  ): void {
    throw new Error("requires the Udon runtime");
  }
  static Length(_array: UdonArray<boolean> | null): UdonInt {
    throw new Error("requires the Udon runtime");
  }
}

/** Rust-only native Single array capability. Invalid lengths and indices fault the VM. */
@UdonStub("System.Single[]")
export class SystemSingleArray {
  static Create(_length: UdonInt): UdonArray<UdonFloat> {
    throw new Error("requires the Udon runtime");
  }
  static Get(_array: UdonArray<UdonFloat> | null, _index: UdonInt): UdonFloat {
    throw new Error("requires the Udon runtime");
  }
  static Set(
    _array: UdonArray<UdonFloat> | null,
    _index: UdonInt,
    _value: UdonFloat,
  ): void {
    throw new Error("requires the Udon runtime");
  }
  static Length(_array: UdonArray<UdonFloat> | null): UdonInt {
    throw new Error("requires the Udon runtime");
  }
}

/** Rust-only native Int64 array capability. Invalid lengths and indices fault the VM. */
@UdonStub("System.Int64[]")
export class SystemInt64Array {
  static Create(_length: UdonInt): UdonArray<UdonLong> {
    throw new Error("requires the Udon runtime");
  }
  static Get(_array: UdonArray<UdonLong> | null, _index: UdonInt): UdonLong {
    throw new Error("requires the Udon runtime");
  }
  static Set(
    _array: UdonArray<UdonLong> | null,
    _index: UdonInt,
    _value: UdonLong,
  ): void {
    throw new Error("requires the Udon runtime");
  }
  static Length(_array: UdonArray<UdonLong> | null): UdonInt {
    throw new Error("requires the Udon runtime");
  }
}

/** Rust-only .NET Single operators: one VM extern each, results rounded to Single. */
@UdonStub("System.Single")
export class SystemSingle {
  static Add(_left: UdonFloat, _right: UdonFloat): UdonFloat {
    throw new Error("requires the Udon runtime");
  }
  static Subtract(_left: UdonFloat, _right: UdonFloat): UdonFloat {
    throw new Error("requires the Udon runtime");
  }
  static Multiply(_left: UdonFloat, _right: UdonFloat): UdonFloat {
    throw new Error("requires the Udon runtime");
  }
  static Divide(_left: UdonFloat, _right: UdonFloat): UdonFloat {
    throw new Error("requires the Udon runtime");
  }
  static LessThan(_left: UdonFloat, _right: UdonFloat): boolean {
    throw new Error("requires the Udon runtime");
  }
  static LessThanOrEqual(_left: UdonFloat, _right: UdonFloat): boolean {
    throw new Error("requires the Udon runtime");
  }
  static GreaterThan(_left: UdonFloat, _right: UdonFloat): boolean {
    throw new Error("requires the Udon runtime");
  }
  static GreaterThanOrEqual(_left: UdonFloat, _right: UdonFloat): boolean {
    throw new Error("requires the Udon runtime");
  }
}

/** Rust-only native Int32 array capability. Invalid lengths and indices fault the VM. */
@UdonStub("System.Int32[]")
export class SystemInt32Array {
  static Create(_length: UdonInt): UdonArray<UdonInt> {
    throw new Error("requires the Udon runtime");
  }
  static Get(_array: UdonArray<UdonInt> | null, _index: UdonInt): UdonInt {
    throw new Error("requires the Udon runtime");
  }
  static Set(
    _array: UdonArray<UdonInt> | null,
    _index: UdonInt,
    _value: UdonInt,
  ): void {
    throw new Error("requires the Udon runtime");
  }
  static Length(_array: UdonArray<UdonInt> | null): UdonInt {
    throw new Error("requires the Udon runtime");
  }
}

/** .NET string indexing with Int32 positions. Invalid ranges fault the VM; no JS catch/finally. */
@UdonStub("System.String")
export class SystemStringOps {
  /** The number of UTF-16 code units, as the CLR counts them. */
  static Length(text: string): UdonInt {
    return BigInt(text.length) as UdonInt;
  }

  /** Every non-overlapping match from the left; split and join keep a "$" in the replacement literal. */
  static Replace(text: string, from: string, to: string): string {
    return replaceLiteral(text, from, to);
  }

  static Substring(text: string, start: UdonInt, length: UdonInt): string {
    checkStringRange(text, start, length);
    const at = Number(start);
    return text.slice(at, at + Number(length));
  }

  /** UTF-16 code unit at the position, as UdonSharp's text[i] == 'x' compares it. */
  static CharCodeAt(text: string, index: UdonInt): UdonInt {
    if (index < 0n || index >= BigInt(text.length)) {
      throw clrError("ArgumentOutOfRangeException", "index");
    }
    return BigInt(text.charCodeAt(Number(index))) as UdonInt;
  }
}

/** Rust-only native-endian CLR readers. Invalid input faults the VM; no JS catch/finally. */
@UdonStub("System.BitConverter")
export class SystemBitConverter {
  static ToInt32(_array: UdonArray<UdonByte> | null, _index: UdonInt): UdonInt;
  static ToInt32(_array: Uint8Array | null, _index: UdonInt): UdonInt;
  static ToInt32(
    array: UdonArray<UdonByte> | Uint8Array | null,
    index: UdonInt,
  ): UdonInt {
    return signed32(
      readLittleEndian(array as ArrayLike<number> | null, index, 4),
    ) as UdonInt;
  }
  static ToUInt32(
    _array: UdonArray<UdonByte> | null,
    _index: UdonInt,
  ): UdonUInt;
  static ToUInt32(_array: Uint8Array | null, _index: UdonInt): UdonUInt;
  static ToUInt32(
    array: UdonArray<UdonByte> | Uint8Array | null,
    index: UdonInt,
  ): UdonUInt {
    return readLittleEndian(
      array as ArrayLike<number> | null,
      index,
      4,
    ) as UdonUInt;
  }
  static ToUInt64(
    _array: UdonArray<UdonByte> | null,
    _index: UdonInt,
  ): UdonULong;
  static ToUInt64(_array: Uint8Array | null, _index: UdonInt): UdonULong;
  static ToUInt64(
    array: UdonArray<UdonByte> | Uint8Array | null,
    index: UdonInt,
  ): UdonULong {
    return readLittleEndian(
      array as ArrayLike<number> | null,
      index,
      8,
    ) as UdonULong;
  }
}

// UdonFloat and UdonDouble are the same number at run time, so these cannot pick the Single or the Double overload
// from the value. A float that reaches them is already exact (the compiler refuses a UdonFloat cast of a value that
// is not a single), and rounding it to a single here would be wrong for the Double overload.
@UdonStub("System.Convert")
export class Convert {
  static ToInt32(_value: UdonByte): UdonInt;
  static ToInt32(_value: UdonChar): UdonInt;
  static ToInt32(_value: UdonInt): UdonInt;
  static ToInt32(_value: UdonFloat): UdonInt;
  static ToInt32(_value: UdonDouble): UdonInt;
  static ToInt32(_value: UdonLong): UdonInt;
  static ToInt32(_value: UdonULong): UdonInt;
  static ToInt32(
    value:
      | UdonByte
      | UdonChar
      | UdonInt
      | UdonFloat
      | UdonDouble
      | UdonLong
      | UdonULong,
  ): UdonInt {
    return toInteger(value, INT32) as UdonInt;
  }

  /** Checked native Byte-to-UInt32 conversion; supported by the Rust compiler. */
  static ToUInt32(value: UdonByte): UdonUInt {
    return toInteger(value, UINT32) as UdonUInt;
  }

  static ToInt64(_value: UdonUInt): UdonLong;
  static ToInt64(_value: UdonByte): UdonLong;
  static ToInt64(_value: UdonInt): UdonLong;
  static ToInt64(_value: UdonFloat): UdonLong;
  static ToInt64(_value: UdonDouble): UdonLong;
  static ToInt64(_value: UdonLong): UdonLong;
  static ToInt64(_value: UdonULong): UdonLong;
  static ToInt64(
    value:
      | UdonByte
      | UdonUInt
      | UdonInt
      | UdonFloat
      | UdonDouble
      | UdonLong
      | UdonULong,
  ): UdonLong {
    return toInteger(value, INT64) as UdonLong;
  }

  /** The Rust compiler supports Byte-to-UInt64 and checked UInt64-to-Int64 conversion. */
  static ToUInt64(_value: UdonByte): UdonULong;
  static ToUInt64(_value: UdonInt): UdonULong;
  static ToUInt64(_value: UdonFloat): UdonULong;
  static ToUInt64(_value: UdonDouble): UdonULong;
  static ToUInt64(_value: UdonLong): UdonULong;
  static ToUInt64(_value: UdonULong): UdonULong;
  static ToUInt64(
    value: UdonByte | UdonInt | UdonFloat | UdonDouble | UdonLong | UdonULong,
  ): UdonULong {
    return toInteger(value, UINT64) as UdonULong;
  }

  static ToSingle(_value: UdonByte): UdonFloat;
  static ToSingle(_value: UdonInt): UdonFloat;
  static ToSingle(_value: UdonFloat): UdonFloat;
  static ToSingle(_value: UdonDouble): UdonFloat;
  static ToSingle(_value: UdonLong): UdonFloat;
  static ToSingle(_value: UdonULong): UdonFloat;
  static ToSingle(
    value: UdonByte | UdonInt | UdonFloat | UdonDouble | UdonLong | UdonULong,
  ): UdonFloat {
    return toSingle(value) as UdonFloat;
  }

  static ToDouble(_value: UdonByte): UdonDouble;
  static ToDouble(_value: UdonInt): UdonDouble;
  static ToDouble(_value: UdonFloat): UdonDouble;
  static ToDouble(_value: UdonDouble): UdonDouble;
  static ToDouble(_value: UdonLong): UdonDouble;
  static ToDouble(_value: UdonULong): UdonDouble;
  static ToDouble(
    value: UdonByte | UdonInt | UdonFloat | UdonDouble | UdonLong | UdonULong,
  ): UdonDouble {
    return toDouble(value) as UdonDouble;
  }

  static ToBoolean(_value: UdonByte): boolean;
  static ToBoolean(_value: UdonInt): boolean;
  static ToBoolean(_value: UdonFloat): boolean;
  static ToBoolean(_value: UdonDouble): boolean;
  static ToBoolean(_value: UdonLong): boolean;
  static ToBoolean(_value: UdonULong): boolean;
  static ToBoolean(
    value: UdonByte | UdonInt | UdonFloat | UdonDouble | UdonLong | UdonULong,
  ): boolean {
    return toBoolean(value);
  }
}

@UdonStub("System.Math")
export class SystemMath {
  static MinInt64(left: UdonLong, right: UdonLong): UdonLong {
    return (left < right ? left : right) as UdonLong;
  }

  static Abs(value: UdonDouble | number): UdonDouble {
    return Math.abs(value) as UdonDouble;
  }

  static Truncate(value: UdonDouble | number): UdonDouble {
    return Math.trunc(value) as UdonDouble;
  }

  static Pow(x: UdonDouble | number, y: UdonDouble | number): UdonDouble {
    return systemMathPow(x, y) as UdonDouble;
  }
}

@UdonStub("System.Type")
export class Type {
  static GetType(_name: string): Type | null {
    return null as unknown as Type;
  }
}

export { SystemMath as Math };
