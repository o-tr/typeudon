/**
 * JavaScript counterpart of the VRChat data containers (`DataToken`, `DataList`,
 * `DataDictionary`, `VRCJson`), written from the public VRChat documentation
 * (https://creators.vrchat.com/worlds/udon/data-containers/). Behaviour the documentation does not state is
 * refused with `UnmeasuredBehaviorError`; a rule that rests on a recording instead says so where it is stated.
 *
 * Two kinds of failure are told apart:
 * - `DataContainerHalt` is a call the Udon VM aborts (an `InvalidOperationException` and the like); an `Error` token is a value.
 * - `UnmeasuredBehaviorError` is behaviour that neither the documentation nor an observation defines; it is
 *   refused instead of approximated.
 *
 * A JavaScript value cannot say which Udon numeric type it stands for, so a constructor argument
 * is read from its value: a `bigint` inside the Int32 range is an Int and a larger one is a Long,
 * and a `number` is a Double. The Udon type is therefore wrong for a UdonFloat (reading it with
 * `Float` halts) and for a UdonLong that fits an Int. A wrong guess is made to fail loudly where it
 * can: reading a Float token as a Double works, and guessing it a Float would make a parsed
 * number (always a Double) unequal to the same literal. A runtime that tracks the Udon type
 * installs `dataTokenExtensions.classify`.
 */
import { roundBigintToBinary32 } from "./BigintBinary32.js";
import type { UdonDouble, UdonFloat, UdonInt, UdonLong } from "./UdonTypes.js";
import {
  type JsonBuilder,
  readJson,
  UnmeasuredBehaviorError,
} from "./VrcJsonParser.js";

export { UnmeasuredBehaviorError };

// `Reference` is the name the data-dictionaries page gives the type ("Items with the TokenType "Reference" will maintain the same reference",
// https://creators.vrchat.com/worlds/udon/data-containers/data-dictionaries). The data-tokens page lists "Data Errors" among the token types
// and a `DataToken.Error` property; the member name `TokenType.Error` follows from those two and is not spelled out on any page.
export enum TokenType {
  Null = 0,
  Boolean = 1,
  SByte = 2,
  Byte = 3,
  Short = 4,
  UShort = 5,
  Int = 6,
  UInt = 7,
  Long = 8,
  ULong = 9,
  Float = 10,
  Double = 11,
  String = 12,
  DataList = 13,
  DataDictionary = 14,
  Reference = 15,
  Error = 16,
}

// Measured Int32 enum.
// Code values have ordinary JavaScript numeric-enum semantics; this does not assign Error tokens
// an equality, ordering or string conversion contract.
export enum DataError {
  None = 0,
  KeyDoesNotExist = 1,
  TypeMismatch = 2,
  TypeUnsupported = 3,
  ValueUnsupported = 4,
  UnableToParse = 5,
  IndexOutOfRange = 6,
}

/** A call the Udon VM aborts; `message` leads with the CLR exception type, as the VM reports it. */
export class DataContainerHalt extends Error {
  constructor(clrType: string, detail: string) {
    super(`System.${clrType}: ${detail}`);
    this.name = clrType;
  }
}

const OUT_OF_RANGE = "an index or count is outside the valid range";

/**
 * Where a runtime that authenticates native numeric argument domains overrides how a
 * constructor argument that is not a boolean, string, bigint or container is read. It is unset in
 * the published stub, which keeps its ordinary JS fallback.
 */
export const dataTokenExtensions: {
  classify?: (
    value: unknown,
  ) =>
    | { kind: TokenType.Float | TokenType.Double; value: number }
    | { kind: TokenType.Error; value: DataError }
    | { kind: TokenType.Int | TokenType.Long; value: bigint }
    | undefined;
} = {};

const INT32_MIN = -(2n ** 31n);
const INT32_MAX = 2n ** 31n - 1n;
const INT64_MIN = -(2n ** 63n);
const INT64_MAX = 2n ** 63n - 1n;

/** The binary32 nearest to `value`, rounding once (ties to even) so a Long never rounds twice. */
export function bigintToBinary32(value: bigint): number {
  return roundBigintToBinary32(value, false);
}

const KIND_ORDER = {
  [TokenType.Null]: 0,
  [TokenType.Boolean]: 1,
  [TokenType.Int]: 2,
  [TokenType.Long]: 2,
  [TokenType.Float]: 2,
  [TokenType.Double]: 2,
  [TokenType.String]: 3,
  [TokenType.DataList]: 4,
  [TokenType.DataDictionary]: 5,
  [TokenType.Error]: 7,
} as Record<TokenType, number>;

type Payload = boolean | bigint | number | string | DataList | DataDictionary;

let kindOf!: (token: DataToken) => TokenType;
let payloadOf!: (token: DataToken) => unknown;
let makeToken!: (
  kind: TokenType,
  payload: unknown,
  message?: string | null,
) => DataToken;

function errorToken(code: DataError, message: string | null = null): DataToken {
  return makeToken(TokenType.Error, code, message);
}

const NULL_TOKEN_IDENTITY = Symbol("Null");

/** What two tokens must share to be equal (list search, `Remove`, dictionary keys). */
function identityOf(token: DataToken): unknown {
  const payload = payloadOf(token);
  switch (kindOf(token)) {
    case TokenType.Null:
      return NULL_TOKEN_IDENTITY;
    case TokenType.DataList:
    case TokenType.DataDictionary:
      return payload;
    case TokenType.Error:
      throw new UnmeasuredBehaviorError(
        "Error-token lookup has no measured equality contract; compare its DataError code separately",
      );
    default:
      // `String(-0)` is "0" and `String(NaN)` is "NaN": -0 equals 0 and NaN equals NaN.
      return `${kindOf(token)}:${String(payload)}`;
  }
}

function toInt32(value: bigint, what: string): number {
  if (typeof value !== "bigint") {
    throw new TypeError(`${what} must be a bigint (UdonInt)`);
  }
  if (value < INT32_MIN || value > INT32_MAX) {
    throw new UnmeasuredBehaviorError(`${what} outside the Int32 range`);
  }
  return Number(value);
}

const NUMERIC = new Set([
  TokenType.Int,
  TokenType.Long,
  TokenType.Float,
  TokenType.Double,
]);

export class DataToken {
  readonly #kind: TokenType;
  readonly #payload: unknown;
  readonly #message: string | null;

  static {
    kindOf = (token) => token.#kind;
    payloadOf = (token) => token.#payload;
    makeToken = (kind, payload, message = null) =>
      new (DataToken as unknown as new (...args: unknown[]) => DataToken)(
        null,
        INTERNAL,
        kind,
        payload,
        message,
      );
  }

  // The branded numeric types come first: each is also assignable to `number`.
  constructor(value: UdonInt);
  constructor(value: UdonLong);
  constructor(value: UdonFloat);
  // A checked host caller must authenticate this enum overload. The uninstrumented
  // JavaScript fallback cannot distinguish an enum Number from any other Number.
  constructor(value: DataError);
  constructor(value: number);
  constructor(value: string);
  constructor(value: boolean);
  constructor(value: DataDictionary);
  constructor(value: DataList);
  /** A Null token, the same as the default value of a DataToken variable. */
  constructor();
  constructor(value?: unknown, ...internal: unknown[]) {
    if (internal[0] === INTERNAL) {
      this.#kind = internal[1] as TokenType;
      this.#payload = internal[2];
      this.#message = (internal[3] as string | null) ?? null;
      return;
    }
    this.#message = null;
    if (value === null || value === undefined) {
      this.#kind = TokenType.Null;
      this.#payload = null;
    } else if (typeof value === "boolean") {
      this.#kind = TokenType.Boolean;
      this.#payload = value;
    } else if (typeof value === "string") {
      this.#kind = TokenType.String;
      this.#payload = value;
    } else if (typeof value === "bigint") {
      if (value < INT64_MIN || value > INT64_MAX) {
        throw new UnmeasuredBehaviorError(
          "DataToken from an integer beyond Int64",
        );
      }
      const inInt = value >= INT32_MIN && value <= INT32_MAX;
      this.#kind = inInt ? TokenType.Int : TokenType.Long;
      this.#payload = value;
    } else if (value instanceof DataList) {
      this.#kind = TokenType.DataList;
      this.#payload = value;
    } else if (value instanceof DataDictionary) {
      this.#kind = TokenType.DataDictionary;
      this.#payload = value;
    } else {
      const read =
        dataTokenExtensions.classify?.(value) ??
        (typeof value === "number"
          ? { kind: TokenType.Double as const, value }
          : undefined);
      if (!read) {
        throw new UnmeasuredBehaviorError("DataToken from this kind of value");
      }
      this.#kind = read.kind;
      this.#payload = read.value;
    }
  }

  get TokenType(): TokenType {
    return this.#kind;
  }

  get IsNull(): boolean {
    return this.#kind === TokenType.Null;
  }

  get IsNumber(): boolean {
    return NUMERIC.has(this.#kind);
  }

  /** The code of an Error token; `None` for every other token. */
  get Error(): DataError {
    return this.#kind === TokenType.Error
      ? (this.#payload as DataError)
      : DataError.None;
  }

  get Boolean(): boolean {
    return this.#read("Boolean", [TokenType.Boolean]) as boolean;
  }

  get String(): string | null {
    if (this.#kind === TokenType.Error) return this.#message;
    if (this.#kind === TokenType.Null) return null;
    return this.#read("String", [TokenType.String]) as string;
  }

  get DataList(): DataList | null {
    if (this.#kind === TokenType.Null) return null;
    return this.#read("DataList", [TokenType.DataList]) as DataList;
  }

  get DataDictionary(): DataDictionary | null {
    if (this.#kind === TokenType.Null) return null;
    return this.#read("DataDictionary", [
      TokenType.DataDictionary,
    ]) as DataDictionary;
  }

  get Double(): UdonDouble {
    this.#read("Double", [
      TokenType.Int,
      TokenType.Long,
      TokenType.Float,
      TokenType.Double,
    ]);
    return (
      typeof this.#payload === "bigint"
        ? Number(this.#payload)
        : (this.#payload as number)
    ) as UdonDouble;
  }

  get Float(): UdonFloat {
    this.#read("Float", [TokenType.Int, TokenType.Long, TokenType.Float]);
    return (
      typeof this.#payload === "bigint"
        ? bigintToBinary32(this.#payload)
        : (this.#payload as number)
    ) as UdonFloat;
  }

  get Long(): UdonLong {
    return this.#read("Long", [TokenType.Int, TokenType.Long]) as UdonLong;
  }

  get Int(): UdonInt {
    return this.#read("Int", [TokenType.Int]) as UdonInt;
  }

  // Stub contract checked by black-box observation, not guaranteed by the public documentation:
  // a getter of the wrong kind throws InvalidOperationException. The message is this stub's own wording.
  #read(getter: string, allowed: TokenType[]): Payload {
    if (!allowed.includes(this.#kind)) {
      throw new DataContainerHalt(
        "InvalidOperationException",
        `Cannot read a ${TokenType[this.#kind]} token through ${getter}`,
      );
    }
    return this.#payload as Payload;
  }
}

const INTERNAL = Symbol("internal DataToken construction");

// --- Ordering (used by Sort only) -----------------------------------------------------------

// The documentation says only that same-type elements "will be sorted by that type's native
// comparison operation". Text is therefore ordered only where every plausible comparison agrees: the
// empty string first, then strings of the lower-case ASCII letters a to z, which an ordinal and a
// culture-aware comparison put in the same order. Any other character, an upper-case letter included,
// is refused, and so is a pair of strings that differ only in case.
const WEIGHT = new Map<string, number>(
  [..."abcdefghijklmnopqrstuvwxyz"].map((char, at) => [char, at]),
);

function collate(left: string, right: string): number {
  if (left === right) return 0;
  const weigh = (text: string) => {
    const weights: number[] = [];
    for (const char of text) {
      const weight = WEIGHT.get(char);
      if (weight === undefined) {
        throw new UnmeasuredBehaviorError(
          `ordering of a string containing U+${char.codePointAt(0)?.toString(16).toUpperCase()}`,
        );
      }
      weights.push(weight);
    }
    return weights;
  };
  return compareSequences(weigh(left), weigh(right));
}

function compareSequences(left: number[], right: number[]): number {
  const common = Math.min(left.length, right.length);
  for (let at = 0; at < common; at++) {
    const a = left[at];
    const b = right[at];
    if (a !== undefined && b !== undefined && a !== b) return a < b ? -1 : 1;
  }
  return Math.sign(left.length - right.length);
}

function compareNumbers(left: number, right: number): number {
  const leftNaN = Number.isNaN(left);
  const rightNaN = Number.isNaN(right);
  if (leftNaN || rightNaN) return Number(!leftNaN) - Number(!rightNaN);
  return left < right ? -1 : left > right ? 1 : 0;
}

function compareTokens(left: DataToken, right: DataToken): number {
  const leftKind = kindOf(left);
  const rightKind = kindOf(right);
  const leftOrder = KIND_ORDER[leftKind];
  const rightOrder = KIND_ORDER[rightKind];
  if (leftOrder !== rightOrder) return leftOrder < rightOrder ? -1 : 1;
  const a = payloadOf(left);
  const b = payloadOf(right);
  switch (leftKind) {
    case TokenType.Int:
    case TokenType.Long:
    case TokenType.Float:
    case TokenType.Double:
      if (leftKind === rightKind && typeof a === "bigint") {
        return a < (b as bigint) ? -1 : a > (b as bigint) ? 1 : 0;
      }
      return compareNumbers(Number(a), Number(b));
    case TokenType.String:
      return collate(a as string, b as string);
    case TokenType.DataList:
    case TokenType.DataDictionary:
      // Inference: the documentation states count ordering for BinarySearch and the CompareTo row; the same rule is assumed here
      // for the other ordered operations.
      return Math.sign(
        Number((a as DataList).Count) - Number((b as DataList).Count),
      );
    case TokenType.Boolean:
      // Why refused: the documentation does not say how two Booleans compare.
      if (a !== b) {
        throw new UnmeasuredBehaviorError("ordering true against false");
      }
      return 0;
    default:
      return 0;
  }
}

/**
 * The documentation (data-lists, Sort) orders elements of one type by that type's comparison, numbers of
 * different types by numeric conversion, and other mixes as `Null, Number, String, DataList, DataDictionary,
 * Reference`. It gives no position for a NaN, none for an Error token, and none for a Boolean beside another
 * kind, so those are refused.
 */
function refuseUndocumentedOrder(items: DataToken[]): void {
  if (items.length < 2) return;
  const orders = new Set<number>();
  let mixable = true;
  for (const item of items) {
    const kind = kindOf(item);
    if (kind === TokenType.Error) {
      throw new UnmeasuredBehaviorError(
        "ordering a list that holds an Error token",
      );
    }
    if (NUMERIC.has(kind) && Number.isNaN(Number(payloadOf(item)))) {
      throw new UnmeasuredBehaviorError("ordering a list that holds a NaN");
    }
    if (kind === TokenType.Boolean) mixable = false;
    orders.add(KIND_ORDER[kind]);
  }
  if (orders.size > 1 && !mixable) {
    throw new UnmeasuredBehaviorError(
      "ordering a Boolean together with another kind",
    );
  }
}

/** True when the pairwise order of `items` is not transitive in the measured range. */
function hasUnmeasuredNumericMix(items: DataToken[]): boolean {
  const kinds = new Set<TokenType>();
  let hugeLong = false;
  for (const item of items) {
    const kind = kindOf(item);
    if (!NUMERIC.has(kind)) continue;
    kinds.add(kind);
    const payload = payloadOf(item) as bigint | number;
    if (kind === TokenType.Long && (payload as bigint) ** 2n > 2n ** 106n) {
      hugeLong = true;
    }
  }
  return hugeLong && kinds.size > 1;
}

// --- DataList -------------------------------------------------------------------------------

let makeJsonList!: (items: DataToken[]) => DataList;

export class DataList<T = DataToken> {
  #items: DataToken[] = [];

  static {
    makeJsonList = (items) => {
      const list = new DataList();
      list.#items = items;
      return list;
    };
  }

  [Symbol.iterator](): Iterator<T> {
    let at = 0;
    return {
      next: () =>
        at < this.#items.length
          ? { done: false, value: this.#items[at++] as unknown as T }
          : { done: true, value: undefined },
    };
  }

  get Count(): UdonInt {
    return BigInt(this.#items.length) as UdonInt;
  }

  Add(value: DataToken): void {
    this.#items.push(value);
  }

  get_Item(index: UdonInt): DataToken {
    const at = toInt32(index, "index");
    if (at < 0 || at >= this.#items.length) {
      return errorToken(DataError.IndexOutOfRange);
    }
    return this.#items[at] ?? errorToken(DataError.IndexOutOfRange);
  }

  set_Item(index: UdonInt, value: DataToken): void {
    const at = toInt32(index, "index");
    this.#checkIndex(at, this.#items.length);
    this.#items[at] = value;
  }

  // Stub contract checked by black-box observation; it differs from the public data-lists page,
  // which describes false for invalid Insert and GetRange inputs. The stub throws ArgumentOutOfRangeException
  // for a negative or past index and ArgumentException for a range that runs past the end.
  // The messages are this stub's own wording, not the SDK's text.
  Insert(index: UdonInt, value: DataToken): void {
    const at = toInt32(index, "index");
    this.#checkIndex(at, this.#items.length + 1);
    this.#items.splice(at, 0, value);
  }

  RemoveAt(index: UdonInt): void {
    const at = toInt32(index, "index");
    this.#checkIndex(at, this.#items.length);
    this.#items.splice(at, 1);
  }

  IndexOf(value: DataToken): UdonInt {
    return BigInt(this.#find(value)) as UdonInt;
  }

  Remove(value: DataToken): boolean {
    const at = this.#find(value);
    if (at < 0) return false;
    this.#items.splice(at, 1);
    return true;
  }

  Clear(): void {
    this.#items = [];
  }

  GetRange(index: UdonInt, count: UdonInt): DataList {
    const at = toInt32(index, "index");
    const length = toInt32(count, "count");
    if (at < 0 || length < 0) {
      throw new DataContainerHalt("ArgumentOutOfRangeException", OUT_OF_RANGE);
    }
    if (length > this.#items.length - at) {
      throw new DataContainerHalt(
        "ArgumentException",
        "the requested range extends past the end of the list",
      );
    }
    const range = new DataList();
    range.#items = this.#items.slice(at, at + length);
    return range;
  }

  Sort(): void {
    refuseUndocumentedOrder(this.#items);
    if (hasUnmeasuredNumericMix(this.#items)) {
      throw new UnmeasuredBehaviorError(
        "ordering a Long beyond 2^53 together with another numeric type",
      );
    }
    // Sorted on a copy: a refused comparison must leave the list unchanged.
    const sorted = [...this.#items].sort(compareTokens);
    // Why refused: the sort the VM uses is not documented as stable, so elements that compare equal but differ
    // in kind or identity could land in either order.
    for (let at = 1; at < sorted.length; at++) {
      const previous = sorted[at - 1];
      const current = sorted[at];
      if (
        previous !== undefined &&
        current !== undefined &&
        compareTokens(previous, current) === 0 &&
        (kindOf(previous) !== kindOf(current) ||
          identityOf(previous) !== identityOf(current) ||
          !Object.is(payloadOf(previous), payloadOf(current)))
      ) {
        throw new UnmeasuredBehaviorError(
          "ordering distinct elements that compare equal",
        );
      }
    }
    this.#items = sorted;
  }

  #find(value: DataToken): number {
    const wanted = identityOf(value);
    return this.#items.findIndex((item) => identityOf(item) === wanted);
  }

  #checkIndex(at: number, limit: number): void {
    if (at < 0 || at >= limit) {
      throw new DataContainerHalt("ArgumentOutOfRangeException", OUT_OF_RANGE);
    }
  }
}

// --- DataDictionary -------------------------------------------------------------------------

let makeJsonDictionary!: (entries: [string, DataToken][]) => DataDictionary;

export class DataDictionary {
  // The documentation says a dictionary is not ordered, so insertion order is one conforming choice.
  #entries = new Map<unknown, [DataToken, DataToken]>();
  // The documentation says GetKeys is cached until a key is added or removed.
  #keysCache: DataList | null = null;

  static {
    makeJsonDictionary = (entries) => {
      const dictionary = new DataDictionary();
      for (const [name, value] of entries) {
        dictionary.SetValue(new DataToken(name), value);
      }
      return dictionary;
    };
  }

  [Symbol.iterator](): Iterator<[DataToken, DataToken]> {
    const entries = this.#entries.values();
    return {
      next: () => {
        const step = entries.next();
        return step.done
          ? { done: true, value: undefined }
          : { done: false, value: [step.value[0], step.value[1]] };
      },
    };
  }

  get Count(): UdonInt {
    return BigInt(this.#entries.size) as UdonInt;
  }

  SetValue(key: DataToken, value: DataToken): void {
    if (key.IsNull) {
      // Why refused: the documentation does not say what a Null key does.
      throw new UnmeasuredBehaviorError("a Null dictionary key");
    }
    const id = identityOf(key);
    const existing = this.#entries.get(id);
    if (existing) existing[1] = value;
    else {
      this.#entries.set(id, [key, value]);
      this.#keysCache = null;
    }
  }

  get_Item(key: DataToken): DataToken {
    const entry = key.IsNull ? undefined : this.#entries.get(identityOf(key));
    return entry ? entry[1] : errorToken(DataError.KeyDoesNotExist);
  }

  ContainsKey(key: DataToken): boolean {
    return !key.IsNull && this.#entries.has(identityOf(key));
  }

  Remove(key: DataToken): boolean {
    const removed = !key.IsNull && this.#entries.delete(identityOf(key));
    if (removed) this.#keysCache = null;
    return removed;
  }

  Clear(): void {
    if (this.#entries.size > 0) this.#keysCache = null;
    this.#entries.clear();
  }

  GetKeys(): DataList {
    if (!this.#keysCache) {
      const list = new DataList();
      for (const [key] of this.#entries.values()) list.Add(key);
      this.#keysCache = list;
    }
    return this.#keysCache;
  }

  // Why a fresh list: the documentation says nothing about caching the value list.
  GetValues(): DataList {
    const list = new DataList();
    for (const [, value] of this.#entries.values()) list.Add(value);
    return list;
  }

  ShallowClone(): DataDictionary {
    const clone = new DataDictionary();
    for (const [key, value] of this.#entries.values())
      clone.SetValue(key, value);
    return clone;
  }
}

// --- VRCJson --------------------------------------------------------------------------------

const jsonBuilder: JsonBuilder<DataToken> = {
  unableToParse: (message) => errorToken(DataError.UnableToParse, message),
  nullValue: () => new DataToken(null as unknown as string),
  boolean: (value) => new DataToken(value),
  number: (value) => makeToken(TokenType.Double, value),
  string: (value) => new DataToken(value),
  list: (items) => new DataToken(makeJsonList(items)),
  dictionary: (entries) => new DataToken(makeJsonDictionary(entries)),
};

export class VRCJson {
  // An input whose result the public documentation does not define raises `UnmeasuredBehaviorError` instead of
  // returning a token.
  static TryDeserializeFromJson(json: string): DataToken {
    return readJson(json, jsonBuilder) ?? errorToken(DataError.UnableToParse);
  }
}
