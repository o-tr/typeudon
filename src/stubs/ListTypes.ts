import { UdonArray } from "./ArrayTypes.js";
import { copyValue } from "./ListValueCopy.js";
import {
  listNativeCopies,
  registerNativeArray,
  requireNativeArrayCarrier,
} from "./NativeArrayRegistry.js";
import {
  fixedNativeArrayProperties,
  isNativeIndexInBounds,
  listNumericDomain,
  nativeIndexFromProperty,
} from "./NativeCollectionIndex.js";
import type {
  UdonByte,
  UdonDouble,
  UdonFloat,
  UdonInt,
  UdonLong,
  UdonUInt,
  UdonULong,
} from "./UdonTypes.js";
import type {
  Bounds,
  Color,
  Quaternion,
  Vector2,
  Vector3,
  Vector4,
} from "./UnityTypes.js";

const fixedProperties = fixedNativeArrayProperties(TypeError);

/** Element types whose `default(T)` is a value and never `null`. */
export type ValueType =
  | number
  | boolean
  | UdonByte
  | UdonInt
  | UdonUInt
  | UdonLong
  | UdonULong
  | UdonFloat
  | UdonDouble
  | Vector2
  | Vector3
  | Vector4
  | Quaternion
  | Color
  | Bounds;

/**
 * Resolves to `unknown` when a list of `T` may grow by default-filling and to `never` otherwise.
 * `T` must have one `default(T)`: `null` for a type that includes `null`, otherwise exactly one
 * value family (`number`, `boolean`, one Udon numeric brand or one value struct). A union of
 * families such as `number | boolean` has no single default and resolves to `never`. The tuple
 * wrapping keeps every check non-distributive.
 */
export type DefaultGuard<T> = [T] extends [never]
  ? never
  : null extends T
    ? unknown
    : [number] extends [T]
      ? [T] extends [number]
        ? unknown
        : never
      : [boolean] extends [T]
        ? [T] extends [boolean]
          ? unknown
          : never
        : SingleFamily<T>;

/**
 * Structural typing lets `Vector2 | Vector3` pass `[T] extends [Vector2]` because `Vector3` is
 * assignable to `Vector2`, so a value-struct arm also rejects any union of its members.
 */
type NotUnion<T, U = T> = [
  T extends unknown ? ([U] extends [T] ? false : true) : never,
] extends [false]
  ? unknown
  : never;

/** `unknown` when `T` is exactly the brand `B`; a refinement has no valid zero value. */
type ExactBrand<T, B> = [T] extends [B]
  ? [B] extends [T]
    ? unknown
    : never
  : never;

/** `unknown` when `T` is exactly the struct `V`; assignability alone also admits subtypes. */
type ExactStruct<T, V> = [T] extends [V]
  ? [V] extends [T]
    ? NotUnion<T>
    : never
  : never;

/** Each arm is `unknown` or `never`, and `unknown` absorbs `never` in the union. */
type SingleFamily<T> =
  | ExactBrand<T, UdonByte>
  | ExactBrand<T, UdonInt>
  | ExactBrand<T, UdonUInt>
  | ExactBrand<T, UdonLong>
  | ExactBrand<T, UdonULong>
  | ExactBrand<T, UdonFloat>
  | ExactBrand<T, UdonDouble>
  | ExactStruct<T, Vector2>
  | ExactStruct<T, Vector3>
  | ExactStruct<T, Vector4>
  | ExactStruct<T, Quaternion>
  | ExactStruct<T, Color>
  | ExactStruct<T, Bounds>;

const { exactInt32, nonNegativeInt32, relativeBound, checkLength } =
  listNumericDomain(RangeError, Number);

/**
 * A variable-length list that never holds a hole. Growing fills with `default(T)` (0, false,
 * null, ...), reads and writes outside `[0, length)` throw `RangeError`, and `pop` on an empty list
 * throws instead of answering `undefined`. In Udon it is a native array plus a length.
 *
 * This class is the Node oracle of the library type. Node cannot see `T`, so the element default
 * that Udon derives from `T` is supplied as `defaultValue` (required by `withLength`, optional on
 * the constructor and the conversions). It is never inferred from elements, because a sample such
 * as `1` in a `number | null` list would pick `0` where Udon picks `null`. Growing a list built
 * without one throws `TypeError`.
 */
export class UdonList<T> implements Iterable<T> {
  private declare readonly __element: (value: T) => T;
  [index: number]: T;

  private readonly items: T[] = [];
  private known: { value: T } | undefined;
  /** Counts calls that may change the length, so a callback that restores it is still seen. */
  private lengthCalls = 0;

  constructor(...defaultValue: [] | [T]) {
    this.known =
      defaultValue.length === 1
        ? { value: copyValue(defaultValue[0]) }
        : undefined;
    const list = new Proxy(this, {
      get(target, property, receiver) {
        const index = nativeIndexFromProperty(property);
        if (index !== undefined) return target.get(index);
        return Reflect.get(target, property, receiver);
      },
      set(target, property, value, receiver) {
        const index = nativeIndexFromProperty(property);
        if (index !== undefined) {
          target.set(index, value);
          return true;
        }
        return Reflect.set(target, property, value, receiver);
      },
      deleteProperty(target, property) {
        if (nativeIndexFromProperty(property) !== undefined) {
          throw new TypeError("a list element cannot be deleted");
        }
        return Reflect.deleteProperty(target, property);
      },
    });
    listNativeCopies.set(list, null);
    // biome-ignore lint/correctness/noConstructorReturn: the Proxy gives the Node oracle the index signature that Udon lowers to get/set
    return list;
  }

  static withLength<T>(
    length: number & DefaultGuard<T>,
    defaultValue: T,
  ): UdonList<T> {
    const count = nonNegativeInt32(length, "length");
    const list = new UdonList<T>(defaultValue);
    list.grow(count);
    return list;
  }

  static of<T>(...items: T[]): UdonList<T> {
    return UdonList.fromItems(items);
  }

  static from<T>(source: readonly T[], ...defaultValue: [] | [T]): UdonList<T> {
    for (let i = 0; i < source.length; i++) {
      if (!(i in source))
        throw new TypeError("a source array must not have holes");
    }
    return UdonList.fromItems(source, defaultValue);
  }

  static fromNative<T>(
    source: UdonArray<T> & DefaultGuard<T>,
    ...defaultValue: [] | [T]
  ): UdonList<T> {
    requireNativeArrayCarrier(source, TypeError);
    const copy: T[] = [];
    for (let i = 0; i < source.length; i++) copy.push(source[i] as T);
    return UdonList.fromItems(copy, defaultValue);
  }

  private static fromItems<T>(
    items: readonly T[],
    defaultValue: [] | [T] = [],
  ): UdonList<T> {
    checkLength(items.length);
    const list = new UdonList<T>(...defaultValue);
    list.items.push(...items.map(copyValue));
    return list;
  }

  get length(): number {
    return this.items.length;
  }

  get(index: number): T {
    return copyValue(this.items[this.position(index, this.items.length)] as T);
  }

  set(index: number, value: T): void {
    this.items[this.position(index, this.items.length)] = copyValue(value);
  }

  push(...items: T[]): number {
    this.lengthCalls++;
    checkLength(this.items.length + items.length);
    this.items.push(...items.map(copyValue));
    return this.items.length;
  }

  pop(): T {
    this.lengthCalls++;
    if (this.items.length === 0) throw new RangeError("the list is empty");
    return this.items.pop() as T;
  }

  insert(index: number, value: T): void {
    this.lengthCalls++;
    const at = this.position(index, this.items.length + 1);
    checkLength(this.items.length + 1);
    this.items.splice(at, 0, copyValue(value));
  }

  removeAt(index: number): T {
    this.lengthCalls++;
    return this.items.splice(
      this.position(index, this.items.length),
      1,
    )[0] as T;
  }

  clear(): void {
    this.lengthCalls++;
    this.items.length = 0;
  }

  resize(this: UdonList<T> & DefaultGuard<T>, newLength: number): void {
    (this as UdonList<T>).lengthCalls++;
    const target = nonNegativeInt32(newLength, "length");
    const self = this as UdonList<T>;
    if (target <= self.items.length) {
      self.items.length = target;
    } else self.grow(target);
  }

  truncate(newLength: number): void {
    this.lengthCalls++;
    const target = nonNegativeInt32(newLength, "length");
    if (target > this.items.length) {
      throw new RangeError("truncate cannot grow the list");
    }
    this.items.length = target;
  }

  reserve(capacity: number): void {
    nonNegativeInt32(capacity, "capacity");
  }

  fill(value: T, start?: number, end?: number): this {
    const length = this.items.length;
    const from = relativeBound(start, length, 0);
    const to = relativeBound(end, length, length);
    for (let i = from; i < to; i++) this.items[i] = copyValue(value);
    return this;
  }

  indexOf(value: T, fromIndex?: number): number {
    return this.items.indexOf(
      value,
      relativeBound(fromIndex, this.items.length, 0),
    );
  }

  includes(value: T, fromIndex?: number): boolean {
    return this.items.includes(
      value,
      relativeBound(fromIndex, this.items.length, 0),
    );
  }

  slice(start?: number, end?: number): UdonList<T> {
    const length = this.items.length;
    return this.derive(
      this.items.slice(
        relativeBound(start, length, 0),
        relativeBound(end, length, length),
      ),
    );
  }

  concat(other: UdonList<T>): UdonList<T> {
    checkLength(this.items.length + other.items.length);
    const result = this.derive([...this.items, ...other.items], other.known);
    if (listNativeCopies.get(this)?.kind !== listNativeCopies.get(other)?.kind)
      listNativeCopies.set(result, null);
    return result;
  }

  reverse(): this {
    this.items.reverse();
    return this;
  }

  /** Ascending order of numbers, bigints or strings; any other element type has no total order. */
  sort(): this {
    const kinds = new Set(this.items.map((item) => typeof item));
    if (
      kinds.size > 1 ||
      (kinds.size === 1 &&
        !kinds.has("number") &&
        !kinds.has("bigint") &&
        !kinds.has("string"))
    ) {
      throw new TypeError("sort needs elements with a defined total order");
    }
    if (
      this.items.some((item) => typeof item === "number" && Number.isNaN(item))
    ) {
      throw new TypeError("sort has no order for NaN");
    }
    this.items.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
    return this;
  }

  forEach(
    callback: (value: T, index: number, list: UdonList<T>) => void,
  ): void {
    this.walk((value, index) => callback(value, index, this));
  }

  map<U>(
    callback: (value: T, index: number, list: UdonList<T>) => U,
    ...defaultValue: [] | [U]
  ): UdonList<U> {
    const mapped: U[] = [];
    this.walk((value, index) => mapped.push(callback(value, index, this)));
    return UdonList.fromItems(mapped, defaultValue);
  }

  filter(
    callback: (value: T, index: number, list: UdonList<T>) => boolean,
  ): UdonList<T> {
    const kept: T[] = [];
    this.walk((value, index) => {
      if (callback(value, index, this)) kept.push(value);
    });
    return this.derive(kept);
  }

  some(
    callback: (value: T, index: number, list: UdonList<T>) => boolean,
  ): boolean {
    return (
      this.walk((value, index) => callback(value, index, this), true) !==
      undefined
    );
  }

  every(
    callback: (value: T, index: number, list: UdonList<T>) => boolean,
  ): boolean {
    return (
      this.walk((value, index) => !callback(value, index, this), true) ===
      undefined
    );
  }

  reduce(
    callback: (accumulator: T, value: T, index: number, list: UdonList<T>) => T,
  ): T;
  reduce<U>(
    callback: (accumulator: U, value: T, index: number, list: UdonList<T>) => U,
    initial: U,
  ): U;
  reduce(
    callback: (
      accumulator: never,
      value: T,
      index: number,
      list: UdonList<T>,
    ) => unknown,
    ...initial: [] | [unknown]
  ): unknown {
    if (initial.length === 0 && this.items.length === 0) {
      throw new TypeError("reduce of an empty list with no initial value");
    }
    let accumulator: unknown =
      initial.length === 1 ? initial[0] : copyValue(this.items[0]);
    const first = initial.length === 1 ? 0 : 1;
    this.walk((value, index) => {
      if (index < first) return;
      accumulator = (
        callback as (a: unknown, v: T, i: number, l: UdonList<T>) => unknown
      )(accumulator, value, index, this);
    });
    return accumulator;
  }

  *[Symbol.iterator](): Iterator<T> {
    for (let i = 0; i < this.items.length; i++)
      yield copyValue(this.items[i] as T);
  }

  toArray(): T[] {
    return this.items.map(copyValue);
  }

  toNative(): UdonArray<T> {
    const projection = listNativeCopies.get(this);
    if (projection) return projection.copy(this.items) as UdonArray<T>;
    const copy = this.items.map(copyValue);
    const native = Object.create(UdonArray.prototype, {
      length: { value: copy.length },
    }) as UdonArray<T>;
    const proxy = new Proxy(native, {
      ...fixedProperties,
      get(target, property, receiver) {
        const index = nativeIndexFromProperty(property);
        if (index !== undefined) {
          if (!isNativeIndexInBounds(index, copy.length)) {
            throw new RangeError("index outside the bounds of the array");
          }
          return copyValue(copy[index]);
        }
        return Reflect.get(target, property, receiver);
      },
      set(_target, property, value) {
        const index = nativeIndexFromProperty(property);
        if (index !== undefined) {
          if (!isNativeIndexInBounds(index, copy.length)) {
            throw new RangeError("index outside the bounds of the array");
          }
          copy[index] = copyValue(value);
          return true;
        }
        return fixedProperties.set();
      },
    });
    return registerNativeArray(proxy, null);
  }

  private position(index: number, limit: number): number {
    const at = exactInt32(index, "index");
    if (at < 0 || at >= limit) throw new RangeError("index outside the list");
    return at;
  }

  private grow(target: number): void {
    const fill = this.known;
    if (target > this.items.length && fill === undefined) {
      throw new TypeError(
        "the element default(T) is unknown; pass defaultValue",
      );
    }
    while (this.items.length < target)
      this.items.push(copyValue((fill as { value: T }).value));
  }

  private derive(items: T[], fallback?: { value: T }): UdonList<T> {
    const known = this.known ?? fallback;
    const result = UdonList.fromItems(items, known ? [known.value] : []);
    const projection = listNativeCopies.get(this);
    if (projection) listNativeCopies.set(result, projection);
    return result;
  }

  /** Visits `[0, length)`; the Udon compiler refuses a callback that changes the length. */
  private walk(
    visit: (value: T, index: number) => unknown,
    stopOnTruthy = false,
  ): unknown {
    const length = this.items.length;
    const calls = this.lengthCalls;
    for (let i = 0; i < length; i++) {
      const result = visit(copyValue(this.items[i] as T), i);
      if (this.lengthCalls !== calls) {
        throw new TypeError(
          "a callback must not change the length of the list",
        );
      }
      if (stopOnTruthy && result) return true;
    }
    return undefined;
  }
}
