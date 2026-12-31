/** The canonical numeric property spelling shared by native collection proxies.
 * Element storage, reported faults and ordinary member policies belong to each collection.
 */
export function nativeIndexFromProperty(
  property: PropertyKey,
): number | undefined {
  if (typeof property !== "string" || property === "") return undefined;
  const index = Number(property);
  return String(index) === property ? index : undefined;
}

/** An exact numeric index within the observed native storage extent. */
export function isNativeIndexInBounds(index: number, length: number): boolean {
  return Number.isInteger(index) && index >= 0 && index < length;
}

/** A fixed native-array proxy does not define or delete properties.
 * Writable element storage overrides only the canonical index assignment.
 * Use the owning module's error constructor to retain its realm.
 */
export function fixedNativeArrayProperties(ErrorType: TypeErrorConstructor) {
  const reject = (): never => {
    throw new ErrorType("native arrays have fixed storage");
  };
  return { set: reject, defineProperty: reject, deleteProperty: reject };
}

/** List numeric rules; callers supply their own realm's error and coercion authority. */
export function listNumericDomain(
  rangeError: RangeErrorConstructor,
  numberType: NumberConstructor,
) {
  const INT32_MAX = 2147483647;
  const INT32_MIN = -2147483648;

  function exactInt32(value: unknown, what: string): number {
    if (
      typeof value !== "number" ||
      !numberType.isInteger(value) ||
      value < INT32_MIN ||
      value > INT32_MAX
    ) {
      throw new rangeError(`${what} must be an Int32 integer`);
    }
    return value;
  }

  function nonNegativeInt32(value: unknown, what: string): number {
    const n = exactInt32(value, what);
    if (n < 0) throw new rangeError(`${what} must not be negative`);
    return n;
  }

  /** `ToIntegerOrInfinity` followed by the relative-index clamp of `Array.prototype` methods. */
  function relativeBound(
    value: number | undefined,
    length: number,
    fallback: number,
  ): number {
    if (value === undefined) return fallback;
    const number = numberType(value);
    const integer = numberType.isNaN(number) ? 0 : Math.trunc(number);
    if (integer < 0) return Math.max(length + integer, 0);
    return Math.min(integer, length);
  }

  function checkLength(length: number): number {
    if (length > INT32_MAX) throw new rangeError("list length exceeds Int32");
    return length;
  }
  return { exactInt32, nonNegativeInt32, relativeBound, checkLength };
}
