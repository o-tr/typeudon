/** Copy only the actual value-struct classes supplied by the owning environment.
 * The native typed backing stores structs by value; reference elements retain their identity.
 */
export function valueStructCopier(
  structs: readonly (abstract new (...args: never[]) => object)[],
) {
  return function copyValue<V>(value: V): V {
    if (
      typeof value !== "object" ||
      value === null ||
      !structs.some((struct) => value instanceof struct)
    ) {
      return value;
    }
    const copy = Object.create(Object.getPrototypeOf(value));
    for (const [key, member] of Object.entries(value)) {
      copy[key] = copyValue(member);
    }
    return copy;
  };
}
