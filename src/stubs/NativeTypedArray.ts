const typedArrayPrototype = Object.getPrototypeOf(Uint8Array.prototype);
const typedArrayTag = Object.getOwnPropertyDescriptor(
  typedArrayPrototype,
  Symbol.toStringTag,
)?.get;
const typedArrayLength = Object.getOwnPropertyDescriptor(
  typedArrayPrototype,
  "length",
)?.get;
/** Nominal byte storage check, including independent realms.
 * Invoke the intrinsic TypedArray tag getter, not a value's user-overridable tag.
 */
export function isUint8Array(value: unknown): value is Uint8Array {
  return (
    typeof value === "object" &&
    value !== null &&
    typedArrayTag?.call(value) === "Uint8Array"
  );
}
/** Physical extent; each adapter authenticates its element kind separately.
 * The intrinsic getter ignores user length properties and preserves detached/empty views.
 */
export function nativeTypedArrayLength(value: unknown): number {
  if (typedArrayLength === undefined)
    throw new TypeError("native typed-array length unavailable");
  return typedArrayLength.call(value);
}
