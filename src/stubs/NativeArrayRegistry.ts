export type NativeElement = number | boolean | bigint | string;
export interface NativeArrayStorage {
  readonly kind:
    | "Number"
    | "Boolean"
    | "Int32"
    | "Int64"
    | "Byte"
    | "Single"
    | "String";
  readonly length: number;
  readonly zero: NativeElement;
  read(index: number): NativeElement;
  write(index: number, value: NativeElement): void;
}
// A real allocation may establish ownership without proving its erased element kind.
const storage = new WeakMap<object, NativeArrayStorage | null>();

/** The owner registers the actual created carrier, not its prototype or contents. */
export function registerNativeArray<T extends object>(
  carrier: T,
  data: NativeArrayStorage | null,
): T {
  storage.set(carrier, data);
  return carrier;
}

/** The scalar storage authority deliberately excludes opaque registered carriers. */
export function getNativeArray(value: unknown): NativeArrayStorage | undefined {
  return typeof value === "object" && value !== null
    ? (storage.get(value) ?? undefined)
    : undefined;
}

/** Null retains the existing caller-side null fault; all other inputs need ownership. */
export function isNativeArrayCarrierOrNull(value: unknown): boolean {
  return value === null || (typeof value === "object" && storage.has(value));
}

export function requireNativeArrayCarrier(
  value: unknown,
  TypeErrorType: TypeErrorConstructor,
): void {
  if (!isNativeArrayCarrierOrNull(value))
    throw new TypeErrorType("expected native array");
}

// Only the checked host can supply the scalar allocator. Erased lists keep
// their independent opaque copy even when every element looks numeric.
export const listNativeCopies = new WeakMap<
  object,
  {
    kind: NativeArrayStorage["kind"];
    copy(items: readonly unknown[]): object;
  } | null
>();
