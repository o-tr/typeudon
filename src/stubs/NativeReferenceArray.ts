import type { UdonInt } from "./UdonTypes.js";

/** Fixed, initially-null reference slots for nominal CLR array stubs.
 * Each wrapper owns its own slots; the public array types stay distinct. */
export function createNullableReferenceSlots<T>(length: UdonInt): (T | null)[] {
  if (length < 0n) {
    throw new Error("System.OverflowException: array size");
  }
  return new Array<T | null>(Number(length)).fill(null);
}

export function referenceSlotsLength(slots: readonly unknown[]): UdonInt {
  return BigInt(slots.length) as UdonInt;
}

function checkedIndex(slots: readonly unknown[], index: UdonInt): number {
  if (index < 0n || index >= BigInt(slots.length)) {
    throw new Error("System.IndexOutOfRangeException: index");
  }
  return Number(index);
}

export function getReferenceSlot<T>(
  slots: readonly (T | null)[],
  index: UdonInt,
): T | null {
  return slots[checkedIndex(slots, index)] as T | null;
}

export function setReferenceSlot<T>(
  slots: (T | null)[],
  index: UdonInt,
  value: T | null,
): void {
  slots[checkedIndex(slots, index)] = value;
}
