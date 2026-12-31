/** Rust supports exact 0..255 Number literal assertions as native Byte storage. */
export type UdonByte = number & { readonly __brand: "UdonByte" };

/**
 * Compile-time intrinsic: TypeUdon replaces the call with the name its argument ends in. A
 * JavaScript run has no argument name to read, so it needs the same rewrite.
 */
export function nameof(_value: unknown): string {
  throw new Error("nameof is replaced at compile time");
}

export type UdonChar = string & { readonly __brand: "UdonChar" };

export type UdonInt = bigint & { readonly __brand: "UdonInt" };

export enum EventTiming {
  Update = 0,
  LateUpdate = 1,
  PostLateUpdate = 2,
  FixedUpdate = 3,
}

export type UdonUInt = bigint & { readonly __brand: "UdonUInt" };

export type UdonFloat = number & { readonly __brand: "UdonFloat" };

export type UdonDouble = number & { readonly __brand: "UdonDouble" };

export type UdonLong = bigint & { readonly __brand: "UdonLong" };

export type UdonULong = bigint & { readonly __brand: "UdonULong" };

/** The shared numeric path for the two signed Int32 converter entry points. */
function signedIntFromNumber(value: number): UdonInt {
  if (!Number.isFinite(value)) {
    return BigInt(0) as UdonInt;
  }
  const truncated = Math.trunc(value);
  const clamped = Math.max(-2147483648, Math.min(2147483647, truncated));
  return BigInt(clamped) as UdonInt;
}

export class UdonTypeConverters {
  static toUdonByte(value: number): UdonByte {
    if (!Number.isFinite(value)) {
      return 0 as UdonByte;
    }
    const clamped = Math.floor(Math.max(0, Math.min(255, value)));
    return clamped as UdonByte;
  }

  static toUdonInt(value: number | bigint): UdonInt {
    if (typeof value === "bigint") {
      const min = BigInt("-2147483648");
      const max = BigInt("2147483647");
      const clamped = value < min ? min : value > max ? max : value;
      return clamped as UdonInt;
    }
    return signedIntFromNumber(value);
  }

  static truncToUdonInt(value: number): UdonInt {
    return signedIntFromNumber(value);
  }

  static toUdonUInt(value: number | bigint): UdonUInt {
    if (typeof value === "bigint") {
      const max = BigInt("4294967295");
      const clamped = value < BigInt(0) ? BigInt(0) : value > max ? max : value;
      return clamped as UdonUInt;
    }
    if (!Number.isFinite(value)) {
      return BigInt(0) as UdonUInt;
    }
    const truncated = Math.trunc(value);
    const clamped = Math.max(0, Math.min(4294967295, truncated));
    return BigInt(clamped) as UdonUInt;
  }

  static toUdonFloat(value: number): UdonFloat {
    if (!Number.isFinite(value)) {
      return 0 as UdonFloat;
    }
    return Math.fround(value) as UdonFloat;
  }

  static toUdonDouble(value: number): UdonDouble {
    if (!Number.isFinite(value)) {
      return 0 as UdonDouble;
    }
    return value as UdonDouble;
  }

  static toUdonLong(value: bigint): UdonLong {
    const min = BigInt("-9223372036854775808");
    const max = BigInt("9223372036854775807");
    const clamped = value < min ? min : value > max ? max : value;
    return clamped as UdonLong;
  }

  static toUdonULong(value: bigint): UdonULong {
    const max = BigInt("18446744073709551615");
    const clamped = value < BigInt(0) ? BigInt(0) : value > max ? max : value;
    return clamped as UdonULong;
  }

  static numberToUdonLong(value: number): UdonLong {
    if (!Number.isFinite(value)) {
      throw new Error(
        `Cannot convert ${value} to UdonLong: value must be finite`,
      );
    }
    return UdonTypeConverters.toUdonLong(BigInt(Math.trunc(value)));
  }

  static numberToUdonULong(value: number): UdonULong {
    if (!Number.isFinite(value)) {
      throw new Error(
        `Cannot convert ${value} to UdonULong: value must be finite`,
      );
    }
    return UdonTypeConverters.toUdonULong(
      BigInt(Math.max(0, Math.trunc(value))),
    );
  }
}

export type UdonSynced = Syncable;

export type Syncable = unknown;

/** The machines that run a network event, with the values of the SDK's `NetworkEventTarget`. */
export enum NetworkEventTarget {
  All = 0,
  Owner = 1,
  Others = 2,
  Self = 3,
}

export type UdonEventArg = unknown;

export type UdonSyncMode = "None" | "Linear" | "Smooth";

export type UdonSyncType = "Continuous" | "Manual";
