import { isUInt32 } from "./numeric_domain.js";

/**
 * How async code is split across frames. `false` compiles every async function atomically.
 * `timeMs` ends a slice by elapsed wall-clock time (`clockInterval` is the number of instructions
 * between two readings of the clock, default 2048); `budget` alone ends it by instruction count.
 * `callees` also makes synchronous callees that loop suspendable.
 */
export type SliceOption =
  | false
  | true
  | { timeMs?: number; clockInterval?: number; callees?: boolean }
  | { budget: number; callees?: boolean };

/** The slice time used when slicing is on and no limit is named: about half of an 11 ms frame. */
export const DEFAULT_SLICE_TIME_MS = 5;

/** The compiler's slicing flags for a request; empty when slicing is off. */
export function sliceArguments(slice: SliceOption | undefined): string[] {
  if (slice === false) return [];
  if (
    slice !== undefined &&
    slice !== true &&
    (typeof slice !== "object" || slice === null || Array.isArray(slice))
  ) {
    throw new TypeError("slice must be a boolean or an options object");
  }
  const spec = slice === undefined || slice === true ? {} : slice;
  const callees = spec.callees;
  if (callees !== undefined && typeof callees !== "boolean") {
    throw new TypeError("slice.callees must be a boolean");
  }
  const positive = (name: string, value: unknown, allowZero: boolean) => {
    if (!isUInt32(value) || (!allowZero && value === 0)) {
      throw new TypeError(
        `slice.${name} must be ${allowZero ? "a non-negative" : "a positive"} integer that fits UInt32`,
      );
    }
    return String(value);
  };
  const args: string[] = [];
  if ("budget" in spec) {
    if ("timeMs" in spec || "clockInterval" in spec) {
      throw new TypeError("slice.budget cannot be combined with timeMs");
    }
    args.push("--slice-budget", positive("budget", spec.budget, false));
  } else {
    const timed = spec as { timeMs?: number; clockInterval?: number };
    const timeMs = timed.timeMs;
    args.push(
      "--slice-time-ms",
      positive(
        "timeMs",
        timeMs === undefined ? DEFAULT_SLICE_TIME_MS : timeMs,
        true,
      ),
    );
    const clockInterval = timed.clockInterval;
    if (clockInterval !== undefined) {
      args.push(
        "--slice-budget",
        positive("clockInterval", clockInterval, false),
      );
    }
  }
  if (callees === true) args.push("--slice-callees");
  return args;
}

/** A caller-selected timeout is a positive safe integer in milliseconds. */
export function isCompilerTimeoutMs(value: number): boolean {
  return Number.isSafeInteger(value) && value > 0;
}

/** Validate options shared by direct requests and batches, including batches with no entries. */
export function validatedCompilerOptions(request: {
  slice?: SliceOption;
  optimize?: boolean;
  sourceMaps?: boolean;
}) {
  const slice = request.slice;
  const sliceArgs = sliceArguments(slice);
  if (Object.hasOwn(request, "runtime")) {
    throw new TypeError("Unsupported compiler option: runtime");
  }
  const readFlag = (flag: "optimize" | "sourceMaps") => {
    const value = request[flag];
    if (value !== undefined && typeof value !== "boolean") {
      throw new TypeError(`${flag} must be a boolean`);
    }
    return value !== false;
  };
  return {
    sliceArgs,
    implicitSlice: slice === undefined,
    optimize: readFlag("optimize"),
    sourceMaps: readFlag("sourceMaps"),
  };
}
