// Existing named Color values, shared between the published stub and the trusted Node runtime.
// Keep the scalar lanes immutable; each API decides its own value-object lifetime.
export const COLOR_NAMED_LANES = Object.freeze({
  white: Object.freeze([1, 1, 1, 1] as const),
  black: Object.freeze([0, 0, 0, 1] as const),
  red: Object.freeze([1, 0, 0, 1] as const),
  green: Object.freeze([0, 1, 0, 1] as const),
  blue: Object.freeze([0, 0, 1, 1] as const),
  // The measured Single lanes differ from the rounded decimals on the reference page.
  yellow: Object.freeze([1, 0.92156863, 0.015686275, 1] as const),
  cyan: Object.freeze([0, 1, 1, 1] as const),
  magenta: Object.freeze([1, 0, 1, 1] as const),
  gray: Object.freeze([0.5, 0.5, 0.5, 1] as const),
  grey: Object.freeze([0.5, 0.5, 0.5, 1] as const),
  clear: Object.freeze([0, 0, 0, 0] as const),
});
