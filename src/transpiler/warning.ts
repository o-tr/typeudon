import { isProtocolString } from "./protocol_text.js";

/** Behaviour of a program that differs between Mono and IL2CPP. */
export interface CompilerWarning {
  code: string;
  message: string;
}

export function isWarning(value: unknown): value is CompilerWarning {
  if (typeof value !== "object" || value === null) return false;
  const warning = value as Record<string, unknown>;
  return isProtocolString(warning.code) && isProtocolString(warning.message);
}
