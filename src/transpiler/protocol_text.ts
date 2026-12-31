import { isUtf8 } from "node:buffer";

/** Decode machine protocol bytes without substituting malformed UTF-8. */
export function strictProtocolText(bytes: Buffer): string | undefined {
  return isUtf8(bytes) ? bytes.toString("utf8") : undefined;
}

/** A consumed JSON string from the Rust producer must be Unicode scalar text.
 * Valid UTF-8 JSON bytes alone do not exclude escaped unpaired surrogates. */
export function isProtocolString(value: unknown): value is string {
  return typeof value === "string" && value.isWellFormed();
}
