import { createHash } from "node:crypto";

/** The lowercase hexadecimal SHA-256 spelling used by compiler and tool records. */
export function isSha256Digest(value: unknown): value is string {
  return typeof value === "string" && /^[0-9a-f]{64}$/.test(value);
}

/** Hash authenticated file bytes without an intermediate text conversion. */
export function sha256Bytes(bytes: Buffer): string {
  return createHash("sha256").update(bytes).digest("hex");
}
