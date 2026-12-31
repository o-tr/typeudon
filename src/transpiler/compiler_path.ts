import fs from "node:fs";
import path from "node:path";
import { strictProtocolText } from "./protocol_text.js";

/** The source list uses a line protocol; directories use filesystem/argv paths. */
type CompilerPathMode =
  | "source-list"
  | "absolute-directory"
  | "batch-directory"
  | "argv";

/** One string spelling contract for filesystem/argv/protocol paths. */
export function compilerPathSpellingProblem(
  value: string,
): "null-byte" | "not-utf8" | undefined {
  if (value.includes("\0")) return "null-byte";
  if (!value.isWellFormed()) return "not-utf8";
  return undefined;
}

/** Check spelling before filesystem or UTF-8 conversion; never resolve or normalize it. */
export function compilerPathProblem(
  value: unknown,
  label: string,
  mode: CompilerPathMode,
): string | undefined {
  if (typeof value !== "string") {
    return `${label} must be a string.`;
  }
  const subject = mode === "source-list" ? "A source path" : label;
  if (mode === "source-list" && /[\r\n]/.test(value)) {
    return `${subject} must not contain a line break: ${JSON.stringify(value)}`;
  }
  if (
    (mode === "source-list" || mode === "absolute-directory") &&
    !path.isAbsolute(value)
  ) {
    return mode === "source-list"
      ? `${subject} must be an absolute path: ${JSON.stringify(value)}`
      : `${subject} must be an absolute path.`;
  }
  const spelling = compilerPathSpellingProblem(value);
  if (spelling === "null-byte") {
    return `${subject} must not contain a null byte: ${JSON.stringify(value)}`;
  }
  if (spelling === "not-utf8") {
    return `${subject} must be representable as UTF-8: ${JSON.stringify(value)}`;
  }
  return undefined;
}

/** Compare the actual resolved native path, not its decoded string or inode. */
export function sameNativePath(left: string, right: string): boolean {
  if (
    compilerPathProblem(left, "left", "batch-directory") !== undefined ||
    compilerPathProblem(right, "right", "batch-directory") !== undefined
  )
    return false;
  try {
    // Native path bytes distinguish filesystem names that decode to the same
    // replacement characters. Valid link spellings to one target still match.
    return nativeRealpath(left).equals(nativeRealpath(right));
  } catch {
    return false;
  }
}

export function nativeRealpath(value: string): Buffer {
  return fs.realpathSync.native(value, { encoding: "buffer" });
}

/** Preserve a logical realpath spelling only when the resolved native path
 * is representable as UTF-8 and both spellings denote the same native path.
 * This retains ordinary realpath's outer lexical normalization, rather than
 * substituting a different path authority when a symlink target disagrees. */
export function strictLogicalRealpathText(
  value: string,
  label: string,
): string {
  const native = nativeRealpath(path.resolve(value));
  if (strictProtocolText(native) === undefined) {
    throw new Error(
      "Resolved " + label + " is not valid UTF-8: " + JSON.stringify(value),
    );
  }
  const logical = fs.realpathSync(value);
  if (!native.equals(nativeRealpath(logical))) {
    throw new Error(
      "Resolved " +
        label +
        " differs from its native path: " +
        JSON.stringify(value),
    );
  }
  return logical;
}
