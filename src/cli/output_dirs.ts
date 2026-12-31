import fs from "node:fs";
import path from "node:path";
import {
  compilerPathProblem,
  compilerPathSpellingProblem,
  strictLogicalRealpathText,
} from "../transpiler/compiler_path.js";
import { acquireOutputManifestLock } from "../transpiler/output_lock.js";
import {
  isOutputRecordMap,
  writeAtomicOutputRecord,
} from "../transpiler/output_record.js";
import { readUtf8RegularFile } from "../transpiler/regular_file.js";

const RECORD_NAME = ".typeudon-inputs.json";
const RECORD_SCHEMA = "typeudon-input-directories/v1";

/**
 * The directory under the output root that holds an input's programs. It is chosen the first time
 * the input is compiled and recorded in the output root, so that the other `-i` inputs of a later
 * run cannot move it and leave stale programs behind.
 *
 * Inputs are recorded relative to the output root, so that moving a project together with its
 * output keeps the record. A directory whose input no longer exists is free to be chosen again.
 */
export function claimOutputDirectory(
  outputRoot: string,
  resolvedInput: string,
): string {
  const rootProblem = compilerPathProblem(
    outputRoot,
    "outputRoot",
    "batch-directory",
  );
  if (rootProblem) throw new TypeError(rootProblem);
  const inputProblem = compilerPathProblem(
    resolvedInput,
    "resolvedInput",
    "batch-directory",
  );
  if (inputProblem) throw new TypeError(inputProblem);
  // Preserve the input leaf spelling; only its parent has historically been resolved.
  strictLogicalRealpathText(
    path.dirname(resolvedInput),
    "resolvedInput parent",
  );
  fs.mkdirSync(outputRoot, { recursive: true });
  strictLogicalRealpathText(outputRoot, "outputRoot");
  const release = acquireOutputManifestLock(outputRoot);
  try {
    const recordPath = path.join(outputRoot, RECORD_NAME);
    const record = readRecord(recordPath);
    // Real paths, so that a link spelling of the output root or of a parent directory records the
    // same text. The input's own last name is kept as written: an input that is a link keeps its
    // directory when the link is pointed somewhere else.
    // The lock may have waited; resolve again before computing the actual record.
    const root = strictLogicalRealpathText(outputRoot, "outputRoot");
    const inputParent = strictLogicalRealpathText(
      path.dirname(resolvedInput),
      "resolvedInput parent",
    );
    const input = path
      .relative(root, path.join(inputParent, path.basename(resolvedInput)))
      .split(path.sep)
      .join("/");
    // The same directory under another spelling (letter case, a link) is the same input, but only
    // when no entry names it exactly.
    const identity = directoryIdentity(resolvedInput);
    const entries = [...record];
    const match =
      entries.find(([, recorded]) => recorded === input) ??
      (identity === undefined
        ? undefined
        : entries.find(
            ([, recorded]) =>
              directoryIdentity(path.resolve(root, recorded)) === identity,
          ));
    if (match !== undefined) return checkedOutputDirectory(root, match[0]);
    const present = (recorded: string) =>
      directoryIdentity(path.resolve(root, recorded)) !== undefined;
    const used = new Set<string>();
    for (const [name, recorded] of record) {
      if (present(recorded))
        used.add(path.join(...name.split("/")).toLowerCase());
    }
    const name = checkedOutputDirectory(
      root,
      encodedOutputDirectory(outputDirName(resolvedInput, used)),
    );
    // The entries of inputs that are gone give up every directory the new one touches.
    for (const [other, recorded] of record) {
      if (
        !present(recorded) &&
        overlaps(path.join(...other.split("/")), name)
      ) {
        record.delete(other);
      }
    }
    record.set(encodedOutputDirectory(name), input);
    writeAtomicOutputRecord(recordPath, {
      schema: RECORD_SCHEMA,
      directories: Object.fromEntries(record),
    });
    return name;
  } finally {
    release();
  }
}

/**
 * The shortest suffix of the input's path that is not in `used` (lower-cased names) and neither
 * contains nor lies inside one that is; `used` gains the result.
 */
export function outputDirName(
  resolvedInput: string,
  used: Set<string>,
): string {
  const segments = resolvedInput
    .slice(path.parse(resolvedInput).root.length)
    .split(path.sep)
    .filter((segment) => segment.length > 0);
  for (let depth = 1; depth <= segments.length; depth += 1) {
    const candidate = path.join(...segments.slice(-depth));
    if (claimOutputName(candidate, used)) return candidate;
  }
  const base = segments.at(-1) ?? "input";
  for (let suffix = 2; ; suffix += 1) {
    const candidate = `${base}-${suffix}`;
    if (claimOutputName(candidate, used)) return candidate;
  }
}

/** The writer and reader reserve names by the same allocation policy. */
function claimOutputName(candidate: string, used: Set<string>): boolean {
  const key = candidate.toLowerCase();
  for (const other of used) {
    if (overlaps(other, key)) return false;
  }
  used.add(key);
  return true;
}

function encodedOutputDirectory(name: string): string {
  return name.split(path.sep).join("/");
}

/** A persisted output name must be a canonical spelling of a non-root allocation. */
function decodedOutputDirectory(name: string): string | undefined {
  const segments = name.split("/");
  if (
    path.isAbsolute(name) ||
    segments.some(
      (segment) => segment === "" || segment === "." || segment === "..",
    )
  )
    return undefined;
  const candidate = path.join(...segments);
  // Preserve the current platform's path semantics, without normalizing aliases.
  if (encodedOutputDirectory(candidate) !== name) return undefined;
  return candidate;
}

/**
 * The explicitly requested root is allowed to resolve through a link, but an
 * automatically allocated descendant must be a real directory or not yet exist.
 * Inspect each component before traversing it; this is a stable-path check, not
 * protection against concurrent replacement after the claim.
 */
function checkedOutputDirectory(root: string, encodedName: string): string {
  const name = decodedOutputDirectory(encodedName);
  const invalid = (directory: string) =>
    new Error(
      `Invalid allocated output directory ${directory}: expected a directory without symbolic links below the output root.`,
    );
  if (name === undefined) throw invalid(encodedName);
  let directory = root;
  for (const component of name.split(path.sep)) {
    directory = path.join(directory, component);
    const info = fs.lstatSync(directory, { throwIfNoEntry: false });
    if (info === undefined) break;
    if (!info.isDirectory() || info.isSymbolicLink()) throw invalid(directory);
  }
  return name;
}

/** Whether one of two relative directories is, or lies inside, the other, ignoring letter case. */
function overlaps(left: string, right: string): boolean {
  const [a, b] = [left.toLowerCase(), right.toLowerCase()];
  return (
    a === b ||
    a.startsWith(`${b}${path.sep}`) ||
    b.startsWith(`${a}${path.sep}`)
  );
}

/** Undefined when there is no directory there, or none that can be looked at. */
function directoryIdentity(directory: string): string | undefined {
  try {
    const stat = fs.statSync(directory, { bigint: true });
    return stat.isDirectory() ? `${stat.dev}:${stat.ino}` : undefined;
  } catch {
    // Why not fail: a stale entry that became a link loop or unreadable would stop every other
    // input's compile.
    return undefined;
  }
}

function readRecord(recordPath: string): Map<string, string> {
  const invalid = () =>
    new Error(
      `Invalid input directory record ${recordPath}. Delete it to choose output directories again.`,
    );
  const text = readUtf8RegularFile(recordPath, invalid);
  if (text === undefined) return new Map();
  let parsed: unknown;
  try {
    parsed = JSON.parse(text);
  } catch {
    throw invalid();
  }
  const { schema, directories } = (parsed ?? {}) as Record<string, unknown>;
  if (schema !== RECORD_SCHEMA || !isOutputRecordMap(directories)) {
    throw invalid();
  }
  const record = new Map<string, string>();
  const used = new Set<string>();
  for (const [name, input] of Object.entries(directories)) {
    if (
      typeof input !== "string" ||
      compilerPathSpellingProblem(name) !== undefined ||
      compilerPathSpellingProblem(input) !== undefined
    )
      throw invalid();
    const outputName = decodedOutputDirectory(name);
    if (outputName === undefined || !claimOutputName(outputName, used))
      throw invalid();
    record.set(name, input);
  }
  return record;
}
