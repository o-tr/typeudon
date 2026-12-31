import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import {
  BATCH_RECEIPT_SCHEMA_VERSION,
  hasCompleteBatchReceipt,
  LEGACY_BATCH_SCHEMA_VERSION,
} from "./batch_receipt.js";
import {
  isCompilerTimeoutMs,
  type SliceOption,
  validatedCompilerOptions,
} from "./compiler_options.js";
import {
  compilerPathProblem,
  compilerPathSpellingProblem,
} from "./compiler_path.js";
import { isSha256Digest, sha256Bytes } from "./digest.js";
import { NativeDirectory } from "./directory_root.js";
import { isUInt32 } from "./numeric_domain.js";
import { isSafeTASMOutputName, outputNameKey } from "./output_name.js";
import { createOwnedDirectory } from "./owned_directory.js";
import { isProtocolString, strictProtocolText } from "./protocol_text.js";
import { readObservedRegularFile } from "./regular_file.js";
import { findPackagedToolBinary } from "./tool_manifest.js";
import { type CompilerWarning, isWarning } from "./warning.js";

export type {
  BatchCompilerOptions,
  BatchCompilerResult,
} from "./batch_compiler.js";
export { BatchCompiler } from "./batch_compiler.js";
export {
  DEFAULT_SLICE_TIME_MS,
  type SliceOption,
  sliceArguments,
} from "./compiler_options.js";
export type { CompilerWarning } from "./warning.js";

/** The complete success schema requested by this wrapper. V1 is failure evidence only. */
export const COMPILER_BATCH_SCHEMA_VERSION = BATCH_RECEIPT_SCHEMA_VERSION;

export type CompilerDiagnosticStage = "link" | "frontend" | "backend";
export type CompilerDiagnosticCode =
  | "TYPESCRIPT_DIAGNOSTIC"
  | "IO_ERROR"
  | "UNSUPPORTED"
  | "PROJECT_LIMIT"
  | "BUDGET_EXCEEDED"
  | "INTERNAL_ERROR";

export interface CompilerDiagnosticLocation {
  sourcePath: string;
  /** UTF-16 code-unit offset, matching TypeScript's source positions. */
  start: number;
  length: number;
  /** One-based source line and column; the column counts UTF-16 code units. */
  line: number;
  column: number;
}

/** One failed source of a batch, as the compiler attributes it. */
export interface CompilerDiagnostic {
  /** The entry file that was being compiled. */
  source: string;
  message: string;
  stage?: CompilerDiagnosticStage;
  /** Absent for a rejection the compiler cannot classify with certainty. */
  code?: CompilerDiagnosticCode;
  /** The file the failure is known to be in; absent when it cannot be named reliably. */
  sourcePath?: string;
  location?: CompilerDiagnosticLocation;
}

export interface CompilerRunnerOptions {
  binaryPath?: string;
  command?: string;
  argsPrefix?: string[];
  cwd?: string;
  /** Deadline for a direct compiler child. A timeout forcibly stops it; descendants are not supervised. */
  timeoutMs?: number;
}

export interface CompilerRequest {
  /** Absolute entry files. Declaration files are not entries. */
  sources: readonly string[];
  /** The directory the compiler writes `<ClassName>.tasm` into; it must exist. */
  outputDirectory: string;
  optimize?: boolean;
  /** Whether each `.tasm` ends with the map from EXTERN addresses to TypeScript places; default true. */
  sourceMaps?: boolean;
  /**
   * Frame slicing of async code. Left out, async code is sliced by time (`DEFAULT_SLICE_TIME_MS`)
   * and a program the compiler cannot slice is compiled atomically instead, with a
   * `SLICING_UNAVAILABLE` warning on its output; the other programs stay sliced. Asked for
   * explicitly (`true` or an object), a program that cannot be sliced fails. `false` turns slicing
   * off.
   */
  slice?: SliceOption;
}

export interface CompilerOutput {
  /**
   * The program's name, which is its file's name. It is the class's name unless the program is a
   * variant of a class (`specializes`).
   */
  className: string;
  /**
   * The class this program is a variant of, for a program the compiler derived from another
   * program of the batch (a sub-behaviour built with arguments). `sourcePath` is then the file
   * that holds the class, which need not be one of the request's sources.
   */
  specializes?: string;
  sourcePath: string;
  outputName: string;
  tasmPath: string;
  tasmSha256: string;
  tasm: string;
  warnings: CompilerWarning[];
}

export interface CompilerResult {
  outputs: CompilerOutput[];
  /** Entry files that declare no behaviour class: helper modules with no program of their own. */
  skipped: string[];
}

export class CompilerError extends Error {
  readonly diagnostics: readonly CompilerDiagnostic[];

  constructor(
    message: string,
    diagnostics: readonly CompilerDiagnostic[] = [],
  ) {
    super(message);
    this.name = "CompilerError";
    this.diagnostics = diagnostics;
  }
}

const DIAGNOSTIC_STAGES: readonly string[] = ["link", "frontend", "backend"];
const DIAGNOSTIC_CODES: readonly string[] = [
  "TYPESCRIPT_DIAGNOSTIC",
  "IO_ERROR",
  "UNSUPPORTED",
  "PROJECT_LIMIT",
  "BUDGET_EXCEEDED",
  "INTERNAL_ERROR",
];

/**
 * The time a batch is allowed when the caller names no limit: a base for the process and a small
 * project, plus an allowance for each source. One limit for the whole batch would stop a large
 * project that is compiling normally, while a limit that grows with the batch still stops a
 * compiler that hangs. The release compiler took 16 ms per source on average and 30 ms at most,
 * so 250 ms per source leaves a wide margin on a slower machine.
 */
export function defaultTimeoutMs(sourceCount: number): number {
  return 60_000 + 250 * sourceCount;
}

/** Resolve a caller's timeout through the same validation, even when no child is needed. */
export function compilerTimeoutMs(
  requested: number | undefined,
  sourceCount: number,
): number {
  const timeoutMs = requested ?? defaultTimeoutMs(sourceCount);
  if (!isCompilerTimeoutMs(timeoutMs)) {
    throw new CompilerError("timeoutMs must be a positive safe integer.");
  }
  return timeoutMs;
}

/** Actual abnormal compiler exits before any result was written, eligible for implicit retry. */
const died = new WeakSet<Error>();

export function runCompiler(
  request: CompilerRequest,
  options: CompilerRunnerOptions = {},
): CompilerResult {
  const validated = validatedCompilerOptions(request);
  const { sliceArgs, implicitSlice } = validated;
  const outputDirectory = request.outputDirectory;
  // Slicing that nobody asked for must not turn a program that compiles atomically into a
  // failure, so the compiler decides it per program.
  const implicit = implicitSlice;
  const prepared = prepareCompilerRun(
    request,
    options,
    outputDirectory,
    validated,
  );
  const directory = captureCompilerOutputDirectory(outputDirectory);
  try {
    return runCompilerOnce(
      prepared,
      directory,
      implicit ? [...sliceArgs, "--slice-fallback"] : sliceArgs,
    );
  } catch (error) {
    // A compiler that died without a manifest took every program with it, so no program could
    // decide for itself; one retry without slicing covers a crash that slicing caused.
    if (!implicit || !(error instanceof CompilerError) || !died.has(error)) {
      throw error;
    }
    assertCompilerOutputDirectory(directory, error.diagnostics);
    const result = runCompilerOnce(prepared, directory, []);
    const warning: CompilerWarning = {
      code: "SLICING_UNAVAILABLE",
      message: `Async code was compiled without frame slicing because the compiler died while slicing: ${error.message} Pass slice: false (--no-slice) to stop trying.`,
    };
    return {
      ...result,
      outputs: result.outputs.map((output) => ({
        ...output,
        warnings: [...output.warnings, warning],
      })),
    };
  }
}

/** Validate and capture the logical request before any attempt can launch.
 * The fallback must compile the same source list, not read mutable input again. */
function prepareCompilerRun(
  request: CompilerRequest,
  options: CompilerRunnerOptions,
  outputDirectory: string,
  validated: ReturnType<typeof validatedCompilerOptions>,
) {
  const requestedBinary = options.binaryPath;
  const requestedCommand =
    requestedBinary == null ? options.command : undefined;
  const binaryPath =
    requestedBinary ??
    (requestedCommand === undefined ? findPackagedCompilerBinary() : undefined);
  const command = binaryPath ?? requestedCommand;
  if (!command) {
    throw new CompilerError(
      "Packaged TypeUdon compiler is unavailable; provide binaryPath or command explicitly.",
    );
  }
  const sources = request.sources;
  if (!Array.isArray(sources)) {
    throw new CompilerError("sources must be an array of absolute paths.");
  }
  const sourceCount = sources.length;
  const timeoutMs = compilerTimeoutMs(options.timeoutMs, sourceCount);
  const outputProblem = compilerPathProblem(
    outputDirectory,
    "outputDirectory",
    "absolute-directory",
  );
  if (outputProblem !== undefined) {
    throw new CompilerError(outputProblem);
  }
  if (sourceCount === 0) {
    throw new CompilerError("A compiler request requires at least one source.");
  }
  // Validate each entry as it will be written, without resolving, coercing or normalizing it.
  // The UTF-8, one-path-per-line protocol must not change an entry's identity.
  const sourcePaths: string[] = [];
  for (let index = 0; index < sourceCount; index++) {
    const source = sources[index];
    const problem = compilerPathProblem(
      source,
      `Source path ${index + 1}`,
      "source-list",
    );
    if (problem !== undefined) {
      throw new CompilerError(problem);
    }
    sourcePaths.push(source);
  }
  // Read the remaining child options at the first child assembly, after the
  // output directory check, just as before. The retry reuses the owned prefix.
  let invocation: { args: string[]; cwd: string | undefined } | undefined;
  const childInvocation = () => {
    if (invocation === undefined) {
      const prefix = binaryPath ? undefined : options.argsPrefix;
      if (prefix !== undefined && !Array.isArray(prefix)) {
        throw new CompilerError("argsPrefix must be an array of strings.");
      }
      const args = [...(prefix ?? [])];
      const cwd = options.cwd;
      const check = (value: unknown, label: string) => {
        const problem = compilerPathProblem(value, label, "argv");
        if (problem !== undefined) throw new CompilerError(problem);
      };
      check(command, binaryPath ? "binaryPath" : "command");
      for (const [index, arg] of args.entries()) {
        check(arg, `argsPrefix entry ${index + 1}`);
      }
      if (cwd !== undefined) check(cwd, "cwd");
      args.push(
        "--batch",
        outputDirectory,
        "--optimize",
        validated.optimize ? "true" : "false",
        "--batch-receipt-v2",
        ...(validated.sourceMaps ? ["--source-maps"] : []),
      );
      invocation = { args, cwd };
    }
    return invocation;
  };
  return { command, sourcePaths, timeoutMs, outputDirectory, childInvocation };
}

function captureCompilerOutputDirectory(
  outputDirectory: string,
): NativeDirectory {
  if (!fs.statSync(outputDirectory, { throwIfNoEntry: false })?.isDirectory()) {
    throw new CompilerError(
      `outputDirectory does not exist or is not a directory: ${outputDirectory}`,
    );
  }
  try {
    return NativeDirectory.capture(outputDirectory, "outputDirectory");
  } catch (error) {
    throw new CompilerError(
      error instanceof Error ? error.message : String(error),
    );
  }
}

function assertCompilerOutputDirectory(
  directory: NativeDirectory,
  diagnostics: readonly CompilerDiagnostic[] = [],
): void {
  try {
    directory.assertCurrent();
  } catch (error) {
    throw new CompilerError(
      error instanceof Error ? error.message : String(error),
      diagnostics,
    );
  }
}

function runCompilerOnce(
  prepared: ReturnType<typeof prepareCompilerRun>,
  directory: NativeDirectory,
  sliceArgs: readonly string[],
): CompilerResult {
  const { command, sourcePaths, timeoutMs, outputDirectory, childInvocation } =
    prepared;
  assertCompilerOutputDirectory(directory);
  // A source list file keeps a large project under the operating system's argument limit. It is
  // created inside the `try` so that a failed write still removes its directory.
  let listDirectory: ReturnType<typeof createOwnedDirectory> | undefined;
  let stdout: Buffer;
  let abnormalExitStatus: number | null | undefined;
  try {
    // Concatenated, not joined: `path.join` would collapse `link/..` lexically, but the
    // operating system resolves it through the link, and the directory must be where the
    // compiler is told to write.
    listDirectory = createOwnedDirectory(
      `${outputDirectory}${path.sep}.sources-`,
      directory.physicalPath,
    );
    const listPath = `${listDirectory.path}${path.sep}sources.txt`;
    fs.writeFileSync(listPath, `${sourcePaths.join("\n")}\n`, "utf8");
    const { args: commonArgs, cwd } = childInvocation();
    assertCompilerOutputDirectory(directory);
    const args = [...commonArgs, ...sliceArgs, "--sources-from", listPath];
    const child = spawnSync(command, args, {
      cwd,
      // A refusal is an ordinary outcome that the compiler retries after, and each one captures a
      // backtrace under `RUST_BACKTRACE=1`, about a third of the compile time of a large program.
      // Why not set it inside the compiler: it forbids `unsafe`, which `set_var` needs. Panics
      // still honour `RUST_BACKTRACE`, and an explicit `RUST_LIB_BACKTRACE` wins.
      env: { RUST_LIB_BACKTRACE: "0", ...process.env },
      encoding: "buffer",
      timeout: timeoutMs,
      // A child can handle SIGTERM and leave spawnSync blocked after a timeout or output limit.
      // Both resource-limit aborts forcibly stop the direct child.
      killSignal: "SIGKILL",
      maxBuffer: 64 * 1024 * 1024,
      stdio: ["ignore", "pipe", "pipe"],
    });
    // The failure path below reads `stdout` and `stderr` off the thrown error. Why not
    // `execFileSync`: it returns only stdout, so the compiler's timing lines on a successful run
    // would be lost.
    if (child.error !== undefined) {
      throw Object.assign(child.error, {
        stdout: child.stdout,
        stderr: child.stderr,
      });
    }
    if (child.status !== 0) {
      abnormalExitStatus = child.status;
      throw Object.assign(new Error(`Command failed: ${command}`), {
        stdout: child.stdout,
        stderr: child.stderr,
      });
    }
    stdout = child.stdout;
    forwardTimings(child.stderr.toString("utf8"));
  } catch (error) {
    const response = readManifest(subprocessOutput(error, "stdout"));
    const manifest = response.manifest;
    // A compiler that was stopped, or died, never wrote its manifest, but it reports each source
    // as it goes: what it had found before that is still the author's to read.
    const progress = parseProgress(subprocessOutput(error, "stderr"));
    const diagnostics = (manifest?.failures ?? progress.failures).map(
      toDiagnostic,
    );
    const first = diagnostics[0];
    if (manifest !== undefined && first !== undefined) {
      throw new CompilerError(first.message, diagnostics);
    }
    if (isChildTimeout(error)) {
      const stopped = new CompilerError(
        `The compiler did not finish within ${timeoutMs} ms and was stopped. Raise the limit with --compiler-timeout-ms (or the timeoutMs option).${
          progress.stoppedIn === undefined
            ? ""
            : ` It was compiling ${progress.stoppedIn}.`
        }`,
        diagnostics,
      );
      throw stopped;
    }
    // A numeric nonzero exit with invalid wire bytes is a protocol failure.
    // A signal or host error may have interrupted the byte stream; retain its
    // invocation failure and any valid progress, never the lossy manifest.
    if (typeof abnormalExitStatus === "number" && response.text === undefined) {
      throw new CompilerError(INVALID_MANIFEST_UTF8, diagnostics);
    }
    // Preserve the failed invocation's reason and reported diagnostics. Nonempty protocol output
    // (even incomplete or malformed) is not evidence of a crash before a result was written.
    const stderr = progress.other.trim();
    const crashed = new CompilerError(
      `${
        stderr ||
        (error instanceof Error ? error.message : "Compiler invocation failed")
      }${
        progress.stoppedIn === undefined || diagnostics.length === 0
          ? ""
          : ` (It was compiling ${progress.stoppedIn}.)`
      }`,
      diagnostics,
    );
    if (abnormalExitStatus !== undefined && response.text?.trim() === "")
      died.add(crashed);
    throw crashed;
  } finally {
    listDirectory?.remove();
  }
  const response = readManifest(stdout);
  if (response.text === undefined)
    throw new CompilerError(INVALID_MANIFEST_UTF8);
  const manifest = response.manifest;
  if (manifest === undefined) {
    throw new CompilerError("Compiler returned an unsupported result schema.");
  }
  if (manifest.failures.length > 0) {
    const diagnostics = manifest.failures.map(toDiagnostic);
    throw new CompilerError(diagnostics[0]?.message ?? "", diagnostics);
  }
  assertCompilerOutputDirectory(directory);
  const outputs = manifest.outputs.map((output) =>
    verifyOutput(output, directory),
  );
  refuseAliasingOutputs(outputs);
  assertCompilerOutputDirectory(directory);
  // Every nonempty batch has an output, a skipped helper, or a failure.
  // Do not pass an unaccounted success on to generation publication.
  if (outputs.length === 0 && manifest.skipped.length === 0) {
    throw new CompilerError(
      "Compiler returned an empty result for a nonempty source request.",
    );
  }
  // Legacy results remain readable as failure evidence, but can never authorize
  // a successful replacement. Verify the exact complete receipt only after the
  // existing failure/identity/artifact diagnostics have had their precedence.
  if (manifest.schemaVersion !== COMPILER_BATCH_SCHEMA_VERSION) {
    throw new CompilerError("Compiler returned an unsupported result schema.");
  }
  if (!hasCompleteBatchReceipt(manifest, sourcePaths)) {
    throw new CompilerError(
      "Compiler returned an incomplete or inconsistent batch receipt.",
    );
  }
  return { outputs, skipped: manifest.skipped };
}

/**
 * Every compiler result needs unique portable artifact names. An alias could
 * name the same file on a case- or normalization-insensitive filesystem.
 */
function refuseAliasingOutputs(outputs: readonly CompilerOutput[]): void {
  const seen = new Map<string, string>();
  for (const { outputName } of outputs) {
    const key = outputNameKey(outputName);
    const earlier = seen.get(key);
    if (earlier !== undefined) {
      throw new CompilerError(
        `The compiler reported ${earlier} and ${outputName}, which name the same file.`,
      );
    }
    seen.set(key, outputName);
  }
}

/**
 * `execFileSync` reports a child that outlived its timeout as `ETIMEDOUT` from `spawnSync`; the same
 * code from a file system call before the launch is a different failure.
 */
function isChildTimeout(error: unknown): boolean {
  const { code, syscall } = (error ?? {}) as NodeJS.ErrnoException;
  return code === "ETIMEDOUT" && syscall?.startsWith("spawnSync") === true;
}

/** The start of each progress line the compiler writes to stderr (`PROGRESS_PREFIX` in `rust/src/main.rs`). */
const PROGRESS_PREFIX = Buffer.from("typeudon-batch-progress/v1 ", "utf8");

interface Progress {
  /** The failures reported so far. */
  failures: RawFailure[];
  /**
   * Where a stopped compiler was. A compiler that announced its jobs compiles sources at once, so
   * it is the earliest source started and not finished: the last one started has run the shortest.
   * Without that announcement the sources are compiled one at a time, and it is the last one
   * started.
   */
  stoppedIn: string | undefined;
  /** Everything else the compiler wrote. */
  other: string;
}

function parseProgress(stderr: Buffer): Progress {
  const progress: Progress = { failures: [], stoppedIn: undefined, other: "" };
  const other: string[] = [];
  const running: string[] = [];
  let concurrent = false;
  let lastStarted: string | undefined;
  for (let start = 0; start <= stderr.length; ) {
    const newline = stderr.indexOf(0x0a, start);
    const end = newline === -1 ? stderr.length : newline;
    const line = stderr.subarray(start, end);
    start = end + 1;
    // Progress lines are an ASCII-framed JSON wire protocol. Only the human
    // diagnostic text may be decoded lossily; a malformed machine line is
    // ignored just like one cut short by a stop.
    if (!line.subarray(0, PROGRESS_PREFIX.length).equals(PROGRESS_PREFIX)) {
      other.push(line.toString("utf8"));
      continue;
    }
    const text = strictProtocolText(line.subarray(PROGRESS_PREFIX.length));
    if (text === undefined) continue;
    let event: unknown;
    try {
      event = JSON.parse(text);
    } catch {
      // A line cut short by the stop.
      continue;
    }
    if (typeof event !== "object" || event === null) continue;
    const {
      event: kind,
      source,
      failure,
      jobs,
    } = event as Record<string, unknown>;
    if (
      kind === "jobs" &&
      typeof jobs === "number" &&
      Number.isInteger(jobs) &&
      jobs > 0
    ) {
      concurrent = true;
    } else if (kind === "started" && isProtocolString(source)) {
      running.push(source);
      lastStarted = source;
    } else if (kind === "finished" && isProtocolString(source)) {
      const at = running.indexOf(source);
      if (at !== -1) running.splice(at, 1);
    } else if (kind === "failed" && isRawFailure(failure)) {
      progress.failures.push(failure);
    }
  }
  progress.stoppedIn = concurrent ? running[0] : lastStarted;
  progress.other = other.join("\n");
  return progress;
}

interface RawOutput {
  source: string;
  className: string;
  specializes?: string;
  namespace?: string;
  tasmPath: string;
  tasmSha256: string;
  warnings: CompilerWarning[];
}

interface RawFailure {
  source: string;
  error: string;
  stage?: string;
  code?: string;
  sourcePath?: string;
  location?: CompilerDiagnosticLocation;
}

interface Manifest {
  schemaVersion:
    | typeof COMPILER_BATCH_SCHEMA_VERSION
    | typeof LEGACY_BATCH_SCHEMA_VERSION;
  receipt?: unknown;
  receiptError?: unknown;
  outputs: RawOutput[];
  skipped: string[];
  failures: RawFailure[];
}

const INVALID_MANIFEST_UTF8 =
  "Compiler returned a result that is not valid UTF-8.";

/** The manifest is an exact UTF-8 JSON byte protocol, not display text. */
function readManifest(bytes: Buffer): {
  text: string | undefined;
  manifest: Manifest | undefined;
} {
  const text = strictProtocolText(bytes);
  return {
    text,
    manifest: text === undefined ? undefined : parseManifest(text),
  };
}

function parseManifest(text: string): Manifest | undefined {
  if (text.trim() === "") return undefined;
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch {
    return undefined;
  }
  if (typeof value !== "object" || value === null) return undefined;
  const manifest = value as Record<string, unknown>;
  if (
    (manifest.schemaVersion !== COMPILER_BATCH_SCHEMA_VERSION &&
      manifest.schemaVersion !== LEGACY_BATCH_SCHEMA_VERSION) ||
    !isArrayOf(manifest.outputs, isRawOutput) ||
    !isArrayOf(manifest.skipped, isProtocolString) ||
    !isArrayOf(manifest.failures, isRawFailure)
  ) {
    return undefined;
  }
  return manifest as unknown as Manifest;
}

function isArrayOf<T>(
  value: unknown,
  guard: (item: unknown) => item is T,
): value is T[] {
  return Array.isArray(value) && value.every(guard);
}

function isRawOutput(value: unknown): value is RawOutput {
  if (typeof value !== "object" || value === null) return false;
  const output = value as Record<string, unknown>;
  // The artifact name/path and digest have their own exact validation and
  // diagnostics after schema parsing. Validate other consumed wire strings here.
  return (
    isProtocolString(output.source) &&
    typeof output.className === "string" &&
    (output.specializes === undefined ||
      isProtocolString(output.specializes)) &&
    (output.namespace === undefined || typeof output.namespace === "string") &&
    typeof output.tasmPath === "string" &&
    isSha256Digest(output.tasmSha256) &&
    isArrayOf(output.warnings, isWarning)
  );
}

function isRawFailure(value: unknown): value is RawFailure {
  if (typeof value !== "object" || value === null) return false;
  const failure = value as Record<string, unknown>;
  return (
    isProtocolString(failure.source) &&
    isProtocolString(failure.error) &&
    failure.error.trim() !== "" &&
    (failure.stage === undefined ||
      (isProtocolString(failure.stage) &&
        DIAGNOSTIC_STAGES.includes(failure.stage))) &&
    (failure.code === undefined ||
      (isProtocolString(failure.code) &&
        DIAGNOSTIC_CODES.includes(failure.code))) &&
    (failure.sourcePath === undefined ||
      isProtocolString(failure.sourcePath)) &&
    (failure.location === undefined || isLocation(failure.location))
  );
}

function isLocation(value: unknown): value is CompilerDiagnosticLocation {
  if (typeof value !== "object" || value === null) return false;
  const location = value as Record<string, unknown>;
  return (
    isProtocolString(location.sourcePath) &&
    location.sourcePath.length > 0 &&
    isUInt32(location.start) &&
    isUInt32(location.length) &&
    isUInt32(location.line) &&
    location.line >= 1 &&
    isUInt32(location.column) &&
    location.column >= 1
  );
}

function toDiagnostic(failure: RawFailure): CompilerDiagnostic {
  return {
    source: failure.source,
    message: failure.error,
    ...(failure.stage !== undefined
      ? { stage: failure.stage as CompilerDiagnosticStage }
      : {}),
    ...(failure.code !== undefined
      ? { code: failure.code as CompilerDiagnosticCode }
      : {}),
    ...(failure.sourcePath !== undefined
      ? { sourcePath: failure.sourcePath }
      : {}),
    ...(failure.location !== undefined ? { location: failure.location } : {}),
  };
}

function verifyOutput(
  output: RawOutput,
  directory: NativeDirectory,
): CompilerOutput {
  // A namespaced program is named after its class and namespace, so one class name can exist
  // in two namespaces.
  const outputName = `${output.className}${output.namespace === undefined ? "" : `.${output.namespace}`}.tasm`;
  // The compiler joins the directory it was given with the file name and reports that path
  // unchanged, so it is compared by the directory it denotes on disk, not by spelling: a lexical
  // normalization would resolve `link/..` differently from the operating system.
  if (
    !isSafeTASMOutputName(outputName) ||
    !path.isAbsolute(output.tasmPath) ||
    compilerPathSpellingProblem(output.tasmPath) !== undefined ||
    path.basename(output.tasmPath) !== outputName ||
    !directory.names(path.dirname(output.tasmPath))
  ) {
    throw new CompilerError(
      `Compiler returned an unexpected artifact for class ${JSON.stringify(output.className)}: ${JSON.stringify(output.tasmPath)}.`,
    );
  }
  const artifactPath = output.tasmPath;
  let tasm: string;
  try {
    const stat = fs.lstatSync(artifactPath);
    if (!stat.isFile() || stat.isSymbolicLink()) {
      throw new Error("artifact is not a regular file");
    }
    const observed = readObservedRegularFile(
      artifactPath,
      stat,
      () => new Error("artifact is not a regular file"),
    );
    if (observed === undefined) {
      throw new Error("artifact changed while being read");
    }
    const { bytes } = observed;
    if (sha256Bytes(bytes) !== output.tasmSha256) {
      throw new Error("SHA-256 mismatch");
    }
    // Publication hashes the returned text but installs these exact bytes. A lossy
    // conversion would make the installed artifact differ from its recorded digest.
    const text = strictProtocolText(bytes);
    if (text === undefined) throw new Error("artifact is not valid UTF-8");
    tasm = text;
  } catch (error) {
    throw new CompilerError(
      `Invalid TASM artifact ${outputName}: ${error instanceof Error ? error.message : String(error)}`,
    );
  }
  return {
    className: output.className,
    ...(output.specializes === undefined
      ? {}
      : { specializes: output.specializes }),
    sourcePath: output.source,
    outputName,
    tasmPath: artifactPath,
    tasmSha256: output.tasmSha256,
    tasm,
    warnings: output.warnings,
  };
}

/** The compiler prints its stage durations when `TYPEUDON_TIMINGS` is set; they are for the person who set it. */
function forwardTimings(stderr: string): void {
  if (process.env.TYPEUDON_TIMINGS === undefined) return;
  for (const line of stderr.split("\n")) {
    if (line.startsWith("typeudon-timing ")) process.stderr.write(`${line}\n`);
  }
}

function subprocessOutput(error: unknown, name: "stdout" | "stderr"): Buffer {
  if (typeof error !== "object" || error === null || !(name in error)) {
    return Buffer.alloc(0);
  }
  const value = (error as Record<typeof name, unknown>)[name];
  return Buffer.isBuffer(value) ? value : Buffer.alloc(0);
}

export function findPackagedCompilerBinary(): string | undefined {
  return findPackagedToolBinary(import.meta.url, "typeudon");
}
