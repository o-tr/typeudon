#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import type {
  BatchCompilerOptions,
  BatchCompilerResult,
} from "../transpiler/batch_compiler.js";
import type {
  CompilerDiagnostic,
  SliceOption,
} from "../transpiler/compiler.js";
import {
  isCompilerTimeoutMs,
  validatedCompilerOptions,
} from "../transpiler/compiler_options.js";
import { sameNativePath } from "../transpiler/compiler_path.js";
import { claimOutputDirectory } from "./output_dirs.js";

export interface Options {
  inputs: string[];
  output: string;
  verbose: boolean;
  optimize: boolean;
  sourceMaps: boolean;
  /** Undefined: the default, async code sliced by time with a fallback to atomic output. */
  slice?: SliceOption;
  compilerBinary?: string;
  compilerTimeoutMs?: number;
}

export function parseArgs(argv: string[]): Options {
  const opts: Options = {
    inputs: [],
    output: "output/transpiler",
    verbose: false,
    optimize: true,
    sourceMaps: true,
  };

  const sliceFlags: {
    off?: boolean;
    callees?: boolean;
    timeMs?: number;
    budget?: number;
  } = {};
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "-i" || arg === "--input") {
      const value = argv[i + 1];
      if (!value) throw new Error("Missing value for -i/--input");
      opts.inputs.push(value);
      i += 1;
      continue;
    }
    if (arg === "-o" || arg === "--output") {
      const value = argv[i + 1];
      if (!value) throw new Error("Missing value for -o/--output");
      opts.output = value;
      i += 1;
      continue;
    }
    if (arg === "-v" || arg === "--verbose") {
      opts.verbose = true;
      continue;
    }
    if (arg === "--no-optimize") {
      opts.optimize = false;
      continue;
    }
    if (arg === "--no-source-maps") {
      opts.sourceMaps = false;
      continue;
    }
    if (arg === "--no-slice") {
      sliceFlags.off = true;
      continue;
    }
    if (arg === "--slice-callees") {
      sliceFlags.callees = true;
      continue;
    }
    if (arg === "--slice-time-ms" || arg === "--slice-budget") {
      const value = argv[i + 1];
      if (!value) throw new Error(`Missing value for ${arg}`);
      if (!/^\d+$/.test(value)) {
        throw new Error(`${arg} must be a non-negative integer`);
      }
      const parsed = Number(value);
      if (arg === "--slice-time-ms") sliceFlags.timeMs = parsed;
      else sliceFlags.budget = parsed;
      i += 1;
      continue;
    }
    if (arg === "--compiler-timeout-ms") {
      const value = argv[i + 1];
      if (!value) throw new Error("Missing value for --compiler-timeout-ms");
      const parsed = Number(value);
      if (!isCompilerTimeoutMs(parsed)) {
        throw new Error(
          "--compiler-timeout-ms must be a positive safe integer",
        );
      }
      opts.compilerTimeoutMs = parsed;
      i += 1;
      continue;
    }
    if (arg === "--compiler-binary") {
      const value = argv[i + 1];
      if (!value) throw new Error("Missing value for --compiler-binary");
      opts.compilerBinary = value;
      i += 1;
      continue;
    }
    if (arg === "-h" || arg === "--help") {
      printHelp();
      process.exit(0);
    }
    if (!arg.startsWith("-")) {
      opts.inputs.push(arg);
      continue;
    }
    throw new Error(`Unknown option: ${arg}`);
  }
  opts.slice = sliceFromFlags(sliceFlags);
  // Reject invalid compiler options before main can claim any output directory.
  validatedCompilerOptions(opts);
  return opts;
}

function sliceFromFlags(flags: {
  off?: boolean;
  callees?: boolean;
  timeMs?: number;
  budget?: number;
}): SliceOption | undefined {
  const { off, callees, timeMs, budget } = flags;
  if (off) {
    if (callees || timeMs !== undefined || budget !== undefined) {
      throw new Error(
        "--no-slice cannot be combined with other --slice options",
      );
    }
    return false;
  }
  if (timeMs !== undefined) {
    return {
      timeMs,
      ...(budget === undefined ? {} : { clockInterval: budget }),
      ...(callees ? { callees } : {}),
    };
  }
  if (budget !== undefined) return { budget, ...(callees ? { callees } : {}) };
  return callees ? { callees } : undefined;
}

function printHelp(): void {
  console.log(`Usage: typeudon -i <dir> [options]

Options:
  -i, --input <dir>     Input directory (repeatable)
  -o, --output <dir>    Output directory (default: output/transpiler)
  -v, --verbose         Verbose logging
  --no-optimize         Disable optional compiler optimization
  --no-source-maps      Leave the TypeScript source map out of each .tasm
  --no-slice            Do not slice async code across frames
  --slice-time-ms <ms>  End a slice after this many milliseconds (default 5)
  --slice-budget <n>    End a slice after n instructions; with --slice-time-ms,
                         the instructions between two clock readings
  --slice-callees       Also slice synchronous callees that loop
                         (slicing is on by default for async code; a program
                         that cannot be sliced is compiled atomically with a
                         warning unless a --slice option is given)
  --compiler-timeout-ms <ms>
                         Timeout for the compiler
  --compiler-binary <path>
                         Override the packaged compiler
  -h, --help            Show this help

Examples:
  typeudon -i src
  typeudon -i src/world -i src/shared -o out
`);
}

async function main(): Promise<void> {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.inputs.length === 0) {
    printHelp();
    process.exit(1);
  }

  const { BatchCompiler } = await import("../transpiler/batch_compiler.js");
  const transpiler = new BatchCompiler();
  const outputRoot = path.resolve(opts.output);
  for (const input of opts.inputs) {
    const resolvedInput = path.resolve(input);
    if (!fs.existsSync(resolvedInput)) {
      console.error(`Input not found: ${resolvedInput}`);
      process.exitCode = 1;
      continue;
    }
    if (!fs.statSync(resolvedInput).isDirectory()) {
      console.error(`Input must be a directory: ${resolvedInput}`);
      process.exitCode = 1;
      continue;
    }

    const outputName = claimOutputDirectory(outputRoot, resolvedInput);
    const outDir = path.join(outputRoot, outputName);
    fs.mkdirSync(outDir, { recursive: true });
    if (outputName !== path.basename(resolvedInput)) {
      console.log(
        `Output for ${resolvedInput} moved to ${outDir} to avoid a name collision`,
      );
    }
    if (opts.verbose) console.log(`Transpiling ${resolvedInput} -> ${outDir}`);
    try {
      const result = transpiler.transpile(
        createBatchTranspilerOptions(opts, resolvedInput, outDir),
      );
      reportOutputs(result.outputs, opts.verbose);
    } catch (error) {
      console.error(`Error transpiling ${input}:`);
      for (const line of failureLines(error)) console.error(line);
      process.exitCode = 1;
    }
  }
}

/**
 * What to print for a failed compilation: its diagnostics, and its message when that says more
 * than the first diagnostic does (a compiler stopped by its time limit has both).
 */
/** Warnings are always written; the `Generated:` lines only with `--verbose`. */
export function reportOutputs(
  outputs: BatchCompilerResult["outputs"],
  verbose: boolean,
  log: (line: string) => void = console.log,
  warn: (line: string) => void = console.error,
): void {
  for (const output of outputs) {
    if (verbose) log(`Generated: ${output.outputPath}`);
    for (const warning of output.warnings)
      warn(`warning[${warning.code}]: ${output.className}: ${warning.message}`);
  }
}

export function failureLines(error: unknown): string[] {
  const message = error instanceof Error ? error.message : String(error);
  const diagnostics = (error as { diagnostics?: unknown } | null)?.diagnostics;
  if (!Array.isArray(diagnostics) || diagnostics.length === 0) {
    return [message];
  }
  const lines = (diagnostics as CompilerDiagnostic[]).map(formatDiagnostic);
  if ((diagnostics[0] as CompilerDiagnostic).message !== message) {
    lines.push(message);
  }
  return lines;
}

export function formatDiagnostic(diagnostic: CompilerDiagnostic): string {
  const where = diagnostic.location
    ? `${diagnostic.location.sourcePath}:${diagnostic.location.line}:${diagnostic.location.column}`
    : (diagnostic.sourcePath ?? diagnostic.source);
  const code = diagnostic.code ? ` ${diagnostic.code}` : "";
  return `${where}:${code} ${diagnostic.message}`;
}

export function createBatchTranspilerOptions(
  opts: Options,
  sourceDir: string,
  outputDir: string,
): BatchCompilerOptions {
  return {
    sourceDir,
    outputDir,
    optimize: opts.optimize,
    sourceMaps: opts.sourceMaps,
    slice: opts.slice,
    verbose: opts.verbose,
    compiler: {
      timeoutMs: opts.compilerTimeoutMs,
      binaryPath:
        opts.compilerBinary !== undefined
          ? path.resolve(opts.compilerBinary)
          : undefined,
    },
  };
}

if (isCliEntrypoint(process.argv[1], fileURLToPath(import.meta.url))) {
  main().catch((error) => {
    console.error(error);
    process.exit(1);
  });
}

export function isCliEntrypoint(
  entrypoint: string | undefined,
  modulePath: string,
): boolean {
  return entrypoint !== undefined && sameNativePath(entrypoint, modulePath);
}
