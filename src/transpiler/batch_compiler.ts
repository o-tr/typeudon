import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { prepareTypeScriptFileDiscovery } from "./batch/file_discovery.js";
import {
  CompilerError,
  type CompilerRunnerOptions,
  compilerTimeoutMs,
  runCompiler,
  type SliceOption,
} from "./compiler.js";
import { validatedCompilerOptions } from "./compiler_options.js";
import { compilerPathProblem } from "./compiler_path.js";
import { sha256Bytes } from "./digest.js";
import { OutputDirectory } from "./output_directory.js";
import {
  publicationGeneration,
  publishOutputGeneration,
  workDirectoryPrefix,
} from "./output_manifest.js";
import { createOwnedDirectory } from "./owned_directory.js";
import { strictProtocolText } from "./protocol_text.js";
import {
  readObservedRegularFile,
  readRegularFileThroughLinks,
} from "./regular_file.js";
import { SourceRoot } from "./source_root.js";
import type { CompilerWarning } from "./warning.js";

export interface BatchCompilerOptions {
  sourceDir: string;
  outputDir: string;
  optimize?: boolean;
  /** Whether each `.tasm` ends with its source map; default true. */
  sourceMaps?: boolean;
  /** Frame slicing of async code; see `CompilerRequest.slice`. Default: sliced by time (5 ms). */
  slice?: SliceOption;
  verbose?: boolean;
  excludeDirs?: string[];
  /** Nonempty list of behaviour entries, relative to sourceDir with '/' separators. */
  entryFiles?: readonly string[];
  compiler?: CompilerRunnerOptions;
}

export interface BatchCompilerResult {
  outputs: Array<{
    className: string;
    outputPath: string;
    /** Behaviour that differs between Mono and IL2CPP. */
    warnings: CompilerWarning[];
  }>;
}

/* The compiler reads `paths` and `baseUrl` from the tsconfig.json nearest each entry file, and the Udon stubs are built in, so a caller cannot override them per run. A silent no-op would compile against different modules than requested. */
const UNSUPPORTED_BATCH_OPTIONS = [
  "reflect",
  "loweringPasses",
  "compilerOptions",
  "runtime",
] as const;

export class BatchCompiler {
  transpile(options: BatchCompilerOptions): BatchCompilerResult {
    for (const option of UNSUPPORTED_BATCH_OPTIONS) {
      if (Object.hasOwn(options, option)) {
        throw new TypeError(`Unsupported batch option: ${option}`);
      }
    }

    const sourceDir = options.sourceDir;
    const outputDir = options.outputDir;
    const sourceProblem = compilerPathProblem(
      sourceDir,
      "sourceDir",
      "batch-directory",
    );
    const outputProblem = compilerPathProblem(
      outputDir,
      "outputDir",
      "batch-directory",
    );
    const problem = sourceProblem ?? outputProblem;
    if (problem !== undefined) {
      throw new CompilerError(problem);
    }
    const root = SourceRoot.capture(sourceDir);
    const sourceIdentity = root.sourceIdentity;
    // What this run is built from and what it is about to replace, both checked again under the
    // publication lock. Why before discovery: a change made while discovering must count.
    const discover = prepareTypeScriptFileDiscovery(
      {
        sourceDir,
        excludeDirs: options.excludeDirs,
      },
      root,
    );
    const inputs = inputDigest(discover);
    const output = OutputDirectory.prepare(outputDir);
    const guard = {
      sourceDir: root.owner,
      generation: publicationGeneration(output, sourceIdentity, root.owner),
      verify: () => {
        const current = inputDigest(discover);
        root.assertCurrent();
        if (current !== inputs) {
          throw new Error(
            `The sources in ${sourceDir} changed while they were being compiled, so nothing was published. Run the compiler again.`,
          );
        }
      },
    };
    const { entries, explicit } = discoverEntries(
      options,
      root.physicalPath,
      discover,
    );
    if (entries.length === 0) {
      // The normal path validates before running the compiler. An empty generation still
      // publishes (and removes old owned outputs), so it needs the same option boundary.
      validatedCompilerOptions(options);
      compilerTimeoutMs(options.compiler?.timeoutMs, entries.length);
      publishOutputGeneration(output, sourceIdentity, [], undefined, guard);
      return { outputs: [] };
    }

    const physicalOutput = output.ensure();
    // The compiler runs with its own working directory, so it is given absolute paths.
    const stagingDirectory = createOwnedDirectory(
      path.join(physicalOutput.physicalPath, workDirectoryPrefix()),
    );
    try {
      // The compiler writes each program straight into the staging directory, so publication
      // is a rename on the same filesystem.
      const result = runCompiler(
        {
          sources: entries,
          outputDirectory: stagingDirectory.path,
          optimize: options.optimize,
          sourceMaps: options.sourceMaps,
          slice: options.slice,
        },
        options.compiler,
      );
      // Refuse a replacement before entering publication, even for an empty result.
      stagingDirectory.assertOwned();
      if (explicit && result.skipped.length > 0) {
        throw new Error(
          `Explicit batch entries must declare a behaviour: ${result.skipped.join(", ")}`,
        );
      }
      const staged = result.outputs.map((output) => ({
        output,
        outputName: output.outputName,
        text: output.tasm,
        outputPath: path.join(physicalOutput.physicalPath, output.outputName),
        temporaryPath: output.tasmPath,
      }));
      publishOutputGeneration(
        output,
        sourceIdentity,
        staged.map((item) => ({
          outputName: item.outputName,
          tasm: item.text,
        })),
        () => {
          const names = new Set<string>();
          // Only exact Unicode spellings may suppress a rename. Unrelated
          // malformed raw names must not alias an intended valid output.
          for (const bytes of fs.readdirSync(physicalOutput.physicalPath, {
            encoding: "buffer",
          })) {
            const name = strictProtocolText(bytes);
            if (name !== undefined) names.add(name);
          }
          for (const item of staged) {
            // Why not always rename: a new file under an old name makes a watcher
            // such as Unity look at a program that did not change.
            if (
              !names.has(item.outputName) ||
              !holdsDigest(item.outputPath, item.output.tasmSha256)
            )
              fs.renameSync(item.temporaryPath, item.outputPath);
          }
        },
        {
          ...guard,
          verify: () => {
            guard.verify();
            stagingDirectory.assertOwned();
          },
        },
      );
      const callerDirectory = physicalOutput.callerDirectory(outputDir);
      const outputs = result.outputs.map((output) => ({
        className: output.className,
        outputPath: path.join(callerDirectory, output.outputName),
        warnings: output.warnings,
      }));
      return { outputs };
    } finally {
      stagingDirectory.remove();
    }
  }
}

// A symlink is not the published file, so it is replaced like any other stale output.
function holdsDigest(filePath: string, digest: string): boolean {
  const before = fs.lstatSync(filePath);
  if (!before.isFile()) return false;
  // A changed observation is not a stale digest: suppress publication rather
  // than replacing a path that no longer names the file we observed.
  const changed = () =>
    new Error(
      `Cannot verify retained TASM artifact ${filePath}: file changed during observation.`,
    );
  const observed = readObservedRegularFile(filePath, before, changed);
  if (observed === undefined) throw changed();
  return sha256Bytes(observed.bytes) === digest;
}

function discoverEntries(
  options: BatchCompilerOptions,
  sourceDir: string,
  discover: () => string[],
): { entries: string[]; explicit: boolean } {
  // Declarations are available to the compiler through imports, not as entries.
  const files = discover().filter((filePath) => !filePath.endsWith(".d.ts"));
  const { entryFiles } = options;
  if (entryFiles === undefined) {
    return {
      entries: files.sort(compareCodeUnits),
      explicit: false,
    };
  }
  if (!Array.isArray(entryFiles) || entryFiles.length === 0) {
    throw new TypeError("entryFiles must be a nonempty array");
  }
  // Use exact, discovered paths instead of resolving caller paths, preserving the
  // same exclusions and symlink policy as directory mode.
  const discovered = new Map(
    files.map((file) => [
      path.relative(sourceDir, file).split(path.sep).join("/"),
      file,
    ]),
  );
  const selected = new Set<string>();
  for (const entry of entryFiles) {
    const file = discovered.get(entry);
    if (file === undefined) {
      throw new TypeError(
        `Not a discovered implementation entry: ${String(entry)}`,
      );
    }
    selected.add(file);
  }
  return { entries: [...selected].sort(compareCodeUnits), explicit: true };
}

/**
 * The contents of every discovered TypeScript file and of the `tsconfig.json` files in its
 * directory and above, which is where the compiler looks for them. A file that is imported but
 * not discovered (outside the source directory, or excluded) is not seen here; the publication
 * generation still stops a run that would replace what a newer one published.
 */
function inputDigest(discover: () => string[]): string {
  const files = discover().sort(compareCodeUnits);
  const directories = new Set<string>();
  for (const file of files) {
    let directory = path.dirname(file);
    while (!directories.has(directory)) {
      directories.add(directory);
      directory = path.dirname(directory);
    }
  }
  for (const directory of [...directories].sort(compareCodeUnits)) {
    files.push(path.join(directory, "tsconfig.json"));
  }
  const digest = crypto.createHash("sha256");
  for (const file of files) {
    const observed = readRegularFileThroughLinks(
      file,
      () =>
        new Error(
          `Cannot read input digest for ${file}: expected an unchanged regular file.`,
        ),
    );
    if (observed === undefined) continue;
    const content = observed.bytes;
    // Lengths keep one file's bytes from reading as the next one's name.
    digest.update(`${file.length}:${file}${content.length}:`);
    digest.update(content);
  }
  return digest.digest("hex");
}

/** A plain comparison, so the same tree orders the same way on every machine and locale. */
function compareCodeUnits(left: string, right: string): number {
  return left < right ? -1 : left > right ? 1 : 0;
}
