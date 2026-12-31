import fs from "node:fs";
import path from "node:path";
import { compilerPathProblem } from "../compiler_path.js";
import { strictProtocolText } from "../protocol_text.js";
import { SourceRoot } from "../source_root.js";

export interface FileDiscoveryOptions {
  sourceDir: string;
  excludeDirs?: string[];
}

const DEFAULT_EXCLUDES = [
  "cli",
  "stubs",
  "test",
  "tests",
  "__tests__",
  "node_modules",
];

export function discoverTypeScriptFiles(
  options: FileDiscoveryOptions,
): string[] {
  return prepareTypeScriptFileDiscovery(options)();
}

/** Own the selection policy once; each invocation still walks the current filesystem. */
export function prepareTypeScriptFileDiscovery(
  options: FileDiscoveryOptions,
  root?: SourceRoot,
): () => string[] {
  const names = options.excludeDirs;
  if (names !== undefined && !Array.isArray(names)) {
    throw new TypeError("excludeDirs must be an array of strings.");
  }
  const exclude = new Set<string>();
  for (const name of names ?? DEFAULT_EXCLUDES) {
    if (typeof name !== "string") {
      throw new TypeError("excludeDirs entries must be strings.");
    }
    exclude.add(name);
  }
  const sourceDir = options.sourceDir;
  const problem = compilerPathProblem(
    sourceDir,
    "sourceDir",
    "batch-directory",
  );
  if (problem !== undefined) throw new TypeError(problem);
  if (root !== undefined && root.request !== sourceDir) {
    throw new Error("Source discovery root differs from its request.");
  }
  return () => {
    const selected = root ?? SourceRoot.capture(sourceDir);
    selected.assertCurrent();
    const files = discover(selected.physicalPath, exclude);
    selected.assertCurrent();
    return root === undefined
      ? files.map((file) => selected.callerPath(file))
      : files;
  };
}

function discover(sourceDir: string, exclude: ReadonlySet<string>): string[] {
  const result: string[] = [];

  const walk = (dir: string) => {
    // A string enumeration decodes invalid UTF-8 bytes to U+FFFD, which can
    // alias an unrelated file before path validation, exclusions or link checks.
    const entries = fs.readdirSync(dir, {
      encoding: "buffer",
      withFileTypes: true,
    });
    for (const entry of entries) {
      const name = strictProtocolText(entry.name);
      if (name === undefined) {
        throw new Error(
          `A directory entry in ${JSON.stringify(dir)} is not valid UTF-8 (name bytes: ${entry.name.toString("hex")}).`,
        );
      }
      const entryPath = path.join(dir, name);
      // An excluded name is skipped whether it is a directory or a link to one (a
      // link to a file is not a directory, so it still fails below):
      // pnpm links node_modules into a package, and the exclusion exists so
      // that nothing under that name is walked.
      if (
        entry.isSymbolicLink() &&
        exclude.has(name) &&
        isConfirmedDirectory(entryPath)
      ) {
        continue;
      }
      // Any other link is neither followed (a directory link can form a cycle)
      // nor skipped (its sources would vanish from the batch unnoticed), so it
      // fails the discovery.
      if (
        entry.isSymbolicLink() &&
        (name.endsWith(".ts") || isDirectoryLink(entryPath))
      ) {
        throw new Error(
          `Unsupported symbolic link in the source tree: ${entryPath}`,
        );
      }
      if (entry.isDirectory()) {
        if (exclude.has(name)) continue;
        walk(entryPath);
        continue;
      }
      if (name.endsWith(".ts")) {
        // A named TypeScript leaf that is not a regular file must not
        // silently disappear from the batch, authorizing stale cleanup.
        if (!entry.isFile()) {
          throw new Error(
            `Unsupported nonregular TypeScript file in the source tree: ${entryPath}`,
          );
        }
        result.push(entryPath);
      }
    }
  };

  walk(sourceDir);
  return result;
}

// A dangling link has nothing behind it to omit; any other lookup failure (a
// link cycle, an inaccessible target) could hide sources, so it counts as a
// directory link and fails the discovery.
function isDirectoryLink(entryPath: string): boolean {
  try {
    return fs.statSync(entryPath).isDirectory();
  } catch (error) {
    return (error as NodeJS.ErrnoException).code !== "ENOENT";
  }
}

// Only a target that was inspected and is a directory may be skipped under an
// excluded name; a lookup failure leaves the link to the checks above, which
// reject it.
function isConfirmedDirectory(entryPath: string): boolean {
  try {
    return fs.statSync(entryPath).isDirectory();
  } catch {
    return false;
  }
}
