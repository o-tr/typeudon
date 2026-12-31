import fs from "node:fs";
import path from "node:path";
import { compilerPathProblem } from "./compiler_path.js";
import { anchorDirectoryRequest, PhysicalDirectory } from "./directory_root.js";

function missing(error: unknown): boolean {
  return (error as NodeJS.ErrnoException).code === "ENOENT";
}

function tryCapture(request: string): PhysicalDirectory | undefined {
  try {
    return PhysicalDirectory.capture(request, "outputDir");
  } catch (error) {
    if (missing(error)) return undefined;
    throw error;
  }
}

/** A not-yet-created output directory has no physical identity. Instead
 * authenticate the nearest existing raw parent, and remember its first missing
 * descendant. dirname only removes a final component; it does not resolve '..'. */
function missingParent(
  request: string,
  anchored: string,
): {
  parent: PhysicalDirectory;
  firstMissing: string;
  unresolved: boolean;
} {
  let raw = request;
  let absolute = anchored;
  while (true) {
    const parentRaw = path.dirname(raw);
    const parentAbsolute = path.dirname(absolute);
    if (parentAbsolute === absolute) {
      throw new Error(
        `Cannot identify an existing parent of outputDir: ${request}`,
      );
    }
    const parent = tryCapture(parentRaw);
    if (parent !== undefined) {
      if (!parent.names(parentAbsolute)) {
        throw new Error(
          `Resolved outputDir parent differs from its request: ${request}`,
        );
      }
      // lstat the leaf without a trailing separator that could follow a link.
      const firstMissing =
        parentAbsolute +
        (parentAbsolute.endsWith(path.sep) ? "" : path.sep) +
        path.basename(absolute);
      return {
        parent,
        firstMissing,
        unresolved:
          fs.lstatSync(firstMissing, { throwIfNoEntry: false }) !== undefined,
      };
    }
    raw = parentRaw;
    absolute = parentAbsolute;
  }
}

/** The output directory is observed where generation is read, but an absent
 * directory is only created at the existing staging/publication boundary. */
export class OutputDirectory {
  private directory?: PhysicalDirectory;

  private constructor(
    readonly request: string,
    private readonly anchoredRequest: string,
    existing: PhysicalDirectory | undefined,
    private readonly absent: ReturnType<typeof missingParent> | undefined,
  ) {
    this.directory = existing;
  }

  static prepare(request: string): OutputDirectory {
    const problem = compilerPathProblem(
      request,
      "outputDir",
      "batch-directory",
    );
    if (problem !== undefined) throw new Error(problem);
    if (request === "") throw new Error("outputDir must not be empty.");
    const existing = tryCapture(request);
    if (existing !== undefined) {
      return new OutputDirectory(
        request,
        existing.anchoredRequest,
        existing,
        undefined,
      );
    }
    const anchored = anchorDirectoryRequest(request);
    return new OutputDirectory(
      request,
      anchored,
      undefined,
      missingParent(request, anchored),
    );
  }

  /** No physical output root means no previously published generation. */
  existing(): PhysicalDirectory | undefined {
    this.directory?.assertCurrent();
    this.absent?.parent.assertCurrent();
    return this.directory;
  }

  ensure(): PhysicalDirectory {
    const existing = this.existing();
    if (existing !== undefined) return existing;
    const absent = this.absent;
    if (absent === undefined)
      throw new Error(
        "A missing output directory requires its parent receipt.",
      );
    if (absent.unresolved) {
      throw new Error(
        `Cannot create output directory ${this.request} through an unresolved path entry.`,
      );
    }
    // No new path entry (including a dangling link) may appear at the first
    // missing component before creation. Keep the original raw descendant path.
    if (
      fs.lstatSync(absent.firstMissing, { throwIfNoEntry: false }) !== undefined
    ) {
      throw new Error(
        `The output directory ${this.request} appeared after it was observed absent. Run the compiler again.`,
      );
    }
    absent.parent.assertCurrent();
    fs.mkdirSync(this.anchoredRequest, { recursive: true });
    absent.parent.assertCurrent();
    const created = PhysicalDirectory.capture(
      this.anchoredRequest,
      "outputDir",
    );
    absent.parent.assertCurrent();
    this.directory = created;
    return created;
  }
}

export function prepareOutputDirectory(
  value: string | OutputDirectory,
): OutputDirectory {
  return value instanceof OutputDirectory
    ? value
    : OutputDirectory.prepare(value);
}
