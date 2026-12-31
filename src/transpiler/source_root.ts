import path from "node:path";
import { compilerPathProblem } from "./compiler_path.js";
import { directoryIdentity, PhysicalDirectory } from "./directory_root.js";

/** Logical publication ownership is distinct from the physical traversal root. */
export class OwnerDirectory {
  readonly #path: string;

  private constructor(value: string) {
    this.#path = value;
    Object.freeze(this);
  }

  get path(): string {
    return this.#path;
  }

  /** The existing direct ownership API deals in logical paths, not filesystem receipts. */
  static logical(value: string): OwnerDirectory {
    const problem = compilerPathProblem(value, "sourceDir", "batch-directory");
    if (problem !== undefined) throw new Error(problem);
    return OwnerDirectory.absolute(path.resolve(value));
  }

  static absolute(value: string): OwnerDirectory {
    const problem = compilerPathProblem(
      value,
      "sourceDir",
      "absolute-directory",
    );
    if (problem !== undefined) throw new Error(problem);
    return new OwnerDirectory(value);
  }
}

export function logicalOwnerDirectory(
  value: string | OwnerDirectory,
): OwnerDirectory {
  return value instanceof OwnerDirectory
    ? value
    : OwnerDirectory.logical(value);
}

export function sourceDirectoryIdentity(sourceDir: string): string {
  return directoryIdentity(sourceDir, "sourceDir");
}

/** A source traversal also owns the distinct logical publication spelling. */
export class SourceRoot {
  readonly owner: OwnerDirectory;

  private constructor(private readonly directory: PhysicalDirectory) {
    this.owner = OwnerDirectory.absolute(directory.logicalPath);
    Object.freeze(this);
  }

  static capture(request: string): SourceRoot {
    return new SourceRoot(PhysicalDirectory.capture(request, "sourceDir"));
  }

  get request(): string {
    return this.directory.request;
  }

  get physicalPath(): string {
    return this.directory.physicalPath;
  }

  get sourceIdentity(): string {
    return this.directory.identity;
  }

  assertCurrent(): void {
    this.directory.assertCurrent();
  }

  callerPath(file: string): string {
    return this.directory.lexicalRequestAgrees
      ? path.join(this.request, path.relative(this.physicalPath, file))
      : file;
  }
}
