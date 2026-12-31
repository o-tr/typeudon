import fs from "node:fs";
import path from "node:path";
import { compilerPathProblem, nativeRealpath } from "./compiler_path.js";
import { strictProtocolText } from "./protocol_text.js";

type DirectoryLabel = "sourceDir" | "outputDir";
type NativeDirectoryLabel = DirectoryLabel | "outputDirectory";

function identity(stat: fs.BigIntStats): string | undefined {
  if (!stat.isDirectory()) return undefined;
  // Device/inode identity survives renaming a directory without writing metadata into it.
  return `directory:${stat.dev}:${stat.ino}:${stat.birthtimeNs}`;
}

function observedDirectoryIdentity(
  stat: fs.BigIntStats,
  value: string,
  label: NativeDirectoryLabel,
): string {
  const observed = identity(stat);
  if (observed === undefined)
    throw Object.assign(new Error(`${label} is not a directory: ${value}`), {
      code: "ENOTDIR",
    });
  return observed;
}

export function directoryIdentity(
  value: string,
  label: DirectoryLabel,
): string {
  const problem = compilerPathProblem(value, label, "batch-directory");
  if (problem !== undefined) throw new Error(problem);
  return observedDirectoryIdentity(
    fs.statSync(value, { bigint: true }),
    value,
    label,
  );
}

/** Anchor only the parsed root token, not the descendant spelling. On Windows a
 * drive-relative token resolves to that drive's working directory. */
export function anchorDirectoryRequest(
  request: string,
  normalizeLeadingDots = false,
): string {
  const root = path.parse(request).root;
  let base = path.resolve(root);
  let suffix = request.slice(root.length);
  if (normalizeLeadingDots) {
    // Normalize only the leading dot segments of the anchor. A named
    // descendant may be a symlink, so preserve the rest of its spelling.
    const leading = (
      path.sep === "\\" ? /^(?:\.\.?(?:[/\\]+|$))+/ : /^(?:\.\.?(?:\/+|$))+/
    ).exec(suffix)?.[0];
    if (leading !== undefined) {
      base = path.resolve(base, leading);
      suffix = suffix.slice(leading.length);
    }
  }
  return base + (base.endsWith(path.sep) ? "" : path.sep) + suffix;
}

function namesDirectory(
  value: string,
  physical: Buffer,
  expectedIdentity: string,
): boolean {
  try {
    if (!nativeRealpath(value).equals(physical)) return false;
    const stat = fs.statSync(value, { bigint: true });
    return identity(stat) === expectedIdentity;
  } catch {
    return false;
  }
}

/** The native path bytes need not be representable as protocol text. */
export class NativeDirectory {
  readonly #native: Buffer;

  private constructor(
    readonly request: string,
    readonly anchoredRequest: string,
    readonly identity: string,
    native: Buffer,
    private readonly label: NativeDirectoryLabel,
  ) {
    this.#native = native;
    Object.freeze(this);
  }

  static capture(
    request: string,
    label: NativeDirectoryLabel,
  ): NativeDirectory {
    const problem = compilerPathProblem(request, label, "batch-directory");
    if (problem !== undefined) throw new Error(problem);
    const native = nativeRealpath(request);
    const stat = fs.statSync(request, { bigint: true });
    const directoryIdentity = observedDirectoryIdentity(stat, request, label);
    const directory = new NativeDirectory(
      request,
      anchorDirectoryRequest(request),
      directoryIdentity,
      native,
      label,
    );
    directory.assertCurrent();
    return directory;
  }

  get physicalPath(): string | undefined {
    return strictProtocolText(this.#native);
  }

  names(value: string): boolean {
    return namesDirectory(value, this.#native, this.identity);
  }

  changedError(): Error {
    if (this.label === "outputDirectory") {
      return new Error(
        `The output directory ${this.request} changed while running the compiler, so its result or retry cannot be authenticated. Run the compiler again.`,
      );
    }
    const subject =
      this.label === "sourceDir" ? "source directory" : "output directory";
    return new Error(
      `The ${subject} ${this.request} changed while the sources were being discovered or compiled, so nothing was published. Run the compiler again.`,
    );
  }

  assertCurrent(): void {
    if (!this.names(this.anchoredRequest)) throw this.changedError();
  }
}

/** Authenticate one directory by the OS's original path traversal, not a
 * lexical spelling. No missing root is represented as a physical directory. */
export class PhysicalDirectory {
  private constructor(
    private readonly directory: NativeDirectory,
    readonly physicalPath: string,
    readonly logicalPath: string,
    readonly lexicalRequestAgrees: boolean,
  ) {
    Object.freeze(this);
  }

  get request(): string {
    return this.directory.request;
  }

  get anchoredRequest(): string {
    return this.directory.anchoredRequest;
  }

  get identity(): string {
    return this.directory.identity;
  }

  static capture(request: string, label: DirectoryLabel): PhysicalDirectory {
    const native = NativeDirectory.capture(request, label);
    const physicalPath = native.physicalPath;
    if (physicalPath === undefined) {
      throw new Error(
        `Resolved ${label} is not valid UTF-8: ${JSON.stringify(request)}`,
      );
    }
    if (!path.isAbsolute(physicalPath)) {
      throw new Error(
        `Resolved ${label} is not absolute: ${JSON.stringify(request)}`,
      );
    }
    const lexical = path.resolve(request);
    const lexicalRequestAgrees = native.names(lexical);
    const logicalPath = lexicalRequestAgrees
      ? lexical
      : anchorDirectoryRequest(request, true);
    const directory = new PhysicalDirectory(
      native,
      physicalPath,
      lexicalRequestAgrees || native.names(logicalPath)
        ? logicalPath
        : native.anchoredRequest,
      lexicalRequestAgrees,
    );
    directory.assertCurrent();
    return directory;
  }

  /** Revalidate the requested/physical and authenticated logical spellings, even
   * if another directory holds exactly the same file bytes. */
  assertCurrent(): void {
    this.directory.assertCurrent();
    if (!this.names(this.physicalPath) || !this.names(this.logicalPath)) {
      throw this.directory.changedError();
    }
  }

  /** Verify another spelling against the same physical directory and identity. */
  names(value: string): boolean {
    return this.directory.names(value);
  }

  /** Return the caller's ordinary directory spelling only if joining a name
   * to it still addresses this directory. */
  callerDirectory(request: string): string {
    return this.names(path.resolve(request)) ? request : this.physicalPath;
  }
}
