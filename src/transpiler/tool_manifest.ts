import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { compilerPathSpellingProblem } from "./compiler_path.js";
import { isSha256Digest, sha256Bytes } from "./digest.js";
import {
  readRegularFileThroughLinks,
  readUtf8RegularFile,
} from "./regular_file.js";

interface PackagedToolsManifest {
  schemaVersion?: number;
  target?: string;
  platform?: string;
  arch?: string;
  tools?: Record<string, { path?: string; sha256?: string } | undefined>;
}

const SUPPORTED_PACKAGED_PLATFORMS = new Set(["darwin", "linux", "win32"]);
const SUPPORTED_PACKAGED_ARCHES = new Set(["arm64", "x64"]);

export function findPackagedToolBinary(
  moduleUrl: string,
  toolName: string,
): string | undefined {
  if (
    !SUPPORTED_PACKAGED_PLATFORMS.has(process.platform) ||
    !SUPPORTED_PACKAGED_ARCHES.has(process.arch)
  )
    return undefined;
  const target = `${process.platform}-${process.arch}`;
  const packageName = `@ootr/typeudon-${target}`;
  let manifestPath: string;
  try {
    manifestPath = createRequire(moduleUrl).resolve(
      `${packageName}/manifest.json`,
    );
  } catch {
    return undefined;
  }
  const toolDir = path.dirname(manifestPath);
  const manifest = readPackagedToolsManifest(manifestPath);
  const tool = manifest?.tools?.[toolName];
  if (
    manifest?.schemaVersion !== 2 ||
    manifest.target !== target ||
    manifest.platform !== process.platform ||
    manifest.arch !== process.arch ||
    typeof tool?.path !== "string" ||
    compilerPathSpellingProblem(tool.path) !== undefined ||
    !isSha256Digest(tool.sha256)
  )
    return undefined;
  const candidate = path.resolve(toolDir, tool.path);
  if (!candidate.startsWith(`${path.resolve(toolDir)}${path.sep}`))
    return undefined;
  if (!hasAuthenticatedExecutableFile(candidate, tool.sha256)) return undefined;
  return candidate;
}

function readPackagedToolsManifest(
  filename: string,
): PackagedToolsManifest | undefined {
  try {
    // Package resolution may legitimately traverse a symlink. Read its resolved
    // target through the shared regular-file boundary, without changing toolDir.
    const text = readUtf8RegularFile(
      fs.realpathSync(filename),
      () => new Error("Invalid packaged tool manifest"),
    );
    if (text === undefined) return undefined;
    return JSON.parse(text) as PackagedToolsManifest;
  } catch {
    return undefined;
  }
}

/** Observe executable mode and digest on the same regular file, not separate
 * path-based reads. As before, a legitimate tool symlink is allowed; the
 * original candidate spelling is returned by the caller, not this target. */
function hasAuthenticatedExecutableFile(
  filename: string,
  sha256: string,
): boolean {
  try {
    const observed = readRegularFileThroughLinks(
      filename,
      () => new Error("Invalid packaged tool binary"),
      isExecutableFile,
    );
    if (
      observed === undefined ||
      !isExecutableFile(observed.stat) ||
      sha256Bytes(observed.bytes) !== sha256
    )
      return false;
    // An execute bit may belong to a different account or permission class.
    // POSIX access checks real credentials. Check it only when they also
    // describe our effective credentials; otherwise keep the mode/hash policy.
    // This does not guarantee a later execution.
    const uid = process.getuid?.();
    const gid = process.getgid?.();
    if (
      process.platform !== "win32" &&
      uid !== undefined &&
      gid !== undefined &&
      uid === process.geteuid?.() &&
      gid === process.getegid?.()
    )
      fs.accessSync(observed.path, fs.constants.X_OK);
    return true;
  } catch {
    return false;
  }
}

function isExecutableFile(stat: fs.Stats): boolean {
  return (
    stat.isFile() && (process.platform === "win32" || (stat.mode & 0o111) !== 0)
  );
}
