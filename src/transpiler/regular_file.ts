import fs from "node:fs";
import { sameFileIdentity } from "./file_identity.js";
import { strictProtocolText } from "./protocol_text.js";

export {
  type FileIdentity as RegularFileIdentity,
  sameFileIdentity as sameRegularFileIdentity,
} from "./file_identity.js";

/** Observe only regular files, never a stable symlink or special file.
 * Nonblocking/no-follow flags where supported avoid a blocking open if a
 * file is replaced by a FIFO or link. Verify the opened file and the path
 * after reading. This is not an atomic path compare-and-delete. */
export function readObservedRegularFile<P extends fs.PathLike>(
  recordPath: P,
  before: fs.Stats,
  invalidRecord: () => Error,
) {
  if (!before.isFile()) throw invalidRecord();

  const descriptor = fs.openSync(
    recordPath,
    fs.constants.O_RDONLY |
      (fs.constants.O_NONBLOCK ?? 0) |
      (fs.constants.O_NOFOLLOW ?? 0),
  );
  try {
    const stat = fs.fstatSync(descriptor);
    if (!stat.isFile()) throw invalidRecord();
    if (!sameFileIdentity(before, stat)) return undefined;
    const bytes = fs.readFileSync(descriptor);
    const after = fs.lstatSync(recordPath);
    if (!after.isFile() || !sameFileIdentity(stat, after)) return undefined;
    return { stat, bytes, path: recordPath };
  } finally {
    fs.closeSync(descriptor);
  }
}

/**
 * Read an optional regular file whose spelling may intentionally follow links.
 * Ordinary leaves use the same observed descriptor/path identity directly.
 * A link leaf has an exact native-byte target receipt in addition to that
 * observation. Initial absence is distinct from a changed observation.
 */
export function readRegularFileThroughLinks(
  filePath: string,
  invalidFile: () => Error,
  acceptBefore?: (stat: fs.Stats) => boolean,
): { stat: fs.Stats; bytes: Buffer; path: string | Buffer } | undefined {
  let before: fs.Stats;
  try {
    before = fs.lstatSync(filePath);
  } catch (error) {
    const { code } = error as NodeJS.ErrnoException;
    if (code === "ENOENT" || code === "ENOTDIR") return undefined;
    throw error;
  }
  try {
    let target: Buffer | undefined;
    let linkBefore: fs.Stats | undefined;
    if (before.isSymbolicLink()) {
      linkBefore = before;
      try {
        target = fs.realpathSync.native(filePath, { encoding: "buffer" });
      } catch (error) {
        const { code } = error as NodeJS.ErrnoException;
        if (code !== "ENOENT" && code !== "ENOTDIR") throw error;
        // A stable dangling link was already an absent input.
        if (sameObservedLink(filePath, linkBefore)) return undefined;
        throw invalidFile();
      }
      before = fs.lstatSync(target);
    }
    if (acceptBefore !== undefined && !acceptBefore(before)) return undefined;
    const observedPath = target ?? filePath;
    const observed = readObservedRegularFile(observedPath, before, invalidFile);
    if (
      observed === undefined ||
      (target !== undefined &&
        (linkBefore === undefined ||
          !sameObservedLink(filePath, linkBefore) ||
          !target.equals(
            fs.realpathSync.native(filePath, { encoding: "buffer" }),
          )))
    )
      throw invalidFile();
    return observed;
  } catch (error) {
    const { code } = error as NodeJS.ErrnoException;
    if (code === "ENOENT" || code === "ENOTDIR" || code === "ELOOP")
      throw invalidFile();
    throw error;
  }
}

function sameObservedLink(filePath: string, before: fs.Stats): boolean {
  const after = fs.lstatSync(filePath);
  return after.isSymbolicLink() && sameFileIdentity(before, after);
}

export function readUtf8RegularFile(
  recordPath: string,
  invalidRecord: () => Error,
): string | undefined {
  let before: fs.Stats;
  try {
    before = fs.lstatSync(recordPath);
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === "ENOENT") return undefined;
    throw error;
  }
  // A missing initial file is distinct from a changed or unreadable one.
  let observed: ReturnType<typeof readObservedRegularFile>;
  try {
    observed = readObservedRegularFile(recordPath, before, invalidRecord);
  } catch {
    throw invalidRecord();
  }
  const text =
    observed === undefined ? undefined : strictProtocolText(observed.bytes);
  if (text === undefined) throw invalidRecord();
  return text;
}
