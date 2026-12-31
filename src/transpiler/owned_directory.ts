import fs from "node:fs";
import nodePath from "node:path";
import { sameFileIdentity } from "./file_identity.js";

/** Own the directory observed after creation. A later stable replacement is
 * never removed. The identity check is not an atomic compare-and-delete. */
export function createOwnedDirectory(prefix: string, cleanupParent?: string) {
  const path = fs.mkdtempSync(prefix);
  const initial = fs.lstatSync(path, { bigint: true });
  const changed = () => new Error("Owned scratch directory changed: " + path);
  if (!initial.isDirectory()) throw changed();
  const stillOwned = (spelling: string): boolean => {
    let current: fs.BigIntStats;
    try {
      current = fs.lstatSync(spelling, { bigint: true });
    } catch (error) {
      const { code } = error as NodeJS.ErrnoException;
      if (code === "ENOENT" || code === "ENOTDIR") return false;
      throw error;
    }
    if (!current.isDirectory() || !sameFileIdentity(initial, current))
      throw changed();
    return true;
  };
  // Keep the original path for the child, but authenticate a stable cleanup spelling.
  const cleanup =
    cleanupParent === undefined
      ? path
      : nodePath.join(cleanupParent, nodePath.basename(path));
  if (cleanup !== path) {
    try {
      if (!stillOwned(cleanup)) throw changed();
    } catch (error) {
      if (stillOwned(path)) fs.rmSync(path, { recursive: true, force: true });
      throw error;
    }
  }
  return {
    path,
    /** Publication requires the originally observed directory, not just its spelling. */
    assertOwned() {
      if (!stillOwned(path)) throw changed();
    },
    remove() {
      // Match force:true removal of a missing path or absent parent.
      if (stillOwned(cleanup))
        fs.rmSync(cleanup, { recursive: true, force: true });
    },
  };
}
