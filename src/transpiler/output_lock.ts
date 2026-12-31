import { execFileSync } from "node:child_process";
import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { strictProtocolText } from "./protocol_text.js";
import {
  type RegularFileIdentity,
  readObservedRegularFile,
  sameRegularFileIdentity,
} from "./regular_file.js";

/**
 * An advisory lock on the output directory, held while a generation is swapped in.
 *
 * It is a single-host, single-PID-namespace lock. An abandoned lock is recognised by its owner's
 * pid (and start time), which names a process only on the host and in the PID namespace that
 * wrote it. Two compilers that share an output directory across hosts, or across containers
 * with separate PID namespaces, can judge each other's live lock dead and take it; do not share
 * an output directory that way. Safe sharing needs a different mechanism (a lease that its
 * holder renews, or a filesystem lock the kernel releases when its owner dies).
 */
export function acquireOutputManifestLock(
  outputDir: string,
  timeoutMs = 150_000,
): () => void {
  const lockPath = path.join(outputDir, ".typeudon-outputs.lock");
  const lockToken = crypto.randomBytes(16).toString("hex");
  const lockContents = `typeudon-output-lock/v1\n${process.pid}\n${ownProcessStartIdentity() ?? "-"}\n${lockToken}\n`;
  const candidatePath = path.join(
    outputDir,
    `.typeudon-outputs.${lockToken}.lock-candidate`,
  );
  const deadline = Date.now() + timeoutMs;
  const pause = new Int32Array(new SharedArrayBuffer(4));
  let identityCheck: { token: string; at: number; stale: boolean } | undefined;

  while (true) {
    try {
      const descriptor = fs.openSync(candidatePath, "wx", 0o600);
      try {
        fs.writeFileSync(descriptor, lockContents, "utf8");
      } catch (error) {
        fs.closeSync(descriptor);
        fs.unlinkSync(candidatePath);
        throw error;
      }
      fs.closeSync(descriptor);
      let lockStat: fs.Stats;
      try {
        // Hard-linking publishes the complete lock record atomically.
        try {
          fs.linkSync(candidatePath, lockPath);
        } catch (linkError) {
          if (!hardLinksUnsupported(linkError)) throw linkError;
          createLockExclusively(lockPath, lockContents);
        }
        lockStat = fs.lstatSync(lockPath);
      } finally {
        fs.unlinkSync(candidatePath);
      }
      return () => {
        try {
          const record = readLockRecord(lockPath, lockStat);
          if (record?.contents === lockContents) fs.unlinkSync(lockPath);
        } catch (error) {
          if ((error as NodeJS.ErrnoException).code !== "ENOENT") throw error;
        }
      };
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== "EEXIST") throw error;
    }

    try {
      const record = readLockRecord(lockPath);
      if (record !== undefined) {
        const { stat, contents, bytes } = record;
        const fields = contents?.trimEnd().split("\n") ?? [];
        const [schema, pidText, startIdentity, token] = fields;
        const pid = Number(pidText);
        let staleOwner = false;
        if (
          fields.length === 4 &&
          schema === "typeudon-output-lock/v1" &&
          Number.isInteger(pid) &&
          pid > 0 &&
          pid <= 0x7fff_ffff &&
          token !== undefined
        ) {
          staleOwner = isProcessGone(pid);
          if (!staleOwner && startIdentity !== "-") {
            const now = Date.now();
            if (
              identityCheck?.token !== token ||
              now - identityCheck.at >= IDENTITY_RECHECK_MS
            ) {
              const currentStartIdentity = processStartIdentity(pid);
              identityCheck = {
                token,
                at: now,
                stale:
                  currentStartIdentity !== undefined &&
                  currentStartIdentity !== startIdentity,
              };
            }
            staleOwner = identityCheck.stale;
          }
        } else {
          // A record cut short by a crash or disconnect can be non-empty, so age
          // alone (not size) marks an unparsable lock as abandoned.
          staleOwner = Date.now() - stat.mtimeMs > 5_000;
        }
        if (staleOwner) {
          reclaimStaleOutputLock(lockPath, {
            dev: stat.dev,
            ino: stat.ino,
            contents: bytes,
          });
        }
      }
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== "ENOENT") throw error;
    }
    if (Date.now() >= deadline) {
      throw new Error(
        `Timed out waiting for compiler output lock ${lockPath}.`,
      );
    }
    Atomics.wait(pause, 0, 0, 100);
  }
}

function readLockRecord(lockPath: string, expected?: RegularFileIdentity) {
  const before = fs.lstatSync(lockPath);
  if (expected !== undefined && !sameRegularFileIdentity(before, expected))
    return undefined;
  const invalidRecord = () =>
    new Error(`Compiler output lock must be a regular file: ${lockPath}`);
  const observed = readObservedRegularFile(lockPath, before, invalidRecord);
  return observed === undefined
    ? undefined
    : {
        stat: observed.stat,
        bytes: observed.bytes,
        contents: strictProtocolText(observed.bytes),
      };
}

/** Whether no process has this pid; the same single-host assumption as the lock applies. */
export function isProcessGone(pid: number): boolean {
  try {
    process.kill(pid, 0);
    return false;
  } catch (error) {
    return (error as NodeJS.ErrnoException).code === "ESRCH";
  }
}

// Reading another process's start time spawns `ps` or PowerShell outside Linux, so doing it on
// every 100 ms poll would start a process ten times a second for as long as another compiler holds
// the lock. The verdict cannot be kept for good, because a pid that is reused after its owner died
// is exactly what the comparison detects; it is read again after this long, which delays reclaiming
// such a lock by at most this much.
const IDENTITY_RECHECK_MS = 2_000;

/**
 * Removes the lock only while it is still the exact generation that was judged
 * stale. A dev/ino match alone is not enough: a freed inode can be reused by the
 * next owner's lock file, whose contents carry a fresh token.
 */
export function reclaimStaleOutputLock(
  lockPath: string,
  observed: {
    dev: number | bigint;
    ino: number | bigint;
    contents: string | Buffer;
  },
): boolean {
  const latest = readLockRecord(lockPath, observed);
  if (latest === undefined) return false;
  const sameContents = Buffer.isBuffer(observed.contents)
    ? latest.bytes.equals(observed.contents)
    : latest.contents !== undefined && latest.contents === observed.contents;
  if (!sameContents) return false;
  fs.unlinkSync(lockPath);
  return true;
}

/**
 * Bare `ps`/`powershell.exe` resolve through PATH, which npm scripts extend with
 * the project's node_modules/.bin, so a project-controlled executable would run
 * with the invoking user's privileges. Only absolute system paths are used.
 */
export function processStartIdentityCommand(
  platform: NodeJS.Platform,
  pid: number,
  systemRoot: string = process.env.SystemRoot ?? "C:\\Windows",
): { file: string; args: string[] } {
  if (platform === "win32") {
    return {
      file: path.win32.join(
        systemRoot,
        "System32",
        "WindowsPowerShell",
        "v1.0",
        "powershell.exe",
      ),
      args: [
        "-NoProfile",
        "-NonInteractive",
        "-Command",
        `(Get-Process -Id ${pid}).StartTime.ToUniversalTime().Ticks`,
      ],
    };
  }
  return { file: "/bin/ps", args: ["-o", "lstart=", "-p", String(pid)] };
}

const HARD_LINK_UNSUPPORTED_CODES = new Set(["EPERM", "ENOTSUP", "ENOSYS"]);

function hardLinksUnsupported(error: unknown): boolean {
  return HARD_LINK_UNSUPPORTED_CODES.has(
    (error as NodeJS.ErrnoException).code ?? "",
  );
}

// FAT/exFAT, some network shares and synced folders refuse hard links. O_EXCL
// still makes creation atomic, but the record can be seen half-written; readers
// already treat an unparsable lock as owned until it is empty for 5 seconds.
function createLockExclusively(lockPath: string, contents: string): void {
  const descriptor = fs.openSync(lockPath, "wx", 0o600);
  const mine = fs.fstatSync(descriptor);
  const lostOwnership = () =>
    Object.assign(new Error("output lock was reclaimed while being written"), {
      code: "EEXIST",
    });
  try {
    fs.writeFileSync(descriptor, contents, "utf8");
    // A stalled writer's empty lock can be reclaimed, and the path re-created
    // by another compiler, before this write lands.
    let published: ReturnType<typeof readLockRecord>;
    try {
      published = readLockRecord(lockPath, mine);
    } catch (statError) {
      if ((statError as NodeJS.ErrnoException).code === "ENOENT") {
        throw lostOwnership();
      }
      throw statError;
    }
    if (published?.contents !== contents) throw lostOwnership();
  } finally {
    // A failed record is left for stale-lock aging: unlinking by path could
    // remove a replacement lock another compiler has since acquired.
    fs.closeSync(descriptor);
  }
}

let cachedOwnStartIdentity: string | undefined;

// Another process's identity is never kept for good (see IDENTITY_RECHECK_MS) because a reused
// pid is exactly what the comparison detects; our own cannot change. A failed
// lookup stays retryable so a transient error does not drop pid-reuse
// protection for every later lock.
function ownProcessStartIdentity(): string | undefined {
  cachedOwnStartIdentity ??= processStartIdentity(process.pid);
  return cachedOwnStartIdentity;
}

function processStartIdentity(pid: number): string | undefined {
  try {
    if (process.platform === "linux") {
      const stat = fs.readFileSync(`/proc/${pid}/stat`, "utf8");
      const fields = stat
        .slice(stat.lastIndexOf(")") + 2)
        .trim()
        .split(/\s+/);
      return fields[19];
    }
    const command = processStartIdentityCommand(process.platform, pid);
    return execFileSync(command.file, command.args, {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "ignore"],
    }).trim();
  } catch {
    return undefined;
  }
}
