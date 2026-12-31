import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { compilerPathProblem } from "./compiler_path.js";
import { isSha256Digest, sha256Bytes } from "./digest.js";
import type { PhysicalDirectory } from "./directory_root.js";
import { sameFileIdentity } from "./file_identity.js";
import {
  type OutputDirectory,
  prepareOutputDirectory,
} from "./output_directory.js";
import { acquireOutputManifestLock, isProcessGone } from "./output_lock.js";
import { isSafeTASMOutputName, outputNameKey } from "./output_name.js";
import {
  isOutputRecordMap,
  OUTPUT_RECORD_STAGING_PREFIX,
  writeAtomicOutputRecord,
} from "./output_record.js";
import { strictProtocolText } from "./protocol_text.js";
import {
  readObservedRegularFile,
  readUtf8RegularFile,
} from "./regular_file.js";
import {
  logicalOwnerDirectory,
  type OwnerDirectory,
  sourceDirectoryIdentity,
} from "./source_root.js";

const OUTPUT_MANIFEST_NAME = ".typeudon-outputs.json";
const OUTPUT_MANIFEST_SCHEMA = "typeudon-output-ownership/v2";

interface OutputOwners {
  owners: Record<string, string[]>;
  /** Where each owner's source directory was when it last published. */
  directories?: Record<string, string>;
  outputs: Record<string, string>;
  pendingDeletes: Array<{ outputName: string; sha256: string }>;
  pendingPublishes: Array<{ outputName: string; sha256: string }>;
}

export { sourceDirectoryIdentity } from "./source_root.js";

/** The start of the name of a compile's work directory in the output directory. */
export function workDirectoryPrefix(pid = process.pid): string {
  return `.typeudon-work-${pid}-`;
}

export interface PublicationGuard {
  sourceDir: string | OwnerDirectory;
  /** `publicationGeneration` as it was when the run started. */
  generation: string;
  /** Throws if what the outputs were built from has changed; called under the lock. */
  verify(): void;
}

/** What this source directory has published: its output names and their contents. */
export function publicationGeneration(
  outputDir: string | OutputDirectory,
  sourceIdentity: string,
  sourceDir: string | OwnerDirectory,
): string {
  const output = prepareOutputDirectory(outputDir).existing();
  const current =
    output === undefined
      ? emptyOutputOwners()
      : readOutputOwners(output.physicalPath);
  const directory = logicalOwnerDirectory(sourceDir);
  validateSourceIdentity(sourceIdentity);
  const owners = ownersOf(current, sourceIdentity, directory);
  return generationOf(current, namesOf(current, owners));
}

// The owners a directory answers for: itself and any recorded at its path before it was created
// anew (a re-clone, a branch switch). Why not every owner whose directory is gone: it may only be
// renamed or unmounted. A renamed one is replaced all the same once a new directory publishes at
// its old path, which cannot be told from a re-clone; it gets its programs back when it compiles.
function ownersOf(
  { directories }: OutputOwners,
  sourceIdentity: string,
  sourceDir: OwnerDirectory,
): string[] {
  const directory = sourceDir.path;
  const replaced = Object.keys(directories ?? {}).filter(
    (identity) =>
      identity !== sourceIdentity && directories?.[identity] === directory,
  );
  return [sourceIdentity, ...replaced];
}

function namesOf(
  { owners }: OutputOwners,
  identities: readonly string[],
): string[] {
  return [...new Set(identities.flatMap((identity) => owners[identity] ?? []))];
}

function generationOf(
  { outputs }: Pick<OutputOwners, "outputs">,
  names: readonly string[],
): string {
  return JSON.stringify(
    names.map((outputName) => [outputName, outputs[outputName] ?? ""]).sort(),
  );
}

// Resetting is the user's decision, not an automatic fallback: a manifest this build cannot read
// may record outputs that a fresh one would no longer protect or prune.
function invalidManifest(manifestPath: string): Error {
  return new Error(
    `Invalid compiler output manifest ${manifestPath}. It is unreadable or was written by an incompatible version; delete it to reset output ownership (previously generated outputs in that directory will no longer be pruned).`,
  );
}

function readOutputOwners(outputDir: string): OutputOwners {
  const manifestPath = path.join(outputDir, OUTPUT_MANIFEST_NAME);
  const text = readUtf8RegularFile(manifestPath, () =>
    invalidManifest(manifestPath),
  );
  if (text === undefined) return emptyOutputOwners();
  let parsed: unknown;
  try {
    parsed = JSON.parse(text);
  } catch {
    throw invalidManifest(manifestPath);
  }
  if (parsed === null || typeof parsed !== "object") {
    throw invalidManifest(manifestPath);
  }
  const manifest = parsed as {
    schema?: unknown;
    owners?: unknown;
    directories?: unknown;
    outputs?: unknown;
    pendingDeletes?: unknown;
    pendingPublishes?: unknown;
  };
  if (
    manifest.schema !== OUTPUT_MANIFEST_SCHEMA ||
    !isOutputRecordMap(manifest.owners) ||
    !isOutputRecordMap(manifest.outputs) ||
    (manifest.pendingDeletes !== undefined &&
      !Array.isArray(manifest.pendingDeletes)) ||
    (manifest.pendingPublishes !== undefined &&
      !Array.isArray(manifest.pendingPublishes))
  ) {
    throw invalidManifest(manifestPath);
  }

  const owners: OutputOwners["owners"] = {};
  for (const [sourceIdentity, outputNames] of Object.entries(manifest.owners)) {
    if (
      !isSourceIdentity(sourceIdentity) ||
      !Array.isArray(outputNames) ||
      !outputNames.every(isOwnedOutputName)
    ) {
      throw invalidManifest(manifestPath);
    }
    owners[sourceIdentity] = outputNames;
  }

  const directories: Record<string, string> = {};
  if (manifest.directories !== undefined) {
    if (!isOutputRecordMap(manifest.directories)) {
      throw invalidManifest(manifestPath);
    }
    for (const [identity, directory] of Object.entries(manifest.directories)) {
      if (
        !isSourceIdentity(identity) ||
        typeof directory !== "string" ||
        compilerPathProblem(
          directory,
          "owner directory",
          "absolute-directory",
        ) !== undefined
      ) {
        throw invalidManifest(manifestPath);
      }
      directories[identity] = directory;
    }
  }

  const outputs: OutputOwners["outputs"] = {};
  for (const [outputName, sha256] of Object.entries(manifest.outputs)) {
    if (!isOwnedOutputName(outputName) || !isSha256Digest(sha256)) {
      throw invalidManifest(manifestPath);
    }
    outputs[outputName] = sha256;
  }
  const pendingDeletes = (manifest.pendingDeletes ??
    []) as OutputOwners["pendingDeletes"];
  const pendingPublishes = (manifest.pendingPublishes ??
    []) as OutputOwners["pendingPublishes"];
  if (
    !isOwnedDigestList(pendingDeletes) ||
    !isOwnedDigestList(pendingPublishes)
  ) {
    throw invalidManifest(manifestPath);
  }
  return { owners, directories, outputs, pendingDeletes, pendingPublishes };
}

function emptyOutputOwners(): OutputOwners {
  return { owners: {}, outputs: {}, pendingDeletes: [], pendingPublishes: [] };
}

function isOwnedDigestList(
  outputs: Array<{ outputName: string; sha256: string }>,
): boolean {
  return outputs.every(
    (output) =>
      typeof output?.outputName === "string" &&
      isOwnedOutputName(output.outputName) &&
      isSha256Digest(output.sha256),
  );
}

function isOwnedOutputName(outputName: unknown): outputName is string {
  return (
    typeof outputName === "string" &&
    path.basename(outputName) === outputName &&
    isSafeTASMOutputName(outputName)
  );
}

function isSourceIdentity(value: unknown): value is string {
  return typeof value === "string" && /^directory:\d+:\d+:\d+$/.test(value);
}

function validateSourceIdentity(sourceIdentity: unknown): void {
  if (!isSourceIdentity(sourceIdentity)) {
    throw new Error(
      `Invalid compiler source identity: ${JSON.stringify(sourceIdentity)}`,
    );
  }
}

export function publishOutputGeneration(
  outputDir: string | OutputDirectory,
  sourceIdentity: string,
  outputs: Array<{ outputName: string; tasm: string }>,
  publishArtifacts?: () => void,
  guard?: PublicationGuard,
): void {
  const prepared = outputs.map((output) => {
    const outputName = output.outputName;
    if (!isOwnedOutputName(outputName)) {
      throw new Error(
        `Invalid compiler output name: ${JSON.stringify(outputName)}`,
      );
    }
    return { outputName, tasm: output.tasm };
  });
  validateSourceIdentity(sourceIdentity);
  const sourceDir =
    guard === undefined ? undefined : logicalOwnerDirectory(guard.sourceDir);
  const output = prepareOutputDirectory(outputDir).ensure();
  // Do not sweep *.tasm: only manifest entries can authorize stale-output cleanup.
  output.assertCurrent();
  const release = acquireOutputManifestLock(output.physicalPath);
  try {
    output.assertCurrent();
    removeAbandonedWork(output.physicalPath);
    publishLockedOutputGeneration(
      output,
      sourceIdentity,
      prepared,
      publishArtifacts,
      guard,
      sourceDir,
    );
  } finally {
    release();
  }
}

function publishLockedOutputGeneration(
  output: PhysicalDirectory,
  sourceIdentity: string,
  outputs: Array<{ outputName: string; tasm: string }>,
  publishArtifacts: (() => void) | undefined,
  guard: PublicationGuard | undefined,
  sourceDir: OwnerDirectory | undefined,
): void {
  guard?.verify();
  output.assertCurrent();
  const outputDir = output.physicalPath;
  const current = readOutputOwners(outputDir);
  const owners = { ...current.owners };
  const directories = { ...current.directories };
  const own =
    sourceDir === undefined
      ? [sourceIdentity]
      : ownersOf(current, sourceIdentity, sourceDir);
  const next = outputs.map((output) => output.outputName);
  // Why a run with no programs replaces no other owner: an empty directory at the path may be the
  // mount point of a volume that is not mounted.
  const replaced = next.length === 0 ? [sourceIdentity] : own;
  const previous = namesOf(current, replaced);
  for (const identity of replaced) delete owners[identity];
  const nextDigests = outputs.map((output) => ({
    outputName: output.outputName,
    sha256: crypto
      .createHash("sha256")
      .update(output.tasm, "utf8")
      .digest("hex"),
  }));
  if (guard !== undefined && sourceDir !== undefined) {
    // Another run of the same directory published since this one started. Which of the two read
    // the newer sources is unknown, so only an identical result may be published over it.
    const published = generationOf(current, namesOf(current, own));
    const replacement = Object.fromEntries(
      nextDigests.map((output) => [output.outputName, output.sha256]),
    );
    if (
      published !== guard.generation &&
      published !== generationOf({ outputs: replacement }, next)
    ) {
      throw new Error(
        `Another compile of ${sourceDir.path} published to ${outputDir} while this one was running, so nothing was published. Run the compiler again.`,
      );
    }
    releaseNamesOfOtherDirectories(owners, directories, sourceIdentity, next);
    directories[sourceIdentity] = sourceDir.path;
  }
  if (next.length > 0) owners[sourceIdentity] = next;
  for (const identity of Object.keys(directories)) {
    if (owners[identity] === undefined) delete directories[identity];
  }
  const retained = new Set(Object.values(owners).flat());

  if (publishArtifacts !== undefined && nextDigests.length > 0) {
    writeOutputOwners(path.join(outputDir, OUTPUT_MANIFEST_NAME), {
      ...current,
      pendingPublishes: [...current.pendingPublishes, ...nextDigests],
    });
  }
  publishArtifacts?.();
  output.assertCurrent();

  const retainedAliases = new Set(retained);
  const aliasTargets = new Map<string, string>();
  for (const previousName of previous) {
    if (retained.has(previousName)) continue;
    const target = [...retained].find((name) =>
      outputNamesAliasOnFilesystem(outputDir, previousName, name),
    );
    if (target !== undefined) {
      retainedAliases.add(previousName);
      aliasTargets.set(previousName, target);
    }
  }
  for (const publication of current.pendingPublishes) {
    if (retained.has(publication.outputName)) continue;
    const target = [...retained].find((name) =>
      outputNamesAliasOnFilesystem(outputDir, publication.outputName, name),
    );
    if (target !== undefined) {
      retainedAliases.add(publication.outputName);
      aliasTargets.set(publication.outputName, target);
    }
  }

  const artifactDigests = { ...current.outputs };
  for (const output of nextDigests)
    artifactDigests[output.outputName] = output.sha256;
  for (const outputName of retainedAliases) {
    if (!retained.has(outputName)) delete artifactDigests[outputName];
  }
  for (const output of current.pendingPublishes) {
    if (!retainedAliases.has(output.outputName)) continue;
    const outputPath = path.join(outputDir, output.outputName);
    try {
      const installedDigest = observedArtifactDigest(outputPath);
      // Retained outputs stay owned; reconcile their digest before dropping the publication intent.
      if (installedDigest === output.sha256)
        artifactDigests[
          aliasTargets.get(output.outputName) ?? output.outputName
        ] = installedDigest;
    } catch {
      // A missing interrupted publication has no installed artifact to own.
    }
  }
  const pendingCandidates = [
    ...current.pendingDeletes,
    ...current.pendingPublishes,
  ];
  for (const outputName of previous) {
    if (retainedAliases.has(outputName)) continue;
    const sha256 = artifactDigests[outputName];
    delete artifactDigests[outputName];
    if (sha256 !== undefined) pendingCandidates.push({ outputName, sha256 });
  }
  const pendingDeletes = pendingCandidates.filter(
    (output) => !retainedAliases.has(output.outputName),
  );
  const manifestPath = path.join(outputDir, OUTPUT_MANIFEST_NAME);
  writeOutputOwners(manifestPath, {
    owners,
    directories,
    outputs: artifactDigests,
    pendingDeletes,
    pendingPublishes: [],
  });

  const remainingDeletes: OutputOwners["pendingDeletes"] = [];
  for (const output of pendingDeletes) {
    const outputPath = path.join(outputDir, output.outputName);
    try {
      if (observedArtifactDigest(outputPath) === output.sha256) {
        fs.unlinkSync(outputPath);
      }
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== "ENOENT")
        remainingDeletes.push(output);
    }
  }
  writeOutputOwners(manifestPath, {
    owners,
    directories,
    outputs: artifactDigests,
    pendingDeletes: remainingDeletes,
    pendingPublishes: [],
  });
}

/** Hash only the regular artifact that was observed, not a replacement at
 * the same path. This is not an atomic comparison with a later unlink. */
function observedArtifactDigest(outputPath: string): string | undefined {
  const before = fs.lstatSync(outputPath);
  if (!before.isFile() || before.isSymbolicLink()) return undefined;
  const observed = readObservedRegularFile(
    outputPath,
    before,
    () => new Error(`Invalid compiler artifact ${outputPath}`),
  );
  return observed === undefined ? undefined : sha256Bytes(observed.bytes);
}

/**
 * Two source directories sharing an output directory must not overwrite each other's programs. An
 * owner whose directory is gone, or has been created anew at the same path, gives its names up.
 */
function releaseNamesOfOtherDirectories(
  owners: OutputOwners["owners"],
  directories: Record<string, string>,
  sourceIdentity: string,
  next: readonly string[],
): void {
  const wanted = new Set(next.map(outputNameKey));
  for (const [identity, names] of Object.entries(owners)) {
    const directory = directories[identity];
    if (identity === sourceIdentity || directory === undefined) continue;
    const taken = names.find((name) => wanted.has(outputNameKey(name)));
    if (taken === undefined) continue;
    if (directoryStillIs(directory, identity)) {
      throw new Error(
        `${taken} is already published to this output directory from ${directory}. Give each source directory its own output directory.`,
      );
    }
    const kept = names.filter((name) => !wanted.has(outputNameKey(name)));
    if (kept.length === 0) delete owners[identity];
    else owners[identity] = kept;
  }
}

function directoryStillIs(directory: string, identity: string): boolean {
  try {
    return sourceDirectoryIdentity(directory) === identity;
  } catch (error) {
    const { code } = error as NodeJS.ErrnoException;
    if (code === "ENOENT" || code === "ENOTDIR") return false;
    throw error;
  }
}

/**
 * Removes what killed runs left in the output directory. Called under the lock, which every
 * manifest write holds, so a manifest staging directory seen here has no writer; a compile's work
 * directory is removed only once its process is gone.
 */
function removeAbandonedWork(outputDir: string): void {
  // Only exact observed names may authorize cleanup. A lossy directory
  // enumeration can alias an unrelated filesystem entry.
  for (const bytes of fs.readdirSync(outputDir, { encoding: "buffer" })) {
    const name = strictProtocolText(bytes);
    if (name === undefined) continue;
    const work = /^\.typeudon-work-(\d+)-/.exec(name);
    if (
      name.startsWith(OUTPUT_RECORD_STAGING_PREFIX) ||
      (work !== null && isProcessGone(Number(work[1])))
    ) {
      try {
        const target = path.join(outputDir, name);
        // Both producers create directories with mkdtemp. A prefixed file
        // or link is not one of those directories.
        if (!fs.lstatSync(target).isDirectory()) continue;
        fs.rmSync(target, { recursive: true, force: true });
      } catch {
        // Why not fail: a leftover this user cannot delete (another account's, or a file held
        // open) does not affect the publication, and would block every later one.
      }
    }
  }
}

function outputNamesAliasOnFilesystem(
  outputDir: string,
  leftName: string,
  rightName: string,
): boolean {
  if (leftName === rightName) return true;
  try {
    const left = fs.statSync(path.join(outputDir, leftName), { bigint: true });
    const right = fs.statSync(path.join(outputDir, rightName), {
      bigint: true,
    });
    return (
      left.isFile() &&
      right.isFile() &&
      left.ino !== 0n &&
      sameFileIdentity(left, right)
    );
  } catch {
    return false;
  }
}

function writeOutputOwners(manifestPath: string, owners: OutputOwners): void {
  writeAtomicOutputRecord(manifestPath, {
    schema: OUTPUT_MANIFEST_SCHEMA,
    ...owners,
  });
}
