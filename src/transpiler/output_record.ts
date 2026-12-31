import fs from "node:fs";
import path from "node:path";
import { createOwnedDirectory } from "./owned_directory.js";

export const OUTPUT_RECORD_STAGING_PREFIX = ".udon-outputs-";

/** A named map in a parsed output record is a JSON object, not an array. */
export function isOutputRecordMap(
  value: unknown,
): value is Record<string, unknown> {
  return value !== null && typeof value === "object" && !Array.isArray(value);
}

/** Atomically publish a complete JSON record under the caller's output-directory lock. */
export function writeAtomicOutputRecord(
  recordPath: string,
  record: object,
): void {
  const outputDir = path.dirname(recordPath);
  const stagingDirectory = createOwnedDirectory(
    path.join(outputDir, OUTPUT_RECORD_STAGING_PREFIX),
  );
  try {
    const temporaryPath = path.join(stagingDirectory.path, "manifest.json");
    fs.writeFileSync(temporaryPath, JSON.stringify(record), {
      encoding: "utf8",
      flag: "wx",
      mode: 0o600,
    });
    stagingDirectory.assertOwned();
    fs.renameSync(temporaryPath, recordPath);
  } finally {
    stagingDirectory.remove();
  }
}
