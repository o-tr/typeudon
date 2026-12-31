// Fails when a platform binary embeds a data blob that oxc-browserslist ships (the caniuse data is
// CC-BY-4.0, and the baseline, node and electron tables are of other origins), whose attribution no
// package carries: the data is only linked in when something in the compiler's dependency tree starts to
// use it. Usage: node scripts/check-no-caniuse-data.mjs <binary>...
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const rustDir = path.join(
  path.dirname(fileURLToPath(import.meta.url)),
  "..",
  "rust",
);
const metadata = spawnSync(
  "cargo",
  ["metadata", "--locked", "--format-version", "1"],
  { cwd: rustDir, encoding: "utf8", maxBuffer: 1 << 28 },
);
if (metadata.status !== 0) throw new Error(metadata.stderr);
const packages = JSON.parse(metadata.stdout).packages;
const crate = packages.find((p) => p.name === "oxc-browserslist");
// oxc_compat carries its engine-version tables as Rust code, so they cannot be matched by content, and an optimized
// binary may keep their numbers while dropping every name. The crate is linked for its Engine type; the table is
// reached through the target-driven constructors of oxc_transformer and through the conversion of a Babel options value (its
// `env` preset), which this repository's own sources must therefore not name (TransformOptions::default() does not reach it). The names the table brings into a binary are
// checked as well.
const compat = packages.find((p) => p.name === "oxc_compat");
const compatMarkers =
  compat === undefined ? [] : ["es_features", "ES2015ArrowFunctions"];
const targetApis =
  /\b(TransformOptions::from_target|from_target_list|try_from_query|EngineTargets|BabelTargets|BabelOptions|BabelEnvOptions|EnvOptions|ESFeature|ESTarget|BrowserslistQuery)\b/;
function* rustSources(dir) {
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      if (!["target", "third_party", "node_modules"].includes(entry.name))
        yield* rustSources(full);
    } else if (entry.name.endsWith(".rs")) yield full;
  }
}
if (compat !== undefined) {
  for (const file of rustSources(rustDir)) {
    const hit = targetApis.exec(fs.readFileSync(file, "utf8"));
    if (hit !== null) {
      console.error(
        `${file} names ${hit[0]}, which reaches oxc_compat's engine table`,
      );
      process.exit(1);
    }
  }
}
if (crate === undefined && compat === undefined) process.exit(0);

const blobs = [];
if (crate !== undefined) {
  const generated = path.join(
    path.dirname(crate.manifest_path),
    "src/generated",
  );
  for (const name of fs.readdirSync(generated)) {
    if (name.endsWith(".deflate"))
      blobs.push([name, fs.readFileSync(path.join(generated, name))]);
  }
  if (blobs.length === 0)
    throw new Error(`no browser data found in ${generated}`);
}

let failed = false;
for (const binary of process.argv.slice(2)) {
  const content = fs.readFileSync(binary);
  for (const [name, blob] of blobs) {
    if (content.includes(blob)) {
      console.error(`${binary} embeds ${name} of oxc-browserslist`);
      failed = true;
    }
  }
  for (const marker of compatMarkers) {
    if (content.includes(marker)) {
      console.error(`${binary} contains "${marker}" of oxc_compat`);
      failed = true;
    }
  }
}
process.exit(failed ? 1 : 0);
