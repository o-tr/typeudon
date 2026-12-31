// Writes a version into the manifests of one product of this repository.
//
// usage: node set-version.mjs <compiler|importer> <version>, from the root of the repository
import { readdirSync, readFileSync, writeFileSync } from "node:fs";

const [product, version] = process.argv.slice(2);
if (!/^\d+\.\d+\.\d+$/.test(version ?? ""))
  throw new Error(`not a version: ${version}`);

function edit(file, change) {
  const manifest = JSON.parse(readFileSync(file, "utf8"));
  if (manifest.version === version) return;
  change(manifest);
  writeFileSync(file, `${JSON.stringify(manifest, null, 2)}\n`);
}

if (product === "importer") {
  edit("unity/package.json", (manifest) => {
    manifest.version = version;
  });
} else if (product === "compiler") {
  const platforms = readdirSync("packages").map(
    (name) => `packages/${name}/package.json`,
  );
  for (const file of ["package.json", ...platforms])
    edit(file, (manifest) => {
      manifest.version = version;
      for (const name of Object.keys(manifest.optionalDependencies ?? {}))
        manifest.optionalDependencies[name] = version;
    });
  // `pnpm install --frozen-lockfile` compares these with package.json.
  const lockfile = readFileSync("pnpm-lock.yaml", "utf8");
  writeFileSync(
    "pnpm-lock.yaml",
    lockfile.replace(
      /('@ootr\/typeudon-[^']+':\n\s+specifier: )\S+/g,
      `$1${version}`,
    ),
  );
} else {
  throw new Error(`not a product: ${product}`);
}
