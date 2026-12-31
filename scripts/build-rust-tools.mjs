import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { retainedLicenseDocs } from "./lib/retained-license-docs.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const rustDir = path.join(root, "rust");
// Cargo's binary name and the name the wrapper looks the tool up by in the platform manifest.
const cargoBinary = "typeudon-rust-spike";
const toolName = "typeudon";
const targets = {
  "darwin-arm64": {
    platform: "darwin",
    arch: "arm64",
    triple: "aarch64-apple-darwin",
  },
  "darwin-x64": {
    platform: "darwin",
    arch: "x64",
    triple: "x86_64-apple-darwin",
  },
  "linux-arm64": {
    platform: "linux",
    arch: "arm64",
    triple: "aarch64-unknown-linux-gnu",
  },
  "linux-x64": {
    platform: "linux",
    arch: "x64",
    triple: "x86_64-unknown-linux-gnu",
  },
  "win32-arm64": {
    platform: "win32",
    arch: "arm64",
    triple: "aarch64-pc-windows-gnullvm",
  },
  "win32-x64": {
    platform: "win32",
    arch: "x64",
    triple: "x86_64-pc-windows-gnullvm",
  },
};

const requested = process.argv[2] ?? `${process.platform}-${process.arch}`;
const target = targets[requested];
if (target === undefined) {
  throw new Error(
    `unsupported target ${JSON.stringify(requested)}; expected one of ${Object.keys(targets).join(", ")}`,
  );
}

const packageDir = path.join(root, "packages", requested);
const distBin = path.join(packageDir, "dist", "bin");
// Leftovers of an earlier build could otherwise be packed next to the Rust binary.
fs.rmSync(distBin, { recursive: true, force: true });
fs.mkdirSync(distBin, { recursive: true });

for (const source of retainedLicenseDocs) {
  const sourcePath = path.join(root, source);
  if (!fs.existsSync(sourcePath)) {
    throw new Error(`retained license document missing: ${source}`);
  }
  const destinationPath = path.join(packageDir, source);
  fs.mkdirSync(path.dirname(destinationPath), { recursive: true });
  fs.copyFileSync(sourcePath, destinationPath);
}

// The platform package contains the compiler, not the MPL wrapper. Its
// top-level LICENSE must therefore describe the GPL compiler and its exception.
fs.copyFileSync(
  path.join(rustDir, "LICENSE"),
  path.join(packageDir, "LICENSE"),
);
const platformPackage = JSON.parse(
  fs.readFileSync(path.join(packageDir, "package.json"), "utf8"),
);
const releaseTag = `npm-v${platformPackage.version}`;
fs.writeFileSync(
  path.join(packageDir, "SOURCE.txt"),
  [
    "Corresponding Source for this TypeUdon compiler:",
    `https://github.com/o-tr/typeudon/tree/${releaseTag}`,
    `https://github.com/o-tr/typeudon/archive/refs/tags/${releaseTag}.tar.gz`,
    "",
    "The public tag contains the compiler source and its build scripts,",
    "Cargo.lock and the pinned rust/rust-toolchain.toml. From the tag root,",
    "run rust/scripts/apply-tsrs-patches.sh before using Cargo. Keep the",
    "resulting .vendor/tsrs alongside rust/ for offline builds. See",
    "rust/README.md for instructions to obtain the other dependency sources.",
    "The GPL license and additional permissions are in rust/LICENSE and",
    "rust/LICENSE-EXCEPTION. Third-party terms are retained in NOTICE.",
    "",
  ].join("\n"),
);

// Linux binaries are always built with cargo-zigbuild against a glibc 2.17 floor, so they load on
// older distributions even when built on a newer host; so is any target other than the host's.
// The remaining host-native builds (macOS, Windows) use plain cargo.
const host = /^host: (.+)$/m.exec(capture("rustc", ["-vV"]))?.[1];
const zig = host !== target.triple || target.platform === "linux";
const triple =
  target.platform === "linux" ? `${target.triple}.2.17` : target.triple;
// zig's linker rejects the Cortex-A53 erratum flag rustc adds for aarch64 Linux, so that target
// links through a wrapper that drops it before calling the same `zig cc` cargo-zigbuild uses.
const env = { ...process.env };
// Why -lunwind: zig links its libunwind, which the standard library needs here, only when it is named.
const targetFlags =
  zig && target.platform === "win32" ? ["-Clink-arg=-lunwind"] : [];
// Why remapped: otherwise the binary embeds the build machine's CARGO_HOME and checkout paths in
// its panic locations, and the shipped artifact must not depend on where it was built.
const cargoHome = process.env.CARGO_HOME ?? path.join(os.homedir(), ".cargo");
// CARGO_ENCODED_RUSTFLAGS separates flags with U+001F so paths containing spaces stay whole, and
// it takes precedence over RUSTFLAGS, so the caller's own flags are carried over.
const callerFlags =
  process.env.CARGO_ENCODED_RUSTFLAGS?.split("\x1f") ??
  process.env.RUSTFLAGS?.split(/\s+/) ??
  [];
env.CARGO_ENCODED_RUSTFLAGS = [
  ...callerFlags.filter(Boolean),
  ...targetFlags,
  `--remap-path-prefix=${cargoHome}=/cargo`,
  `--remap-path-prefix=${rustDir}=/typeudon/rust`,
  `--remap-path-prefix=${path.join(root, ".vendor")}=/typeudon/.vendor`,
].join("\x1f");
let linkerDirectory;
let headerDirectory;
try {
  if (zig && target.platform === "darwin") {
    // Why declared here: mimalloc includes two CommonCrypto headers that zig does not carry (its libSystem has the function).
    headerDirectory = fs.mkdtempSync(path.join(os.tmpdir(), "udon-headers-"));
    const headers = path.join(headerDirectory, "CommonCrypto");
    fs.mkdirSync(headers);
    fs.writeFileSync(
      path.join(headers, "CommonCryptoError.h"),
      "enum { kCCSuccess = 0 };\n",
    );
    fs.writeFileSync(
      path.join(headers, "CommonRandom.h"),
      "#include <stddef.h>\nint CCRandomGenerateBytes(void *bytes, size_t count);\n",
    );
    const flags = `CFLAGS_${target.triple.replaceAll("-", "_")}`;
    env[flags] = `${env[flags] ?? ""} -I${headerDirectory}`.trim();
  }
  if (zig && target.triple === "aarch64-unknown-linux-gnu") {
    linkerDirectory = fs.mkdtempSync(path.join(os.tmpdir(), "udon-zigcc-"));
    const wrapper = path.join(linkerDirectory, "zigcc.sh");
    fs.writeFileSync(
      wrapper,
      `#!/bin/sh
for argument in "$@"; do
  case "$argument" in
    -Wl,--fix-cortex-a53-843419) ;;
    *) set -- "$@" "$argument" ;;
  esac
  shift
done
exec cargo-zigbuild zig cc -- -target aarch64-linux-gnu.2.17 "$@"
`,
      { mode: 0o755 },
    );
    env.CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER = wrapper;
  }
  run(path.join(rustDir, "scripts", "apply-tsrs-patches.sh"), [], {
    cwd: rustDir,
    env,
  });
  run(
    "cargo",
    [
      zig ? "zigbuild" : "build",
      "--release",
      "--locked",
      "--target",
      triple,
      "--bin",
      cargoBinary,
    ],
    { cwd: rustDir, env },
  );
} finally {
  for (const directory of [linkerDirectory, headerDirectory]) {
    if (directory !== undefined)
      fs.rmSync(directory, { recursive: true, force: true });
  }
}

const suffix = target.platform === "win32" ? ".exe" : "";
const built = path.join(
  rustDir,
  "target",
  target.triple,
  "release",
  `${cargoBinary}${suffix}`,
);
const filename = `${toolName}${suffix}`;
const outputPath = path.join(distBin, filename);
fs.copyFileSync(built, outputPath);
if (target.platform !== "win32") fs.chmodSync(outputPath, 0o755);

fs.writeFileSync(
  path.join(distBin, "manifest.json"),
  `${JSON.stringify(
    {
      schemaVersion: 2,
      target: requested,
      platform: target.platform,
      arch: target.arch,
      tools: { [toolName]: { path: filename, sha256: sha256(outputPath) } },
    },
    null,
    2,
  )}\n`,
);

function sha256(file) {
  return createHash("sha256").update(fs.readFileSync(file)).digest("hex");
}

function capture(command, args) {
  const result = spawnSync(command, args, { encoding: "utf8" });
  if (result.error !== undefined) throw result.error;
  return result.stdout;
}

function run(command, args, options) {
  const result = spawnSync(command, args, { ...options, stdio: "inherit" });
  if (result.error !== undefined) throw result.error;
  if (result.status !== 0)
    throw new Error(`${command} exited with status ${result.status}`);
}
