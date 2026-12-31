#!/usr/bin/env node
// Writes the license notices of every crate linked into the shipped Rust compiler to
// rust/third_party/licenses/dependencies.txt, or with --check verifies that the file is current.
// The texts come from the crates' own sources (the directories `cargo metadata` reports), so no
// tool beyond cargo is needed; identical texts are written once with the crates that carry them.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const output = path.join(root, "rust/third_party/licenses/dependencies.txt");
const compare = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
const noticeName =
  /^(licen[cs]e|copying|notice|unlicen[cs]e|copyright)([-_.].*)?$/i;

const metadata = JSON.parse(
  execFileSync(
    "cargo",
    [
      "metadata",
      "--locked",
      "--format-version",
      "1",
      "--manifest-path",
      "Cargo.toml",
    ],
    {
      cwd: path.join(root, "rust"),
      encoding: "utf8",
      maxBuffer: 256 * 1024 * 1024,
    },
  ),
);
const byId = new Map(metadata.packages.map((pkg) => [pkg.id, pkg]));
const nodes = new Map(metadata.resolve.nodes.map((node) => [node.id, node]));

// A crate is shipped when the compiler binary reaches it through normal dependencies; build and
// dev dependencies run on the build machine and are not linked in.
const shipped = new Set();
const pending = [metadata.resolve.root];
while (pending.length > 0) {
  const id = pending.pop();
  if (shipped.has(id)) continue;
  shipped.add(id);
  for (const dep of nodes.get(id).deps) {
    if (dep.dep_kinds.some((kind) => kind.kind === null)) pending.push(dep.pkg);
  }
}

// The patched tsrs checkout (rust/patches/tsrs) is linked from a path, but it is upstream code and
// is listed under the git source it was taken from.
const patchedTsrs = path.join(root, ".vendor", "tsrs") + path.sep;
const tsrsRev = /^tsrs_core = .*rev = "([0-9a-f]{40})"/m.exec(
  fs.readFileSync(path.join(root, "rust/Cargo.toml"), "utf8"),
)?.[1];
const tsrsSource = `git+https://github.com/oxc-project/tsrs?rev=${tsrsRev}#${tsrsRev}`;
const isPatchedTsrs = (pkg) => pkg.manifest_path.startsWith(patchedTsrs);
for (const id of shipped) {
  const pkg = byId.get(id);
  if (isPatchedTsrs(pkg)) pkg.source = tsrsSource;
}

const packages = [...shipped]
  .map((id) => byId.get(id))
  .filter((pkg) => pkg.source !== null)
  .sort((a, b) => compare(a.name, b.name) || compare(a.version, b.version));

// Where a crate that publishes no license file in its package gets its text: the documents the
// repository already retains for the upstreams it vendors, or a file in `upstream/` named after the
// repository the crate declares. A crate with neither fails the run, so no linked crate is silent.
const licenses = path.join(root, "rust/third_party/licenses");
const retained = {
  "oxc-project/oxc": ["oxc-LICENSE.txt"],
  "oxc-project/tsrs": ["tsrs-LICENSE.txt", "tsrs-NOTICE.txt"],
};
const slugOf = (pkg) => {
  const match = /github\.com[/:]([^/\s]+\/[^/?#.\s]+)/.exec(
    `${pkg.repository ?? ""} ${pkg.source ?? ""}`,
  );
  return match ? match[1] : null;
};

// Notices below the crate root count too: regex-syntax keeps the Unicode Data Files terms of its
// generated tables in src/unicode_tables/LICENSE-UNICODE, which a root-only listing would drop.
// Names are relative paths, so equal file names in different directories stay distinct.
const noticeFiles = (directory, relative = "") =>
  fs
    .readdirSync(path.join(directory, relative), { withFileTypes: true })
    .flatMap((entry) => {
      const name = path.posix.join(relative, entry.name);
      if (entry.isDirectory()) return noticeFiles(directory, name);
      return entry.isFile() && noticeName.test(entry.name) ? [name] : [];
    })
    .sort();

const texts = new Map();
const lines = [];
const missing = [];
const add = (pkg, name, file) => {
  const text = fs.readFileSync(file, "utf8").replace(/\r\n/g, "\n").trim();
  const hash = createHash("sha256").update(text).digest("hex");
  if (!texts.has(hash)) texts.set(hash, { text, users: [] });
  const user = `${pkg.name} ${pkg.version} (${name})`;
  const { users } = texts.get(hash);
  if (!users.some((entry) => entry.startsWith(`${pkg.name} ${pkg.version} (`)))
    users.push(user);
  return hash.slice(0, 8);
};
for (const pkg of packages) {
  const directory = path.dirname(pkg.manifest_path);
  const files = noticeFiles(directory);
  const hashes = files.map((name) =>
    add(pkg, name, path.join(directory, name)),
  );
  let from = "";
  // Only a notice at the crate root states the crate's own license; nested ones cover bundled data.
  if (!files.some((name) => !name.includes("/"))) {
    const slug = slugOf(pkg);
    const candidates = slug
      ? (retained[slug] ?? [`upstream/${slug.replace("/", "-")}-LICENSE.txt`])
      : [];
    const found = candidates.filter((name) =>
      fs.existsSync(path.join(licenses, name)),
    );
    if (found.length === 0)
      missing.push(`${pkg.name} ${pkg.version} (${slug ?? "no repository"})`);
    for (const name of found)
      hashes.push(add(pkg, path.basename(name), path.join(licenses, name)));
    from = " (upstream repository)";
  } else {
    // A crate that carries notices of its own (the third-party portions it adapts) still falls under
    // its repository's license, so that text is listed beside them.
    for (const name of retained[slugOf(pkg)] ?? []) {
      const hash = add(pkg, path.basename(name), path.join(licenses, name));
      if (!hashes.includes(hash)) hashes.push(hash);
    }
  }
  // Why not the repository for tsrs: it does not say which revision is linked.
  const origin = isPatchedTsrs(pkg)
    ? pkg.source
    : (pkg.repository ?? pkg.homepage ?? pkg.source).replace(/^registry\+/, "");
  lines.push(
    `- ${pkg.name} ${pkg.version}: ${pkg.license ?? pkg.license_file ?? "no license expression"}; ${origin}; texts ${hashes.join(", ")}${from}`,
  );
}
if (missing.length > 0) {
  console.error(
    `no license text for: ${missing.join(", ")}. Put the upstream text in rust/third_party/licenses/upstream/<owner>-<repository>-LICENSE.txt`,
  );
  process.exit(1);
}

// The standard library is linked into every binary too, with the crates it vendors and the Unicode
// tables of core. The toolchain ships the notice of exactly the release that built the binary
// (share/doc/rust/COPYRIGHT-library.html), so its in-tree summary and every out-of-tree license text
// are taken from there; texts equal to a crate's are written once. Why a fixed list of crates: the
// document also covers the tools the toolchain builds with (clap, rand, ...), which no binary
// contains, and listing them would claim the compiler carries them.
const stdLinked = new Set([
  "cfg-if",
  "foldhash",
  "gimli",
  "hashbrown",
  "libc",
  "memchr",
  "rustc-demangle",
  "windows-link",
  "windows-sys",
]);
const toolchainChannel = /channel\s*=\s*"([^"]+)"/.exec(
  fs.readFileSync(path.join(root, "rust/rust-toolchain.toml"), "utf8"),
)[1];
const sysroot = execFileSync("rustc", ["--print", "sysroot"], {
  cwd: path.join(root, "rust"),
  encoding: "utf8",
}).trim();
const stdNotice = path.join(sysroot, "share/doc/rust/COPYRIGHT-library.html");
if (!fs.existsSync(stdNotice)) {
  console.error(
    `${stdNotice} is missing; install the rustc component of the toolchain in rust/rust-toolchain.toml`,
  );
  process.exit(1);
}
const htmlText = (fragment) =>
  fragment
    .replace(/<(script|style)[\s\S]*?<\/\1>/g, "")
    .replace(/<br\s*\/?>|<\/(p|li|h\d|tr|div|summary|pre)>/g, "\n")
    .replace(/<[^>]+>/g, "")
    .replace(/&#(\d+);/g, (_, code) => String.fromCodePoint(Number(code)))
    .replace(/&#x([0-9a-f]+);/gi, (_, code) =>
      String.fromCodePoint(parseInt(code, 16)),
    )
    .replace(/&lt;/g, "<")
    .replace(/&gt;/g, ">")
    .replace(/&quot;/g, '"')
    .replace(/&amp;/g, "&");
const stdHtml = fs.readFileSync(stdNotice, "utf8");
const [stdIntro, stdCrates] = stdHtml.split(
  /<h2 id="out-of-tree-dependencies">/,
);
const stdPackages = stdCrates
  .split(/<h3>📦 /)
  .slice(1)
  .filter((block) =>
    stdLinked.has(
      /^([^<]+)</
        .exec(block)[1]
        .trim()
        .replace(/-\d[^-]*$/, ""),
    ),
  )
  .map((block) => {
    const name = /^([^<]+)</.exec(block)[1].trim();
    const license = /<b>License:<\/b>\s*([^<]*)</.exec(block)?.[1].trim() ?? "";
    const files = [
      ...block.matchAll(
        /<summary><code>([^<]*)<\/code><\/summary>\s*<pre>([\s\S]*?)<\/pre>/g,
      ),
    ].map(([, file, body]) => [
      file,
      htmlText(body).replace(/\r\n/g, "\n").trim(),
    ]);
    return { name, license, files };
  })
  .sort((a, b) => compare(a.name, b.name));
for (const name of stdLinked)
  if (!stdPackages.some((pkg) => pkg.name.replace(/-\d[^-]*$/, "") === name)) {
    console.error(`${stdNotice} no longer lists ${name}; update stdLinked`);
    process.exit(1);
  }
// Crates the toolchain notice omits although the standard library depends on them (see the README in
// the directory); their texts are the license files of each crate's published package.
// The list and versions are those of the library/Cargo.lock of this toolchain release; another release can
// depend on other crates or versions, so the script stops until the list has been checked against it.
const stdExtraToolchain = "1.100.1";
if (toolchainChannel !== stdExtraToolchain) {
  console.error(
    `std-extra lists the crates the ${stdExtraToolchain} notice omits; check library/Cargo.lock of ${toolchainChannel} (addr2line, adler2, miniz_oxide, object, compiler_builtins and any other crate the notice omits) and update stdExtra and stdExtraToolchain`,
  );
  process.exit(1);
}
const stdExtraDir = path.join(licenses, "std-extra");
const stdExtra = [
  {
    name: "adler2-2.0.1",
    license: "0BSD OR MIT OR Apache-2.0",
    files: [
      "adler2-2.0.1-LICENSE-0BSD.txt",
      "adler2-2.0.1-LICENSE-APACHE.txt",
      "adler2-2.0.1-LICENSE-MIT.txt",
    ],
  },
  {
    name: "addr2line-0.27.1",
    license: "Apache-2.0 OR MIT",
    files: [
      "addr2line-0.27.1-LICENSE-APACHE.txt",
      "addr2line-0.27.1-LICENSE-MIT.txt",
    ],
  },
  {
    name: "compiler_builtins-0.1.160",
    license: "MIT AND Apache-2.0 WITH LLVM-exception AND (MIT OR Apache-2.0)",
    files: ["compiler_builtins-0.1.160-LICENSE.txt"],
  },
  {
    name: "miniz_oxide-0.9.1",
    license: "MIT OR Zlib OR Apache-2.0",
    files: [
      "miniz_oxide-0.9.1-LICENSE.txt",
      "miniz_oxide-0.9.1-LICENSE-APACHE.txt",
      "miniz_oxide-0.9.1-LICENSE-MIT.txt",
      "miniz_oxide-0.9.1-LICENSE-ZLIB.txt",
    ],
  },
  {
    name: "object-0.39.1",
    license: "Apache-2.0 OR MIT",
    files: [
      "object-0.39.1-LICENSE-APACHE.txt",
      "object-0.39.1-LICENSE-MIT.txt",
    ],
  },
].map(({ name, license, files }) => ({
  name,
  license,
  files: files.map((file) => [
    file,
    fs
      .readFileSync(path.join(stdExtraDir, file), "utf8")
      .replace(/\r\n/g, "\n")
      .trim(),
  ]),
}));
stdPackages.push(...stdExtra);
stdPackages.sort((a, b) => compare(a.name, b.name));
const stdLines = [];
// The in-tree code is Apache-2.0 OR MIT and the tables of core are Unicode-3.0; the toolchain
// ships those texts beside the notice.
for (const license of ["Apache-2.0", "MIT", "Unicode-3.0"]) {
  const text = fs
    .readFileSync(
      path.join(sysroot, "share/doc/rust/licenses", `${license}.txt`),
      "utf8",
    )
    .replace(/\r\n/g, "\n")
    .trim();
  const hash = createHash("sha256").update(text).digest("hex");
  if (!texts.has(hash)) texts.set(hash, { text, users: [] });
  texts.get(hash).users.push(`Rust standard library (${license})`);
  stdLines.push(
    `- Rust standard library, ${license}: texts ${hash.slice(0, 8)}`,
  );
}
for (const pkg of stdPackages) {
  const hashes = pkg.files.map(([file, text]) => {
    const hash = createHash("sha256").update(text).digest("hex");
    if (!texts.has(hash)) texts.set(hash, { text, users: [] });
    const { users } = texts.get(hash);
    const user = `${pkg.name} (${file}, Rust standard library)`;
    if (!users.some((entry) => entry.startsWith(`${pkg.name} (`)))
      users.push(user);
    return hash.slice(0, 8);
  });
  stdLines.push(`- ${pkg.name}: ${pkg.license}; texts ${hashes.join(", ")}`);
}

const sections = [...texts.entries()]
  .sort(([a], [b]) => compare(a, b))
  .map(
    ([hash, { text, users }]) =>
      `### ${hash.slice(0, 8)}\nCarried by: ${users.join(", ")}\n\n${text}`,
  );
const document = [
  "# Third-party licenses of the Rust compiler's dependencies",
  "",
  `Generated by scripts/rust-dependency-licenses.mjs from rust/Cargo.lock (${packages.length} crates); do not edit.`,
  'The compiler\'s own crates are covered by rust/LICENSE and rust/LICENSE-EXCEPTION. A crate licensed "Apache-2.0 OR GPL-2.0-only" (self_cell) is used under Apache-2.0; its GPL-2.0 text is listed only because the crate publishes it. A crate that publishes no license file in its package carries the text of its upstream repository (the documents retained beside this file, or rust/third_party/licenses/upstream/ in the source repository, whose README records the revision each text was read at); generation fails when a linked crate has none.',
  "",
  "## Crates",
  "",
  ...lines,
  "",
  "## Rust standard library",
  "",
  `The standard library of the pinned toolchain (${toolchainChannel}) is linked into the compiler. ${htmlText(
    stdIntro
      .split(/<h2 id="longer-version">/)[1]
      .split(/<h2 id="in-tree-files">/)[0],
  )
    .replace(/^\s*Longer version\s*/, "")
    .replace(/\s+/g, " ")
    .trim()}`,
  "",
  htmlText(stdIntro.split(/<h2 id="in-tree-files">/)[1])
    .replace(/[ \t]+\n/g, "\n")
    .replace(/\n{2,}/g, "\n")
    .replace(/^[ \t]+/gm, "")
    .trim(),
  "",
  `Licenses of the standard library and of the crates it may link, in the versions of the toolchain notice, plus the crates it omits (rust/third_party/licenses/std-extra in the source repository, from the toolchain library/Cargo.lock) (${stdPackages.length} crates):`,
  "",
  ...stdLines,
  "",
  "## License texts",
  "",
  sections.join("\n\n---\n\n"),
  "",
].join("\n");

if (process.argv.includes("--check")) {
  const current = fs.existsSync(output) ? fs.readFileSync(output, "utf8") : "";
  if (current !== document) {
    console.error(
      "rust/third_party/licenses/dependencies.txt is out of date; run: node scripts/rust-dependency-licenses.mjs",
    );
    process.exit(1);
  }
  console.log(`dependency licenses are current (${packages.length} crates)`);
} else {
  fs.writeFileSync(output, document);
  console.log(
    `wrote ${path.relative(root, output)} (${packages.length} crates, ${texts.size} texts)`,
  );
}
