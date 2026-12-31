# TypeUdon Rust compiler

The compiler behind TypeUdon: it type-checks a TypeScript project and compiles it to a self-contained Udon Assembly program (`.tasm`, format `tasm/v3`). It is the only compiler TypeUdon ships; the npm package in the repository root wraps its binary.

Everything runs in one Rust process. [`tsrs`](https://github.com/oxc-project/tsrs) type-checks the original TypeScript, Oxc transforms it, and the compiler needs no Node or other external tool at run time.

## Pipeline

1. **Check and normalize** (`crates/frontend`): the original TypeScript is type-checked, the project is loaded and linked, and compatibility rewrites are expressed as ordinary TypeScript in the normalization layer (`--emit-normalized-ts <path>` saves it, so the original and normalized programs can be compared in Node).
2. **Typed IR** (`crates/hir`): an owned typed IR in which calls and aggregates are first class. Its passes are in `crates/hir-passes`.
3. **Analysis** (`crates/semantics`, `crates/analysis`): JavaScript value semantics, and the range, completion, exception, array and ownership analyses that prove optimizations safe.
4. **Code generation** (`crates/backend`, `crates/instruction`): extern selection, frames, calls through `JUMP_INDIRECT`, inlining, array/map/string lowering, and late instruction-level passes.

The backend never looks at the AST or the checker. Each method body is generated once and called through fixed argument, return and return-address slots; recursion saves frames on an array stack.

## Build and run

Install [rustup](https://rustup.rs), Git, Bash and `sha256sum`. From the
repository root, prepare the patched tsrs checkout before running Cargo.
Repeat this step when the tsrs revision or patches change. The first build
downloads the pinned toolchain.

```sh
rust/scripts/apply-tsrs-patches.sh
cd rust
cargo build --locked

# One behaviour class to one .tasm file
cargo run --locked -- examples/Hello.ts output/hello.tasm

# Many files: request current complete batch receipt and write authenticated TASM artifacts
cargo run --locked -- --batch output/batch --batch-receipt-v2 path/to/A.ts path/to/B.ts
```

Current batch consumers request `--batch-receipt-v2` and validate the
complete producer-owned receipt plus actual artifact bytes before accepting
a generation. The raw CLI without that flag emits historical v1
artifact/diagnostic evidence only; progress does not prove current
coverage.

The `examples/` directory holds small programs (`Hello.ts`, `If.ts`, `Methods.ts`, `Scalars.ts`, `Loops.ts`).

A `.tasm` file is a JSON header (typed scalar heap, behaviour and inspector metadata) between `---` fences, followed by the Udon Assembly.

### Machine-readable single-file outcome

The ordinary single-file command retains its selection JSON on stdout on
success and human diagnostics on stderr on failure. Use
`--single-outcome <output.tasm> -- <input.ts> [single-file options]` to request one
`typeudon-single-outcome/v1` JSON document on stdout instead. In this mode the
output path comes first, and the `--` separator before the input is required.
This option does not change which program is
compiled, the artifact, human stderr diagnostics, or exit status.

- `status: "ok"` (exit 0) includes `selection`, as in the ordinary output.
- `status: "refused"` (exit 1) includes `code` equal to
  `TYPESCRIPT_DIAGNOSTIC` or `UNSUPPORTED` and a human-readable `diagnostic`.
  These are the typed source rejections.
- `status: "skipped"` (exit 1, no artifact) includes `code` equal to
  `NO_BEHAVIOUR_CLASS` when the compiler proves the requested file supplies no
  eligible entry. This is not a refusal or an unknown method/request error.
- `status: "failed"` (exit 1) has the same failure fields, but describes I/O
  (`IO_ERROR`), another classified failure, or an unclassified error
  (`code: null`). These are not clean source refusals.

Machine callers should use the versioned record with the process status and
validate any expected artifact separately. A panic, signal, or malformed or
missing record is not a refusal. A plain exit 1 without a record is ambiguous
and must not be counted as a matching refusal by comparison tooling. Codes in
the existing `--batch` manifest's `failures` remain unchanged.

`--claims` is for test runs. The artifact then lists, in a section after the code, what the
compiler proved of the values its `EXTERN`s read and write: integer ranges, sums that are zero or
more, references that are present, tests that always answer one way, finite sets of numbers and
ASCII strings. It also lists, at reads that relied on a declared or narrowed type of literals,
`null`, `boolean`, `number` or `string`, the set the value must be in; this covers reads of a value,
not the moves and keys that are never read. The program is otherwise the same.

## Which classes become programs

A class becomes a root behaviour program only if all of these hold:

1. It carries the `@UdonBehaviour()` decorator from the TypeUdon stubs.
2. It extends `TypeUdonBehaviour`, directly or through a base class in the project.
3. Its name equals the file name without `.ts` (case-sensitive).

An undecorated concrete subclass of the same host base can also produce a sub-behaviour program. An undecorated abstract base is not a standalone program. In `--batch`, files proven to be helpers are skipped before independent linking, type checking and lowering. An unreadable, unparseable or inconclusive input goes through the normal compiler diagnostics. Helpers are still checked and pulled in when a program uses them. Single-file compilation is unchanged. If two sources would produce the same class name, both fail and neither is written.

## Semantics

- Standard TypeScript follows ECMAScript, with Node as the reference oracle; code written against the .NET-side stubs (for example `UdonInt`) follows .NET/Unity.
- Where the semantics cannot be guaranteed, the compiler refuses the program with a diagnostic instead of emitting non-conforming Udon Assembly.
- The compiler treats the project as the whole world: prototype mutation, Proxy traps and dynamic code evaluation are not modeled and are rejected where they appear in a recognizable form.

Known differences from Node:

- **Recursion depth.** Node's stack limit depends on the version and the frame size and is not portable. Generated programs save recursion frames on an array stack, so they have no fixed depth limit and finish as long as the VM has memory.
- **Array length.** Arrays of more than 2,147,483,591 elements (`0x7FFFFFC7`, the largest maximum .NET documents) are not supported. This is a limit of the compiler, not of the runtime: a constant length beyond it is refused, and no run-time check is added for a length known only at run time.
- **Async continuations.** Udon has no microtask queue. Module initialization drains its ready jobs once before the first exported event. Pending promises do not block entry. This checkpoint runs synchronously even when slicing is enabled, so it can extend the first frame. Startup jobs requiring a shared behaviour queue are unsupported. During ordinary events, a continuation after `await` or `.then` is queued and drained by a delayed event one frame later, so other Udon events can run between the synchronous part and the first continuation. Code that assumes nothing runs in between is affected.

## Status

Udon ABI and VM behaviour are authoritative in Unity (6000.0.67f1 with Worlds SDK 3.11.0-beta.1, the supported target). Unity-layer externs are largely refused by design (fail closed), and UdonSharp output is not a target. Extern declarations follow the public API of that SDK; the compiler does not yet check an extern's minimum SDK version.

## License

The Rust compiler is GPL-3.0-or-later with additional permissions; see
[LICENSE](LICENSE), [LICENSE-EXCEPTION](LICENSE-EXCEPTION), and
[NOTICE](../NOTICE). The Node.js wrapper, stubs and Unity importer remain
MPL-2.0.

## Corresponding Source

For an npm compiler package, download the exact public release tag named
in its SOURCE.txt (v followed by the package version). The tag contains
the sources used for the build, Cargo.lock, the pinned toolchain and the
build scripts. To prepare an offline copy, start at the root of a fresh
checkout of that tag with network access.

```sh
rust/scripts/apply-tsrs-patches.sh
cd rust
mkdir -p .cargo
cargo vendor --locked vendor > .cargo/config.toml
cargo build --locked --offline
```

The script fetches the revision pinned in `rust/Cargo.toml` and applies the
[local patches](patches/tsrs/README.md). Cargo resolves tsrs as a path
dependency, so `cargo vendor` skips it. Keep the entire `.vendor/tsrs` tree
at the repository root, including the bundled declaration files and the
patch stamp, together with `rust/vendor` and `rust/.cargo/config.toml`.
Copy hidden directories too when moving the source to an offline machine.
Install the pinned toolchain and required build tools there in advance.

For each registry dependency, the locked crate archive is available at
https://static.crates.io/crates/NAME/NAME-VERSION.crate (substitute the locked
name and version); Git dependencies use the repository and commit in Cargo.lock.
Retain all license notices. The platform build commands and
target configuration are in scripts/build-rust-tools.mjs at the same tag.
The toolchain version is in rust-toolchain.toml. General-purpose build tools
and system libraries are subject to their own licenses; see NOTICE for the
linked runtime components and upstream sources.

Distributors must keep the exact Corresponding Source freely available for
the duration of binary distribution, including the fixed dependency sources
and any local modifications. A source tag alone is not sufficient if a
required upstream source ceases to be available.

The MDN attribution index can be verified with
`python3 scripts/mdn-attribution.py --check` from the repository root. To
regenerate it, supply the MDN content archive for the snapshot recorded
in the script and index using `--mdn-archive`; review the provenance when
changing the tsrs pin. The snapshot is a historical reference for page
titles, not a claim of an exact upstream generator input revision. A tsrs pin
change runs the check in the same change; when the new libraries cite pages the
recorded snapshot does not have, move `SNAPSHOT` in the script to a newer MDN
content commit.
