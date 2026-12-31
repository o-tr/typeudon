# CLAUDE.md

This repository contains the Rust TypeScript-to-Udon Assembly compiler, the npm wrapper that ships it, the
UdonSharp-compatible TypeScript stubs and the Unity TASM importer. `src/transpiler/` is the Node wrapper around
the Rust binary; it is not a compiler. For the compiler read `rust/README.md`.

## Decision criteria

1. Preserve ECMAScript semantics. Node is the reference implementation and differential oracle; never emit ASM
   whose observable behaviour contradicts ECMAScript. Engine-specific limits such as call stack depth are not
   required.
2. Absorb differences between the source language and Udon in the compiler rather than asking callers to work
   around them.
3. Fail closed. When conforming behaviour cannot be guaranteed, reject the program with a diagnostic instead of
   emitting non-conforming ASM.
4. Keep semantic complexity in the normalization layer (`rust/crates/frontend-normalize/src/tsnormalize`).

Untrusted input (user source, CLI arguments, files loaded from outside the process) is validated once when it
enters the compiler; data produced inside the process is trusted. The compiler targets the project's own
TypeScript: prototype mutation, Proxy traps and dynamic code evaluation are rejected or out of scope.

## Compiler generality

Implement supported TypeScript semantics through general language rules and analysis. Do not add branches that
recognise particular application code (names, literals, messages, paths, or printed source bodies). Treat an
application reproduction as evidence of a general gap: implement the general rule or reject the case with a
diagnostic.

## Provenance: no analysis of Unity or VRChat code

Do not decompile, disassemble, read IL (including through reflection), inspect native binaries or their symbols,
or recover constants, tables or evaluation order from Unity or the VRChat SDK, and do not read UnityCsReference.
Allowed evidence is public documentation and black-box observation through public APIs.

Implement only from public documentation and black-box measurements.

## Commands

```bash
rust/scripts/apply-tsrs-patches.sh
cd rust
cargo build --locked
cargo fmt --check
cargo clippy --locked --workspace -- -D warnings

cd ..
pnpm install
pnpm typecheck
pnpm build
```

## Layout

```text
rust/crates/frontend*/         the frontend, one crate per layer (type check, normalization, lowering to the typed IR, project loading, passes)
rust/crates/hir/           typed IR
rust/crates/hir-passes/    the passes over the typed IR
rust/crates/semantics/     JavaScript value semantics
rust/crates/analysis/      range, completion, exception, array and ownership analyses
rust/crates/backend/       Udon code generation
rust/crates/instruction/   late instruction-level passes
rust/src                   CLI and batch driver
src/                       Node wrapper, CLI and published stubs
unity/                     TASM importer
```

## Contribution rights

Follow CONTRIBUTING.md for DCO sign-offs and explicit CLA acceptance. A human
submitter must review AI-assisted changes and personally certify their rights.
Do not generate another person's sign-off or CLA acceptance on their behalf.
