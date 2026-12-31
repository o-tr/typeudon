# TypeUdon

[English](README.md) | [日本語](README.ja.md)

TypeUdon is a Rust-native TypeScript to self-contained Udon Assembly (`.tasm`) compiler with UdonSharp-compatible TypeScript stubs.

> TypeUdon is an independent project. It is not affiliated with, endorsed by or sponsored by VRChat Inc., Unity Technologies or the UdonSharp project. VRChat, Udon, UdonSharp and Unity are names and trademarks of their respective owners, and are used here only to say which platforms the output targets and which APIs the stubs mirror. TypeUdon contains no part of the VRChat SDK or of Unity, and does not distribute them; you install them yourself under their own terms.

## Where TypeUdon fits

TypeUdon does not replace UdonSharp. Write the core logic that is hard to express or hard to keep safe in U# in TypeScript and compile it with TypeUdon; keep the code that touches the Unity layer in UdonSharp. The aim is logic that is easier to test (it also runs in Node), safer, easier to write, and that U# code can use through a simple surface. The goals are safety and run-time speed; coverage of Unity-layer externs and components is deliberately not one of them, and a construct the compiler cannot compile with the semantics of its notation (ECMAScript for standard TypeScript, .NET/Unity for code written against the Udon stubs such as `UdonInt`) is refused with a diagnostic (see [Supported scope and known refusals](#supported-scope-and-known-refusals)).

## Features

- Rust-native TypeScript checking and normalization -> typed HIR -> backend -> Udon Assembly (`rust/`)
- Optional optimization within the typed-HIR and emission pipeline
- Batch transpilation for directories
- UdonSharp-compatible stubs for VRChat/Unity types

## Installation

Use Node.js 24 or newer. To build from a checkout, install pnpm 10.15.1 and the [Rust build prerequisites](rust/README.md#build-and-run). Linux also requires [Zig and cargo-zigbuild](#building-the-platform-packages). Run these commands at the repository root.

```bash
pnpm install --frozen-lockfile
pnpm build:package
node dist/cli/index.js --help
```

For a local build, replace `typeudon` in the examples below with `node dist/cli/index.js`. To use a version released on npm, run the following in your project.

```bash
pnpm add @ootr/typeudon
```

## Supported scope and known refusals

TypeUdon compiles the project's own TypeScript, treating the program it sees as the whole world: Proxy traps, prototype mutation (including assignments to `.prototype`), `eval` and `new Function` are not modeled and are rejected where they appear in a recognizable form.

Release policy: a construct is either compiled to Udon Assembly that behaves as ECMAScript defines (Node is the reference), or refused with a diagnostic. A refusal is a known limitation, not a defect; a supported, idiomatic program that compiles and gives a different result from what ECMAScript defines (Node is the oracle, except for host-dependent behaviour such as the maximum call stack depth) is a bug. Deliberately crafted spellings that evade the checks above (for example an indirect `eval` or an unusual prototype mutation) are not a design target; a divergence found there is recorded as a known issue.

### Type safety

The compiler relies on the program's TypeScript types being true: they decide how values are stored and which checks can be left out. Notation that lets a program claim a type nothing has established is therefore refused, with a diagnostic that says what to write instead.

- TypeUdon refuses explicit `any` in project source, including type aliases, type arguments and assertions. It also refuses annotations that resolve to `any`, such as `ReturnType<typeof JSON.parse>`. Use a concrete type when you know it. Otherwise declare the value as `unknown` and narrow it before use (for example, `if (typeof value === "number") { Debug.Log(value + 1); }`). For `Generator<number>`, the library defaults the final return type and the argument type of `next` to `any`. Those implicit defaults pass this check.
- Non-null assertions (`x!`) are refused everywhere. Keep the value in a variable and test it (`const item = items[i]; if (item !== undefined) { ... }`), give a fallback (`items[i] ?? 0`), or declare a type that says the value is always there. A `!` that provably holds would be acceptable in principle; it is not implemented because the proof is not worth its cost.
- Type assertions (`x as T`, `<T>x`) are accepted only when the type of `x` at that place already proves `T`: a wider type, `as const`, or a value an earlier test has narrowed. A literal or a JavaScript primitive asserted as an Udon number type (`5n as UdonInt`) is accepted too, and the compiler proves that the value fits or refuses. Everything else is refused, including `as unknown`, `as unknown as T` and a `number` asserted as an `enum`. Test the value instead (`!== null`, `typeof`, `instanceof`), or declare the type where the value is made.
- A written type predicate (`p is T`) is accepted only when TypeScript infers the same predicate from the body, for example a single `return` of a `typeof`, `instanceof`, `!== null` or discriminant test. A body that does not prove it is refused, and so are `this is T` and `asserts` signatures. Otherwise return a plain `boolean` and test the value where it is used.
- Sources are always checked with `strict` and `noUncheckedIndexedAccess`, whatever the project's `tsconfig.json` says: an element read is `T | undefined` until it is tested or given a fallback. This also refuses `counts[i]++` and a store through a row that may be absent; write `const count = counts[i]; if (count !== undefined) counts[i] = count + 1;`.
- `verbatimModuleSyntax` is supported: an import that does not say `import type` keeps its module, as in Node. `preserveValueImports` and `importsNotUsedAsValues`, which TypeScript removed, are refused.
- `@ts-ignore`, `@ts-expect-error` and `@ts-nocheck` are refused. Remove the directive and fix the TypeScript error rather than suppressing it.
- The compiler does not add an exception the author did not write. A run-time check that can throw is written in the source. This does not cover failures that depend on the input and cannot be ruled out, such as an integer division by zero.

- Unity (6000.0.67f1, Worlds SDK 3.11.0-beta.1) is authoritative for the Udon ABI and VM behaviour. Unity-layer externs are largely refused by design, and UdonSharp output is not a target. The compiler folds constants at compile time.
- Bit-exact agreement with the Udon VM or Unity is not a goal, and compile-time folding does not promise it either. Runtime-specific results are not guaranteed to agree. The target is that the compiler folds Unity math externs (`Vector3`, `Quaternion`, `Color`, `Mathf` and similar) from textbook mathematics and public documentation, accurate to within a few ulp rather than identical to Unity. Folding runs on the compiler's own fold VM; the Unity math externs it folds are the textbook rows of `Mathf`, the vectors, `Quaternion`, `Color` and `Bounds`; a member whose behaviour the documentation does not define stays a call. A folded result can differ from the runtime result in the last bits of a floating-point value; documented results, such as exact or discrete values, are not affected. Externs whose behaviour the documentation does not define are to stay calls.

## Library Usage

```ts
import { BatchCompiler } from "@ootr/typeudon";

const compiler = new BatchCompiler();
const result = compiler.transpile({
  sourceDir: "src",
  outputDir: "output/transpiler",
  optimize: true,
});
console.log(result.outputs);
```

By default the batch discovers all TypeScript implementation files. To compile only selected behaviours, pass a nonempty `entryFiles` list with exact paths relative to `sourceDir` (for example, `["world/Table.ts"]`). Every selected file must declare a behaviour; imports are still resolved normally. A successful batch replaces the previous generation for that source directory. Nothing is published if a source changed during the compile or another compile of the same directory published a different result meanwhile. Two source directories may share an output directory only if their program names differ.

The published compiler is the Rust compiler (`rust/`, shipped as a platform package binary) and accepts TypeScript source files.
No TypeScript runtime dependency is required.

## CLI Usage

```bash
typeudon -i src -o output/transpiler
```

Options:
- `-i`, `--input <dir>`: Input directory (repeatable)
- `-o`, `--output <dir>`: Output directory (default: `output/transpiler`). Each input is written to a subdirectory named after it; the choice is recorded in `.typeudon-inputs.json` there and kept by later runs.
- `-v`, `--verbose`: Verbose logging
- `--no-optimize`: Disable optional compiler optimization
- `--no-source-maps` omits the source map included by default in each `.tasm`.
- `--no-slice` turns off frame slicing for async code.
- `--slice-time-ms <ms>` sets the target slice duration (default 5 ms).
- `--slice-budget <n>` sets the instructions per slice. With `--slice-time-ms`, it sets the number of instructions between clock readings.
- `--slice-callees` also slices synchronous callees that contain loops.
- `--compiler-timeout-ms <ms>`: Timeout for the compiler
- `--compiler-binary <path>`: Override the packaged compiler
- `-h`, `--help`: Show help

By default, the wrapper slices async code across frames. A program it cannot slice is compiled without slicing and carries a `SLICING_UNAVAILABLE` warning; the other programs of the batch stay sliced. Setting a slicing option explicitly on the CLI or in `BatchCompiler.transpile` makes such a program an error instead. Use `slice: { timeMs: 5, clockInterval: 100, callees: true }` for timed slices, `slice: { budget: 1000 }` for instruction counts, or `slice: false` to disable slicing.

## TASM artifacts

TASM stands for typeudon-assembly, the format of the `.tasm` files the compiler writes (as UASM is Udon Assembly).

Compiler output uses `.tasm` (`tasm/v3`): a UTF-8 file that starts with a JSON header between two `---` lines, followed by the Udon assembly as it is. The header is a strict JSON object with `schemaVersion: "tasm/v3"` and a typed scalar `heap` initializer list, written one entry per line, plus the optional `behaviour`, `children`, `owner` and `choices` members described below. The first line is exactly `---`, and the header ends at the next line that is exactly `---`; the nonempty assembly follows it, optionally followed by the source map and embedded program sections. Each root is one artifact: its `@SubBehaviour` dependencies (including constructor variants and nested children) are embedded after `--- program <name>` lines, each with its own v3 header containing `"subBehaviour": true`, assembly and optional source map. The importer creates child program sub-assets in the root asset. The importer needs no companion file, and the file carries no compiler version or timestamp, so the same input gives the same bytes. The only paths in it are project-relative ones: the source-map section the CLI and wrapper add by default (`--no-source-maps` leaves it out), and the entry path in the `__typeudon_type_id` and `owner.typeId` values, which also carry the package name. Integer payloads use decimal strings; Single/Double payloads use exact IEEE bit hex strings; strings are ordinary JSON strings. The importer accepts only fixed scalar types and validates symbols and heap types before applying values. It reads no other format: v1/v2 artifacts, raw assembly and an unknown or duplicate header member are rejected.

A `@SerializeField` with a finite string-literal union (private or protected) exports its symbol like any serialized field, so the Inspector shows an ordinary text box and other behaviours can read it by name. The compiler lists the literals in the `.tasm` header (`choices`), and the importer's build and play-mode validation stops when a stored value is not one of them. It remains a string at run time and needs a constant default from that union. A `@SerializeField` or `@UdonSynced` field cannot otherwise be typed as a literal, a union of literals (a nullable string union included) or an enum: its exported variable can be set to any value of the storage type, so declare `number`, `string` (`string | null` with `@SerializeField`) or `boolean` and check the value in code. A redeclaration of such a field in a subclass keeps its type.

A choice may contain an unpaired UTF-16 surrogate: choices are kept as UTF-16 code units from the checker through the Inspector, the saved scene or prefab and the build validation. The default must be valid text; a default with an unpaired surrogate is rejected until string literals of that kind have a heap representation.

For this representation, the header member `choices` is a list with one entry per such field, each an object with exactly `field` and `values`. The compiler writes every string as ASCII with `\uXXXX` escapes for all other characters, so an unpaired surrogate keeps its code unit; the importer reads these strings with its own reader because Newtonsoft.Json replaces an unpaired surrogate escape with U+FFFD. `field` names an exported `SystemString` heap symbol whose initializer is one of the values. The importer validates the metadata and heap relationship (including that the symbol is exported), and the build validator checks each instance's stored value against the values. The assembly carries no trace of the metadata.

A behaviour class that names `@UdonBehaviour({ syncMode: "None" | "Continuous" | "Manual" })` declares the sync mode of its component, which the program cannot set itself. The compiler carries it in the header member `behaviour`, an object of `syncMode`, `namespace` and `specializes` (the class a constructor-argument sub-behaviour program is a variant of, written by the batch compiler so the importer writes no stub for it), each optional; a sub-behaviour that holds its owner (`@Owner private readonly hub!: Hub | null;`) names that exported variable in the header member `owner`, which the importer fills with the owner's behaviour. Naming no mode (`@UdonBehaviour()` or `{}`) leaves the component as set in Unity, as UdonSharp's `Any` does, and naming nothing omits the member. `@UdonBehaviour({ namespace: "My.World" })` puts the U# stub the importer generates for the program into that C# namespace (dot-separated ASCII identifiers, no keywords, at most 100 characters); the stub file is then `ns.My.World/<Class>.cs` in the generated folder (UdonSharp needs the file named like the class, so the namespace is carried by the folder). The batch compiler names such an output `<Class>.<Namespace>.tasm`, so one class name can exist in two namespaces, and the importer takes the class name from the part of the file name before the first dot. The build validator, which also runs when entering play mode, refuses a component whose `SyncMethod` differs, so a wrong mode never reaches a world. The importer rejects an unknown field, an empty object, a namespace that is not dot-separated ASCII identifiers, a mode other than those three, or `None` together with a `.sync` directive.

The `unity/` package (`jp.ootr.tasm`) targets Unity 6 (6000.0) and depends on the VRChat Worlds SDK `^3.11.0-beta.1` (`com.vrchat.base`, `com.vrchat.worlds`), which is a prerelease SDK at the time of writing. It was verified on Unity 6000.0.67f1 with SDK 3.11.0-beta.1. Its TASM importer assembles the code, applies heap initializers and serializes the program in the imported asset. Raw-assembly and v1 `.tasm` files are not supported, and malformed headers are rejected.

The compiler CLI that the wrapper drives is `typeudon-rust-spike --batch <out-dir> --batch-receipt-v2 [--optimize true|false] [--jobs <n>] [--source-maps] [--sources-from <list>] <input.ts>...`. `--jobs` compiles that many sources at once (default: the available cores, at most 8); the output does not depend on it. It writes `<ClassName>[.<namespace>].tasm` for each source whose file declares its behaviour class and prints a `typeudon-batch/v2` manifest: `outputs` (`source`, `className`, `tasmPath`, `tasmSha256`, `abiCalls` (an array for editor preflight checks), optional `namespace` and `warnings`, an array of `{code, message}` that is empty when there is nothing to report and is required: the wrapper rejects an output without it; and `specializes` on a program the compiler derived from another program of the batch, whose `className` is then its own name and `source` the file that holds the class), `skipped` (original entries without a separate emitted program) and `failures` (`source`, `error`, and when known `stage`, `code`, `sourcePath`, `location`). The v2 `receipt` owns complete accounting of the ordered submitted entries, aliases, helpers, bundled/specialized programs, authorized derived requests and committed artifacts. Current consumers must verify that receipt and actual artifact bytes before publishing or treating a generation as complete; a progress record does not supply missing coverage. Without `--batch-receipt-v2` the raw CLI still emits the historical v1 manifest, which is artifact/diagnostic evidence only, not complete current coverage. Raw UASM remains an internal diagnostic representation.

`--source-maps` (and `--source-map` for a single file) adds a source map section after `.code_end`, which lists the TypeScript place of the address of each `EXTERN`:

```text
--- sourceMap
source 0 src/Door.ts
8 0:10:5
32 0:11:5
```

Each `source <index> <path>` line names a file by its path from the project root (the nearest directory with a `tsconfig.json`; `%`, line breaks and bytes that are not UTF-8 are written `%XX`), and each `<address> <source>:<line>:<column>` line gives a 1-based line and UTF-16 column. The importer refuses a malformed section and does not assemble it. A program linked from several files names each file it maps, and a member a class inherits from a class of another file is placed in the base class's file. When a later compiler stage reprinted the program, each `EXTERN` is placed by aligning the tokens of the reprinted text with the linked text, and one that falls in text a stage generated, or in a run of fewer than four aligned tokens, has no place; for a site inside a line the linker reprinted, the place is that of the last construct the printer placed on the line before it. Without the flag the `.tasm` is unchanged. The `typeudon` CLI and `BatchCompiler` ask for the section; pass `--no-source-maps` (or `sourceMaps: false`) to leave it out.

### Math functions

`Math.sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `cosh`, `tanh`, `exp`, `log` and `log10` compile to the `System.Math` externs of Udon; ECMAScript leaves their digits to the implementation, so the last bits can differ from Node (a few ulp). `Math.cbrt`, `log2`, `expm1`, `log1p`, `asinh`, `acosh` and `atanh` have no Udon extern; they compile to textbook compositions of the ones above, within a few ulp. A compiled `.tasm` has no room for third-party notices, so the compiler's output contains no third-party code.

## Setting up Unity

You ship and use only the compiled `.tasm` files; the Unity side never compiles TypeScript.

1. Install the VRChat Worlds SDK `3.11.0-beta.1` or newer (Unity 6000.0) with ALCOM or the Creator Companion.
2. Install `jp.ootr.tasm` ("TASM Importer"): add the listing `https://o-tr.github.io/vpm/vpm.json` to ALCOM or the Creator Companion, or download `release.zip` of a `vpm-v<version>` release and use "Add package from zip" in ALCOM. To use a checkout instead, select "Install package from disk" in Unity Package Manager and choose `unity/package.json`.
3. Compile your TypeScript (`typeudon -i src -o output/transpiler`) and copy the `.tasm` files into `Assets` (or a package of your project).
4. Put the program on an object in one of two ways:
   - Add an `UdonBehaviour` component, and choose the `.tasm` asset as its program source. Serialized fields are edited in the component's Inspector.
   - Or add the generated stub component (the class named like the `.tasm`, see below). The editor swaps its program for the compiled one after UdonSharp compiles the stub (see below), and the fields are edited on the stub component. Use this when UdonSharp code holds a typed reference to the behaviour.
5. If your UdonSharp code lives in its own assembly definition, add `jp.ootr.TASM.Generated` to that assembly definition's references: the generated stubs are in that assembly, which only the predefined assemblies reference automatically.

The importer reads exactly one schema (`tasm/v3`). On "Unknown TASM schema" the file came from a compiler of another version: compile again with the compiler version that matches the installed package. After a change of the SDK package version every `.tasm` is imported again by itself.

## Calling a TypeUdon behaviour from UdonSharp

The Unity importer (`unity/`) generates the U# side of every compiled behaviour. For each `.tasm` under `Assets` or `Packages` it writes a stub `UdonSharpBehaviour` with the TypeUdon class's own name into the project's own package `Packages/jp.ootr.tasm.generated`, together with an assembly definition and a U# assembly definition so Unity and UdonSharp compile it. Nothing is copied by hand: a stub whose program is gone is deleted on the next import. Commit that package: a script that names a stub does not compile without it, and a compile error stops Unity from loading the importer, so a fresh clone without the folder could never generate it. The importer reads a `.tasm` checked out with CRLF (git with `core.autocrlf`) as if it had LF; adding `*.tasm -text` to `.gitattributes` keeps the files byte for byte anyway. The program needs a named package (`name` in the nearest `package.json`): without one it has no type id, and no stub is written. The class name must be a C# identifier (`$Counter` is a valid TypeScript class but has no stub). A script of your own named like the class is never replaced: the importer reports it and writes nothing.

```ts
// Counter.ts (TypeUdon)
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class Counter extends TypeUdonBehaviour {
  Start(): void {}
  public add(by: number, label: string): number { return by + label.length; }
}
```

```csharp
// Any UdonSharp script
public Counter counter;   // the generated stub; its component runs Counter.tasm
void Interact() { double sum = counter.add(2.0, "ab"); }
```

The stub has the same typed methods as the TypeUdon class: exported public instance methods whose parameters and result are `number` (`double`), `boolean`, `string` and the `UdonInt`-family scalars (`int`, `uint`, `long`, `ulong`, `byte`, `float`), and `GameObject`, `Transform` and `VRCPlayerApi` parameters or results. `bool[]`, `string[]` and `int[]` (from `UdonInt`) parameters are carried as arrays without holes: the program reads every position as an element. A `number[]` parameter is not carried, because programs share such an array in a form that U# cannot build; take `UdonInt[]` instead, or `number[][]` in a method that only reads it (a method that keeps or changes an array of arrays is left out). A `double[]` result is carried. Arrays of `GameObject`, `Transform` and `VRCPlayerApi`, with elements that may be null or not, are taken as `GameObject[]`, `Transform[]` and `VRCPlayerApi[]`; C# has one type for both, so do not pass null in an array whose TypeScript elements are never null. A result of such a type is an `object[]`: cast each element (`(Transform)found[0]`), not the array. The program works on a copy of an array argument, so a method that keeps or changes the array does not change the caller's. An array result is returned as the array's positions, and a position that holds no element reads as the default of the element type. A method the stub cannot carry (nullable, optional or record parameters, arrays of other types, other Unity types) is left out, listed by name in a `// Not generated:` comment, and named in the Console when the stub is written (a warning for a program in `Assets`, a plain message for one in a package); to call it from UdonSharp, add a method to the TypeUdon class that takes plain parameters and calls the other. Unity event handlers are not exported and never appear. A method named like a C# keyword is respelled (`@default`). The stub declares no fields: a field of the stub would be written by UdonSharp with its C# default (`0`, `null`) over the program's initial value and the Inspector value. To read a program field from UdonSharp, export a method of the TypeUdon class that returns it. Jagged arrays (`T[][]` and deeper) of `double`, `bool`, `string` and `int` elements are carried as UdonSharp types them, `double[][]` and so on: an `object[]` whose elements are the inner arrays, each an ordinary typed array that may be empty. The program receives and returns copies of the inner arrays, so a stub caller that changes an inner array after the call does not change the program's, and a method that returns a jagged array is left out unless every return writes out all inner arrays as literals, since a copy would drop the sharing of rows. TypeScript has no multi-dimensional array type, and a `T[,]` is not modelled, so the stub never declares one; use `T[][]`.

U# code references the stub like any other behaviour, and UdonSharp compiles the call into its usual `SetProgramVariable`/`SendCustomEvent`/`GetProgramVariable` on the target, whose variable names equal the program's exports; the generator adds hidden `typeudon_gap_<n>` methods so UdonSharp's counters match. The Unity editor script `TASMStubSwap` stores `Counter.tasm`'s program over the stub's program after UdonSharp compiles it (it polls for 90 seconds after an import) and before each build, once the stub has a UdonSharp program asset (the importer creates `Packages/jp.ootr.tasm.generated/Counter.asset`, or `ns.<Namespace>/Counter.asset` for a stub in a namespace, beside the stub, with a stable guid, unless the project already has a program asset for that stub; it is removed with the stub); until it has run, a call into the stub logs an error and answers the zero value. Assigning a `Counter` field takes the stub component's object, not a TASM-only object. The swap carries over the type id UdonSharp gave the stub class, so U# `GetComponent<Counter>()`, `GetComponentInChildren<Counter>()`, `GetComponentInParent<Counter>()`, `GetComponents<Counter>()` and `GetComponent<UdonSharpBehaviour>()` find the component in a built world.

Setting fields in the Inspector has limits. UdonSharp's inspector of a component placed through the stub shows no serialized field, so the importer draws the program's fields of such a component under the object's header (numbers, booleans, strings, vectors, colors and Unity object references; other types are not shown), with a Reset button that returns a field to the program's initial value. In a scene, the built world uses the values set there (checked for a number field; prefab assets and prefab instances of stubs were not checked), and a build is refused when the value of a component in a scene is of another type than the program now declares. A plain `UdonBehaviour` running the `.tasm` lists them. Opening its object in the Inspector first stores each listed variable that has no stored value with the program's initial value (when the program source of a shown component changes and every newly stored value is `0`, `false` or `null`, those are replaced too); like any serialized value, it then stays when the initializer in the source changes. A component that an earlier importer version let the Inspector fill with `0`, `false` or `null` keeps those values until they are set again. A build is also refused when a prefab asset stores an internal `__` variable from an older version of its program; selecting the object that holds the component (for a child, inside the prefab) in the Inspector updates it. A build is refused when such a plain `UdonBehaviour` stores a non-null value of another type than the program now declares for the field.

The untyped contract the stub is built on, for code that does not use it: a method without parameters is raised by its own name (`SendCustomEvent("touch")`); a method with parameters is raised by `__<n>_<name>` and takes its arguments through `SetProgramVariable("__<n>_<param>__param", value)` (the value's C# type must be exactly the variable's type: `double` for `number`, `int` for `UdonInt`), and its result is `GetProgramVariable("__<n>_<exported name>__ret")`. The numbers are counters per name that advance with every method and parameter of the class (`__0_add` can take `__1_x__param`), so they are not derivable from the public methods alone: read the exact names from the `__typeudon_type_id` variable of the compiled behaviour, which lists `label(parameter:kind,...)->result:kind;` for every exported method, or from the generated stub. A value thrown by the TypeUdon method cannot cross into UdonSharp. Completion state is in `__typeudon_completion_kind` (`0` normal), `__typeudon_error_name`, `__typeudon_error_message` and `__typeudon_exception_packet`.

An exception escaping an SDK event (for example, `Start` or `Update`) is reported once with `Debug.LogError`, including the behaviour, event and thrown value. It still leaves the completion packet available and does not disable the behaviour. Exported custom events remain completion-packet transport boundaries: their caller may catch the exception, so they do not report it themselves. The diagnostic uses host number formatting and a placeholder for values that cannot be safely rendered.

## Stubs Usage

The stubs follow public .NET and Unity documentation, with explicitly noted compatibility limits. For example, `Mathf.Abs(Int32.MinValue)` always throws `OverflowException` in the stub; this is a stub contract, not a guarantee about every Unity runtime.

Import each stub from its own module, as below: the compiler refuses the `@ootr/typeudon/stubs` barrel.

```ts
import { UdonTypeConverters } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
```

## Project Structure

```
rust/                   # Rust compiler (CLI, frontend, typed HIR, backend)
src/
├── transpiler/         # compiler wrapper and batch file discovery
├── stubs/              # UdonSharp-compatible TypeScript stubs
└── cli/                # Node CLI invoking the compiler wrapper
unity/                  # Production TASM importer
```

## Building the platform packages

`pnpm build:package` (or `node scripts/build-rust-tools.mjs <target>`) builds the Rust compiler into `packages/<target>/dist/bin`. Linux targets and any target other than the host's are built with `cargo zigbuild` (install `cargo-zigbuild` and `ziglang`, e.g. `uv tool install cargo-zigbuild --with ziglang`, and put `zig` on `PATH`); Linux binaries are linked against a glibc 2.17 floor.

## Behaviours and batch compilation

### Declaring behaviours

A behaviour is compiled only from an explicit declaration:

```ts
// ScoreBoard.ts — the file is named after the class
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class ScoreBoard extends TypeUdonBehaviour {
  Start(): void {}
}
```

- **A root behaviour requires all three.** The class carries `@UdonBehaviour()`, extends `TypeUdonBehaviour` (directly or through your own base classes), and has the same name as its file without `.ts`. The name match is case-sensitive.
- **No fallbacks.** A plain class is never picked as the behaviour. An undecorated concrete subclass of `TypeUdonBehaviour` can be a sub-behaviour; an undecorated abstract base is not a standalone program. Classes, functions and bases that a behaviour uses are still compiled into it.
- **One program per file.** A file yields at most one program. Its other declared behaviours are not compiled; move each into a file named after it.
- **The class is chosen by the file name.** `--method` compiles a single method.

### Batch compilation

- **Unknown types are fatal.** An unrecognised TypeScript type name is a diagnostic, not a fallback to `object`; the wrapper raises it as a `CompilerError`.
- **Batch source discovery.** A batch collects every `.ts` file under the source directory, skipping directories named `cli`, `stubs`, `test`, `tests`, `__tests__` or `node_modules` at any depth. Pass `excludeDirs` to replace that list (`[]` includes them all). Symbolic links to `.ts` files or directories found inside the tree are not followed and fail the batch rather than being omitted silently; the source directory you pass may itself be a link, since nothing under it is omitted.
- **Batch errors propagate.** Inputs that cannot be identified as helpers (including unreadable or syntactically invalid files) take the normal compilation path. Errors in a program or its dependencies are reported as failures.

### Compiler wrapper

The package drives the Rust compiler (`typeudon-rust-spike --batch`). For callers:

- `./compiler` exports `BatchCompiler`, `runCompiler` and `CompilerError`; CLI flags are `--compiler-binary` and `--compiler-timeout-ms`.
- Failures arrive as `CompilerError.diagnostics` (`source`, `message`, `stage`, `code`, `sourcePath`, `location`); `code` is set only when the compiler can classify the failure with certainty.
- A file's program is its class named after the file (case-sensitive) that carries `@UdonBehaviour()` and extends `TypeUdonBehaviour`. An undecorated concrete subclass of the same host base produces an embedded sub-behaviour program only when held through a `@SubBehaviour` field. Files proven to be helpers are skipped before independent linking, type checking and lowering; helpers imported by programs are still checked as dependencies. Two sources whose programs share a name, or differ only in case, are both reported as failures.
- `compilerOptions` (`paths`, `pathsBasePath`) is rejected with a `TypeError`: module paths come from the `tsconfig.json` nearest each entry file, and the Udon stubs are built in. Ambient `.d.ts` files are not entry files and are used only when imported or referenced.
- Each output’s `warnings` can include backend-divergence warnings, `SLICING_UNAVAILABLE` for a program compiled without slicing, and `optimizer/not-applied` for a program compiled without optimization because the optimized program was refused. Per-run method selection is available only through the Rust CLI’s `--method`.

## References

- https://github.com/vrchat-community/creator-docs
- https://github.com/vrchat-community/UdonSharp

## Contributing

Before submitting changes, read [CONTRIBUTING.md](CONTRIBUTING.md), including the [DCO](DCO) and [CLA](CLA.md) requirements.

## License

The Rust compiler is licensed under [GPL-3.0-or-later](rust/LICENSE) with [additional permissions](rust/LICENSE-EXCEPTION). The Node.js wrapper, TypeScript stubs and Unity importer remain [MPL-2.0](LICENSE). See [NOTICE](NOTICE) for third-party terms and [rust/README.md](rust/README.md) for obtaining the compiler's Corresponding Source.

**Compiled output.** A compiled `.tasm` contains code that the compiler generates or inserts from its own sources (number, BigInt, string and Math function helpers, the regular-expression automaton and the like). An output exception lets you use and distribute that code, in compiled output and anything derived from it, under terms of your choice, with no source offer, license notice or attribution required for it. The terms of your own source code and of any third-party code you compile stay as they are. The compiler permission is in [rust/LICENSE-EXCEPTION](rust/LICENSE-EXCEPTION); [NOTICE](NOTICE) also describes the separate MPL permission for the files the importer generates into your Unity project (the generated stub package and program assets), which you may commit and distribute under terms of your choice, except that the `NOTICE.txt` and any layout adapted from UdonSharp stay under UdonSharp's MIT licence and its notice travels with them. It does not change the license of the compiler, the importer or the stubs themselves.
