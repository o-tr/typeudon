# Changelog

## 0.1.0

The first release has the source of the Rust compiler, the Node wrapper
(`@ootr/typeudon`, `typeudon` CLI) and the UdonSharp-compatible TypeScript stubs.
The Unity TASM importer is released separately as a VPM package
under `vpm-v<version>` tags, with its own [changelog](unity/CHANGELOG.md).

### Compiler

- TypeScript is type-checked, normalized, lowered to a typed IR and emitted as
  self-contained Udon Assembly (`.tasm`, `tasm/v3`). Node and external
  CLIs are not needed at run time.
- Standard TypeScript/JavaScript code follows ECMAScript semantics, with Node as the
  reference oracle; code written against the Udon/.NET stubs follows the .NET/Unity
  behaviour.
- Where conforming behaviour cannot be guaranteed the compiler refuses the program
  with a diagnostic instead of emitting non-conforming Udon Assembly. See
  [Supported scope and known refusals](README.md#supported-scope-and-known-refusals).
- A behaviour needs `@UdonBehaviour()`, `extends TypeUdonBehaviour` and a file named
  after the class. Unknown types are errors. See the README sections on declaring
  behaviours and batch compilation.

### Unity and VRChat

- Targets Unity 6000.0.67f1 with the VRChat Worlds SDK 3.11.0-beta.1. The stubs
  and extern catalog use the Unity 6 names (`Rigidbody.linearVelocity`,
  `linearDamping`, `angularDamping`), so Unity 2022 /
  SDK 3.10.x are not supported.
