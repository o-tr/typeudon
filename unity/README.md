# TASM Importer

Imports `.tasm` files as Udon programs in a VRChat world project. A `.tasm` file is a compiled Udon program in one
file. This package only reads such files: you need no compiler and no other tool to use it.

You normally get this package as a dependency of a world asset that ships `.tasm` files.

[日本語](README.ja.md)

## Requirements

- Unity 6000.0 (tested on 6000.0.67f1)
- VRChat Worlds SDK 3.11.0-beta.1 or newer (3.x; tested with beta.1 and beta.3). Unity 2022.3 with SDK 3.10.x is not supported.

As of December 2026 SDK 3.11 is an open beta, so ALCOM and the Creator Companion offer it only when pre-release packages
are shown. Moving an existing project to Unity 6 cannot be undone: make a backup first.

## Installation

Add the listing <https://o-tr.github.io/vpm/vpm.json> to ALCOM or the VRChat Creator Companion, then add "TASM Importer"
to your project. The SDK packages it needs are installed with it.

## Usage

1. Put the `.tasm` file anywhere under `Assets`, or in a package.
2. Add an `UdonBehaviour` component to an object and choose the `.tasm` file as its program source.
3. Edit the program's fields in the Inspector.

To call the program from UdonSharp, use the class named like the file (`Door.My.World.tasm` is
`My.World.Door`): the importer writes a stub for it into
`Packages/jp.ootr.tasm.generated`. Commit that folder with your project, because a script that names a stub does not
compile without it. If your UdonSharp code has its own assembly definition, add `jp.ootr.TASM.Generated` to its
references.

### Shipping `.tasm` files in your own package

- Depend on `jp.ootr.tasm` in `vpmDependencies`.
- The simplest form is a prefab whose `UdonBehaviour` has the `.tasm` file as its program source. Ship the `.tasm` file,
  its `.meta` file and the prefab; no stub is needed.
- If U# code in your package names the class of a program, ship the stub as well, because the first compile after
  installation runs before the importer does. Copy `Door.cs` from `Packages/jp.ootr.tasm.generated` of a project that
  generated it, and put it next to `Door.tasm`, in a folder with an assembly definition and a U# assembly definition.
  Create an UdonSharp program asset for that `Door.cs` in your package, and use it in your prefabs: the importer creates
  none for a stub that you ship. This is not available for programs in a namespace.

## Problems

- "Unknown TASM schema": the file was made for another version of this package. Update both.
- An imported file shows an error in its Inspector: the file is damaged or needs a newer SDK.

## License

[Mozilla Public License 2.0](LICENSE). [NOTICE](NOTICE) has the credits for UdonSharp (MIT) and the permission to use
the files that the importer generates under terms of your choice.

This is an independent project. It is not affiliated with or endorsed by VRChat Inc. or Unity Technologies.
