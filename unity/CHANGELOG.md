# Changelog

## 0.1.1

- The generated U# class now has the methods that take or return arrays of `Transform`, `GameObject` or
  `VRCPlayerApi`. 0.1.0 left them out. A result is an `object[]`; cast its elements, not the array.
- It also has the methods that keep, change or pass on an array argument (not an array of arrays). The program works on
  a copy of the array.
- When a generated class is written or changes, the Console names the methods that it leaves out: as a warning for
  programs in `Assets`, as a plain message for programs in packages.
- The field values of a component that you placed through a generated U# class are kept in Play Mode. 0.1.0 started
  such a program with its initial values in Play Mode; an uploaded world was not affected.
- If your package ships a generated class that 0.1.0 left such a method out of, the importer reports that the class
  does not match its program. Replace it with the class that 0.1.1 generates.

## 0.1.0

First release.

- Imports `.tasm` files (`tasm/v3`) under `Assets` and `Packages` as Udon programs.
- Generates a U# stub for each program, so UdonSharp code can call it with typed methods.
- Shows the serialized fields of a program in the Inspector, and checks the stored values and the sync mode
  before a build and before Play Mode.
- Targets Unity 6000.0 with the VRChat Worlds SDK 3.11.0-beta.1 or newer.
