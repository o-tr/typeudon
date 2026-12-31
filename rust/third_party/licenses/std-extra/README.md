# License texts of standard-library crates the toolchain notice omits

The notice that ships with the pinned toolchain (`COPYRIGHT-library.html`) does not list `addr2line`, `adler2`, `miniz_oxide`, `object` and
`compiler_builtins`, although the standard library of that release depends on them (its `library/Cargo.lock`
names addr2line 0.27.1, adler2 2.0.1, miniz_oxide 0.9.1, object 0.39.1 and compiler_builtins 0.1.160). The texts here are the license files in each
crate's own published package on crates.io, at those versions. `scripts/rust-dependency-licenses.mjs` lists them with
the crates the notice names.
