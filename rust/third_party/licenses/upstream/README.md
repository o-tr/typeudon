# Upstream license texts for crates that publish none in their package

`scripts/rust-dependency-licenses.mjs` takes a crate's license files from its own package. These
crates publish none there, so the text is the one in the upstream repository named by the crate's
`repository` field (the file name is `<owner>-<repository>-LICENSE.txt`), read at the git revision recorded in the
crate's `.cargo_vcs_info.json` (the commit the published package was built from):

| File | Repository revision |
| --- | --- |
| `Nugine-simd-LICENSE.txt` | `d74c030d9dc4f3cae02146d1f497ff62726ef09a` |
| `oxc-project-oxc-browserslist-LICENSE.txt` | `a9b49a18042671c91811dc1074e01b9c08331327` |
| `oxc-project-oxc-index-vec-LICENSE.txt` | `8e09fe324eb6df02f56e4eacdfac958930300380` |

The generator fails when a linked crate has neither.

`escape-simd` 0.1.1 and `json-escape-simd` 3.1.3 ship their own `LICENSE`, `LICENSE-APACHE` and
`NOTICE` at [d61523a2a4f62e83e6e52632dd2cdfce58e3f6b9](https://github.com/napi-rs/escape-simd/tree/d61523a2a4f62e83e6e52632dd2cdfce58e3f6b9).
The generator takes all three from the crate archives pinned by `rust/Cargo.lock`.
