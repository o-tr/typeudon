//! Stops the build when `.vendor/tsrs` does not carry the patches of `rust/patches/tsrs`. Why not
//! let it build: the compiler then fails tests (RegExp typing among them) for no visible reason.

use std::{env, fs, path::PathBuf};

fn main() {
    let rust = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../..");
    let patches = rust.join("patches/tsrs");
    let applied = rust.join("../.vendor/tsrs/.typeudon-patches");
    println!("cargo:rerun-if-changed={}", patches.display());
    println!("cargo:rerun-if-changed={}", applied.display());
    let mut files: Vec<PathBuf> = fs::read_dir(&patches)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "patch")
        })
        .collect();
    files.sort();
    let expected: Vec<u8> = files
        .iter()
        .flat_map(|path| fs::read(path).unwrap())
        .collect();
    assert!(
        fs::read(&applied).is_ok_and(|actual| actual == expected),
        "\n\n.vendor/tsrs is missing patches of rust/patches/tsrs: run rust/scripts/apply-tsrs-patches.sh\n"
    );
}
