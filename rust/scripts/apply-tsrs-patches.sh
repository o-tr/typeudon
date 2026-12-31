#!/usr/bin/env bash
# Materializes the patched tsrs checkout that `[patch]` in rust/Cargo.toml points at:
# the pinned upstream revision plus every patch in rust/patches/tsrs, applied in name order.
# Idempotent; rerun it after changing the pin or a patch. See rust/patches/tsrs/README.md.
set -euo pipefail
cd "$(dirname "$0")/.."

rev=$(sed -n 's|^tsrs_core = .*rev = "\([0-9a-f]\{40\}\)".*|\1|p' Cargo.toml)
[ -n "$rev" ] || { echo "cannot read the tsrs rev from Cargo.toml" >&2; exit 1; }
dest=../.vendor/tsrs
stamp="$rev $(cat patches/tsrs/*.patch | sha256sum | cut -d' ' -f1)"
# Why a copy of the patches: frontend-check's build script compares it with patches/tsrs and stops
# the build of a stale checkout, without a hashing dependency.
if [ "$(cat "$dest/.typeudon-stamp" 2>/dev/null || true)" = "$stamp" ]; then
  # Why compared first: rewriting it unchanged would make Cargo rebuild the crate and its users.
  cat patches/tsrs/*.patch | cmp -s - "$dest/.typeudon-patches" ||
    cat patches/tsrs/*.patch > "$dest/.typeudon-patches"
  exit 0
fi

# Why unset: `git bisect run` and hooks export these, and `git -C "$dest"` would then act on the
# caller's repository instead.
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
rm -rf "$dest"
mkdir -p "$dest"
git -C "$dest" init -q
git -C "$dest" fetch -q --depth 1 https://github.com/oxc-project/tsrs "$rev"
git -C "$dest" checkout -q FETCH_HEAD
for p in patches/tsrs/*.patch; do
  git -C "$dest" apply "$PWD/$p"
done
rm -rf "$dest/.git"
cat patches/tsrs/*.patch > "$dest/.typeudon-patches"
echo "$stamp" > "$dest/.typeudon-stamp"
