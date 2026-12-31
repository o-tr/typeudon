#!/usr/bin/env python3
"""Generate and verify the attribution of the exact bundled TypeScript libraries.

Generate using the MDN source archive at the recorded snapshot. A check needs
only Cargo metadata and the retained index; it never contacts the MDN website.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile
from urllib.parse import unquote, urlparse

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "rust/third_party/licenses/mdn-attribution.txt"
SNAPSHOT = "bf3ae29c839071db41d54ba917e01b5571a809fc"
URL_RE = re.compile(r"https://developer\.mozilla\.org/[^\s)>\]}\"']+")


def libraries():
    metadata = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version", "1"],
        cwd=ROOT / "rust",
    ))
    vfs, = [p for p in metadata["packages"] if p["name"] == "tsrs_vfs"]
    crate = Path(vfs["manifest_path"]).parent
    if vfs["source"] is None:
        checkout = ROOT / ".vendor/tsrs"
        if crate != checkout / "crates/tsrs_vfs":
            raise ValueError(f"unexpected local tsrs_vfs path: {crate}")
        # Cargo drops the git source for path patches. The bootstrap records the
        # checked-out revision alongside the patch digest.
        revision = (checkout / ".typeudon-stamp").read_text().split()[0]
    else:
        revision = vfs["source"].rsplit("#", 1)[1]
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("invalid tsrs revision")
    return revision, crate / "libs"


def read_libraries(lib):
    digest = hashlib.sha256()
    urls = set()
    for file in sorted(lib.glob("*.d.ts")):
        data = file.read_bytes()
        digest.update(file.name.encode() + b"\0" + data + b"\0")
        urls.update(URL_RE.findall(data.decode("utf-8")))
    if not urls:
        raise ValueError("no MDN references in the bundled declarations")
    return digest.hexdigest(), sorted(urls)


def key(url):
    path = unquote(urlparse(url).path).lower().rstrip("/")
    return re.sub(r"^/(?:[a-z]{2}(?:-[a-z]{2})?/)?docs/", "", path)


def titles(archive, urls):
    wanted = {key(u) for u in urls}
    titles = {}
    redirects = {}
    with tarfile.open(archive, "r:gz") as tar:
        for entry in tar:
            rel = entry.name.split("/", 1)[-1]
            if rel == "files/en-us/_redirects.txt":
                text = tar.extractfile(entry).read().decode()
                for line in text.splitlines():
                    if line.startswith("#") or "\t" not in line:
                        continue
                    a, b, *_ = line.split("\t")
                    redirects[key(a)] = key(b)
            elif rel.startswith("files/en-us/") and rel.endswith("/index.md"):
                k = rel.removeprefix("files/en-us/").removesuffix("/index.md").lower()
                text = tar.extractfile(entry).read().decode()
                match = re.search(r"^title:\s*(.+)$", text, re.M)
                if match:
                    title = match[1].strip()
                    if title.startswith('"') and title.endswith('"'):
                        try:
                            title = json.loads(title)
                        except ValueError:
                            title = title[1:-1]
                    elif title.startswith("'") and title.endswith("'"):
                        title = title[1:-1].replace("''", "'")
                    titles[k] = title.replace("\t", " ")
    result = {}
    for k in wanted:
        path = k
        seen = set()
        while path not in titles and path in redirects and path not in seen:
            seen.add(path)
            path = redirects[path]
        if path not in titles:
            raise ValueError(f"unresolved MDN source: {k}")
        result[k] = titles[path]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--mdn-archive", type=Path)
    args = parser.parse_args()
    revision, lib = libraries()
    fingerprint, urls = read_libraries(lib)
    header = [
        "# Attribution for MDN-derived prose in the embedded TypeScript libraries.",
        "# Mozilla Contributors. CC BY-SA 4.0 selected under MDN's 2.5-or-later grant.",
        "# https://creativecommons.org/licenses/by-sa/4.0/",
        "# Upstream extracts summaries and formats them as declaration comments.",
        "# TypeUdon embeds the declaration files as received.",
        "# Page titles resolved against the nearby historical MDN content snapshot;",
        "# this is not a claim that it is the exact generator input revision.",
        f"# MDN content snapshot: {SNAPSHOT}",
        f"# tsrs revision: {revision}",
        f"# Bundled declarations SHA-256: {fingerprint}",
        "# Each row: original source URL, title, attribution (tab separated).",
    ]
    if args.check:
        lines = OUTPUT.read_text().splitlines()
        if lines[:len(header)] != header:
            raise ValueError("MDN attribution revision or declaration fingerprint is stale")
        rows = [line.split("\t") for line in lines[len(header):]]
        if any(len(row) != 3 or not row[1] or row[2] != "Mozilla Contributors" for row in rows):
            raise ValueError("invalid attribution row")
        if [row[0] for row in rows] != urls:
            raise ValueError("MDN attribution references do not match the bundled libraries")
    else:
        resolved = titles(args.mdn_archive, urls)
        rows = [f"{url}\t{resolved[key(url)]}\tMozilla Contributors" for url in urls]
        OUTPUT.write_text("\n".join(header + rows) + "\n")
    print(f"MDN attribution: {len(urls)} original reference URLs, tsrs {revision}")


if __name__ == "__main__":
    main()
