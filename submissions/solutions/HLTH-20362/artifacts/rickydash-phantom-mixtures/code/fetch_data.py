#!/usr/bin/env python3
"""Download the original public CC0 archive; preserve and verify exact bytes."""

import argparse, hashlib, json, urllib.request, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
p = argparse.ArgumentParser()
p.add_argument("--cache-dir", type=Path, required=True)
args = p.parse_args()
manifest = json.loads((ROOT / "data/source_manifest.json").read_text())
args.cache_dir.mkdir(parents=True, exist_ok=True)
archive = args.cache_dir / manifest["archive_file"]
if not archive.exists():
    temporary = archive.with_suffix(".zip.partial")
    with (
        urllib.request.urlopen(manifest["url"], timeout=60) as response,
        temporary.open("wb") as destination,
    ):
        while block := response.read(4 * 1024 * 1024):
            destination.write(block)
    temporary.replace(archive)
raw = archive.read_bytes()
assert len(raw) == manifest["archive_bytes"], "Archive length differs"
assert hashlib.md5(raw).hexdigest() == manifest["archive_md5"], (
    "Published archive MD5 differs"
)
assert hashlib.sha256(raw).hexdigest() == manifest["archive_sha256"], (
    "Recorded archive SHA256 differs"
)
with zipfile.ZipFile(archive) as z:
    # Extract only the source data and documentation; ignore macOS resource files.
    members = [
        n
        for n in z.namelist()
        if n.startswith("PDFF_Phantom_Data/") and not n.endswith(".DS_Store")
    ]
    for member in members:
        target = (args.cache_dir / member).resolve()
        assert target.is_relative_to(args.cache_dir.resolve()), "Unsafe archive path"
    z.extractall(args.cache_dir, members=members)
print(args.cache_dir / "PDFF_Phantom_Data/datasets")
