#!/usr/bin/env python3
"""Fetch only the original normalized dataset, not streaming data or videos."""

import argparse, hashlib, json, urllib.request
from pathlib import Path

URL = "https://ndownloader.figshare.com/files/28998063"
EXPECTED_BYTES = 1532987696
EXPECTED_MD5 = "e62fb9cd3aa8dba5b81a5c9f59e5c910"
p = argparse.ArgumentParser()
p.add_argument("--output", type=Path, required=True)
a = p.parse_args()
a.output.parent.mkdir(parents=True, exist_ok=True)
if not a.output.exists():
    temporary = a.output.with_suffix(a.output.suffix + ".partial")
    n = 0
    md5 = hashlib.md5()
    with (
        urllib.request.urlopen(URL, timeout=60) as response,
        temporary.open("wb") as destination,
    ):
        assert response.status == 200
        while block := response.read(4 * 1024 * 1024):
            destination.write(block)
            md5.update(block)
            n += len(block)
    assert n == EXPECTED_BYTES and md5.hexdigest() == EXPECTED_MD5, (
        "Source checksum/length differs"
    )
    temporary.replace(a.output)
md5 = hashlib.md5()
sha = hashlib.sha256()
with a.output.open("rb") as stream:
    while block := stream.read(8 * 1024 * 1024):
        md5.update(block)
        sha.update(block)
assert a.output.stat().st_size == EXPECTED_BYTES and md5.hexdigest() == EXPECTED_MD5
print(
    json.dumps(
        {
            "path": str(a.output),
            "bytes": EXPECTED_BYTES,
            "md5": md5.hexdigest(),
            "sha256": sha.hexdigest(),
        },
        indent=2,
    )
)
