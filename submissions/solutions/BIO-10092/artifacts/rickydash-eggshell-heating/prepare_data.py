#!/usr/bin/env python3
"""Verify and extract the original public Figshare source for offline analysis."""

from pathlib import Path
import argparse, hashlib, urllib.request, zipfile, json

URL = "https://api.figshare.com/v2/file/download/17453237"
SHA256 = "3d79120fbd6f2f40c002ce9985d64e8c35bf48f1e8649a3e7592139e32f82801"
MD5 = "5467885f49ae4eb2ce6b3523c58b0108"


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--archive", type=Path)
    ap.add_argument("--download", action="store_true")
    ap.add_argument("--out", type=Path, default=root / "input")
    a = ap.parse_args()
    if a.download:
        assert a.archive is not None, "Set --archive to the desired download filename"
        if not a.archive.exists():
            req = urllib.request.Request(
                URL, headers={"User-Agent": "BIO-10092 reproducibility"}
            )
            a.archive.write_bytes(urllib.request.urlopen(req, timeout=60).read())
    assert a.archive is not None and a.archive.is_file(), (
        "Supply --archive or --download --archive"
    )
    raw = a.archive.read_bytes()
    assert (
        len(raw) == 2111627
        and hashlib.md5(raw).hexdigest() == MD5
        and hashlib.sha256(raw).hexdigest() == SHA256
    )
    a.out.mkdir(parents=True, exist_ok=True)
    members = {
        "Dataset4/Dataset4.xlsx": "Dataset4.xlsx",
        "Dataset6/Dataset6.csv": "Dataset6.csv",
        "ReadMe.txt": "Original_ReadMe.txt",
    }
    with zipfile.ZipFile(a.archive) as z:
        manifest = []
        for source, destination in members.items():
            data = z.read(source)
            (a.out / destination).write_bytes(data)
            manifest.append(
                {
                    "source_member": source,
                    "file": destination,
                    "bytes": len(data),
                    "sha256": hashlib.sha256(data).hexdigest(),
                }
            )
    print(
        json.dumps(
            {"original_archive_sha256": SHA256, "extracted_files": manifest}, indent=2
        )
    )


if __name__ == "__main__":
    main()
