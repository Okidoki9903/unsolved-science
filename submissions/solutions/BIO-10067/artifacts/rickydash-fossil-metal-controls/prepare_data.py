#!/usr/bin/env python3
"""Retrieve/check the unchanged open Dryad workbook from its Zenodo backup."""

from pathlib import Path
import argparse, hashlib, urllib.request, json

URL = "https://zenodo.org/api/records/5022405/files/Raw%20data%20for%20Rogers%20et%20al..xlsx/content"
MD5 = "ff7726f575e0869cb8a21bd43080abd2"
SHA256 = "2fad93147815e48e35e1cf674e167ff642079b881cd77f348925d650bf73a236"


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=root / "input/rogers_original.xlsx")
    a = ap.parse_args()
    a.out.parent.mkdir(parents=True, exist_ok=True)
    if a.out.exists():
        raw = a.out.read_bytes()
    else:
        raw = urllib.request.urlopen(
            urllib.request.Request(
                URL, headers={"User-Agent": "BIO-10067 reproducibility"}
            ),
            timeout=60,
        ).read()
    assert (
        len(raw) == 54858
        and hashlib.md5(raw).hexdigest() == MD5
        and hashlib.sha256(raw).hexdigest() == SHA256
    )
    a.out.write_bytes(raw)
    print(
        json.dumps(
            {
                "bytes": len(raw),
                "original_Dryad_MD5_matches": True,
                "sha256": SHA256,
                "license": "CC0-1.0",
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
