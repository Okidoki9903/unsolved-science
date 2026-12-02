#!/usr/bin/env python3
"""Digest-checked original-archive extraction, preserving every record and age."""
import argparse
import collections
import csv
import hashlib
import io
from pathlib import Path
import subprocess
import unicodedata
import zipfile
import openpyxl

ARCHIVE_URL = "https://zenodo.org/api/records/4290423/files/BBB_code_and_data.zip/content"
PUBLISHER_URL = "https://static-content.springer.com/esm/art%3A10.1038%2Fs41559-020-01387-8/MediaObjects/41559_2020_1387_MOESM3_ESM.xlsx"
MEMBER = "BBB_code_and_data/data/Table_S1.xlsx"


def get(url, p, expected_md5=None, expected_sha=None):
    if not p.exists():
        part = p.with_suffix(".download")
        try:
            subprocess.run(["curl", "-fsSL", "--connect-timeout", "15", "--max-time", "120", url, "-o", str(part)], check=True)
            raw = part.read_bytes()
            if expected_md5:
                assert hashlib.md5(raw).hexdigest() == expected_md5
            if expected_sha:
                assert hashlib.sha256(raw).hexdigest() == expected_sha
            part.replace(p)
        finally:
            part.unlink(missing_ok=True)
    raw = p.read_bytes()
    if expected_md5:
        assert hashlib.md5(raw).hexdigest() == expected_md5
    if expected_sha:
        assert hashlib.sha256(raw).hexdigest() == expected_sha
    return raw


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source-dir", type=Path, required=True)
    ap.add_argument("--data-dir", type=Path, required=True)
    args = ap.parse_args()
    args.source_dir.mkdir(parents=True, exist_ok=True)
    args.data_dir.mkdir(parents=True, exist_ok=True)
    raw = get(ARCHIVE_URL, args.source_dir/"BBB_code_and_data.zip", expected_md5="0475e1bcf617de81e9a08012ca152775", expected_sha="137baf9b33e4338b50831548e14116f1a59f6996418088228b36c082b7f4a28c")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        table = z.read(MEMBER)
    assert hashlib.sha256(table).hexdigest() == "72d731a6787b4b1bf6fcc093c5032bff85e2ac4fe49d0e4c9a22721c1020f435"
    records = list(openpyxl.load_workbook(io.BytesIO(table), read_only=True, data_only=True).active.iter_rows(min_row=2, values_only=True))
    publisher = get(PUBLISHER_URL, args.source_dir/"Supplementary_Table3.xlsx", expected_sha="215f3832cbee0dd03e40d82d786ab2da5af6d7f844c43111382966489aa9af58")
    published = list(openpyxl.load_workbook(io.BytesIO(publisher), read_only=True, data_only=True).active.iter_rows(min_row=3, values_only=True))
    assert records == published and len(records) == 14571
    def normalize(s):
        return " ".join(unicodedata.normalize("NFKC", s).casefold().split())
    keys = {s:f"R{i+1:04}" for i,s in enumerate(sorted({normalize(x[7]) for x in records}))}
    refmap = collections.defaultdict(set)
    for x in records:
        refmap[keys[normalize(x[7])]].add(x[7])
    with (args.data_dir/"references.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["reference_id", "normalized_label", "source_reference"])
        w.writeheader()
        for s,k in sorted(keys.items(), key=lambda z:z[1]):
            for original in sorted(refmap[k]):
                w.writerow(dict(reference_id=k, normalized_label=s, source_reference=original))
    with (args.data_dir/"fossil_occurrences.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["publisher_row", "source_id", "order", "family", "taxon", "status", "min_age_ma", "max_age_ma", "reference_id"])
        w.writeheader()
        for i,x in enumerate(records, 3):
            w.writerow(dict(publisher_row=i, source_id=x[0], order=x[1], family=x[2], taxon=x[3], status=x[4],
                min_age_ma=x[5], max_age_ma=x[6], reference_id=keys[normalize(x[7])]))
    print("Verified original archive digest and every publisher/archive row; extracted 14,571 records.")


if __name__ == "__main__":
    main()
