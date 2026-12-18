#!/usr/bin/env python3
"""Optional original-source replay; does not redistribute the source workbook."""

import argparse
import csv
import datetime
import hashlib
import shutil
import subprocess
import urllib.error
import urllib.request
import warnings
from pathlib import Path
import openpyxl

URL = "https://scholar.uc.edu/downloads/44558g16s?locale=en"
SHA256 = "ad035502429ff44f4f52957c0b2ea904b695adae295d8531b72740d88b6b547c"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source-dir", type=Path, required=True)
    ap.add_argument("--csv", type=Path, required=True)
    args = ap.parse_args()
    args.source_dir.mkdir(parents=True, exist_ok=True)
    p = args.source_dir / "Magnetic_studies_All_data_Shively-Moore_et_al.xlsx"
    if not p.exists():
        try:
            with urllib.request.urlopen(URL, timeout=60) as r:
                raw = r.read()
        except urllib.error.URLError:
            # System curl can use a different trusted certificate store on Macs
            # with a managed HTTPS proxy. TLS verification remains enabled.
            if not shutil.which("curl"):
                raise
            part = p.with_suffix(".download")
            print(
                "Python HTTPS failed; retrying with system curl and TLS verification."
            )
            try:
                subprocess.run(
                    [
                        "curl",
                        "-fsSL",
                        "--connect-timeout",
                        "15",
                        "--max-time",
                        "120",
                        URL,
                        "-o",
                        str(part),
                    ],
                    check=True,
                )
                raw = part.read_bytes()
            finally:
                part.unlink(missing_ok=True)
        assert hashlib.sha256(raw).hexdigest() == SHA256, (
            "Source changed: do not silently accept new data."
        )
        p.write_bytes(raw)
    assert hashlib.sha256(p.read_bytes()).hexdigest() == SHA256, (
        "Source changed: do not silently accept new data."
    )
    warnings.filterwarnings("ignore", message="wmf image format is not supported")
    w = openpyxl.load_workbook(p, data_only=True)
    rows = []

    def value(x):
        return x.isoformat() if isinstance(x, (datetime.datetime, datetime.date)) else x

    for j, r in enumerate(w["Master"].iter_rows(min_row=3, values_only=True), 3):
        if r[0]:
            rows.append(
                dict(
                    animal_id=r[0],
                    sex=r[1] or "",
                    capture_date=value(r[2]) or "",
                    death_date=value(r[3]) or "",
                    south_deg=r[4],
                    destination_deg=r[5],
                    north_deg=r[6],
                    temperature_source_label=r[7] or "",
                    followup_north_deg=r[8],
                    master_row=j,
                )
            )
    assert len(rows) == 51
    for r in w["Data"].iter_rows(min_row=5, max_row=31, values_only=True):
        a = next(x for x in rows if x["animal_id"] == r[1])
        assert [
            a[k]
            for k in ["south_deg", "destination_deg", "north_deg", "followup_north_deg"]
        ] == [r[3], r[4], r[5], r[7]]
        assert a["temperature_source_label"].replace("Winter", "Cold") == (r[6] or "")
    args.csv.parent.mkdir(parents=True, exist_ok=True)
    with args.csv.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    print(
        f"Verified original {p.stat().st_size:,} bytes; extracted {len(rows)} animal records."
    )


if __name__ == "__main__":
    main()
