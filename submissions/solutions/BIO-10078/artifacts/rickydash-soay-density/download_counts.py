#!/usr/bin/env python3
"""Download a pinned author copy matching the public Dryad file digest."""
import argparse
import hashlib
from pathlib import Path
import subprocess

URL = "https://raw.githubusercontent.com/RobinPakeman/NDVIpaper/2944da1cc1dbe32eef0a4171f8fbaaed25109c5b/HirtaPop_simplified.csv"
SHA = "25680f5c00c0e12b9bd4f00224664a9f1182a3fc62909447415e591af1188779"
ap = argparse.ArgumentParser()
ap.add_argument("--output", type=Path, required=True)
args = ap.parse_args()
if not args.output.exists():
    args.output.parent.mkdir(parents=True, exist_ok=True)
    part = args.output.with_suffix(".download")
    try:
        subprocess.run(["curl", "-fsSL", "--connect-timeout", "15", "--max-time", "60", URL, "-o", str(part)], check=True)
        assert hashlib.sha256(part.read_bytes()).hexdigest() == SHA, "Source digest mismatch"
        part.replace(args.output)
    finally:
        part.unlink(missing_ok=True)
assert args.output.stat().st_size == 987
assert hashlib.sha256(args.output.read_bytes()).hexdigest() == SHA
print("Verified 987 original bytes, identical to the Dryad version-3 manifest digest.")
