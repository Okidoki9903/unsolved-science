"""Fetch original study files into a user-selected cache and verify their digests."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess


def download(url, path, digest):
    def valid(candidate):
        return candidate.is_file() and hashlib.sha256(candidate.read_bytes()).hexdigest() == digest

    if valid(path):
        return
    temp = path.with_suffix(path.suffix + ".part")
    subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "120", url, "-o", str(temp)], check=True)
    if not valid(temp):
        raise ValueError(f"Content digest mismatch for {path.name}")
    temp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    args = parser.parse_args()
    cache = args.cache
    raw = cache / "hupa"
    raw.mkdir(parents=True, exist_ok=True)
    manifest = json.loads(Path(__file__).with_name("repro.json").read_text())
    files = manifest["datasets"]

    def fetch_file(entry):
        name = entry["name"]
        if name == "ShanghaiT1DM and ShanghaiT2DM archive":
            target = cache / "shanghai.zip"
        elif Path(name).name == name and name.startswith("HUPA") and name.endswith(".csv"):
            target = raw / name
        else:
            raise ValueError("Unexpected file in source manifest")
        download(entry["url"], target, entry["sha256"])

    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(fetch_file, files))
    print(f"Verified {len(files)} source files.")


if __name__ == "__main__":
    main()
