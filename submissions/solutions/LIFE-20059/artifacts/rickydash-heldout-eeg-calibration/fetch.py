"""Fetch the five EEG runs per participant and verify PhysioNet's published hashes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import time
from urllib.request import Request, urlopen

MANIFEST_HASH = "7f5d16957d8ee7bce86cc7ccba0e5994f63f33781607eb3f838392d49311a208"
OFFICIAL = "https://physionet.org/files/eegmmidb/1.0.0"
MIRROR = "https://physionet-open.s3.amazonaws.com/eegmmidb/1.0.0"
RUNS = (1, 2, 4, 8, 12)


def checked_fetch(root, rel, expected):
    path = root / rel
    if path.is_file() and sha256(path.read_bytes()).hexdigest() == expected:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    for attempt in range(4):
        try:
            base = (MIRROR, OFFICIAL)[attempt % 2]
            request = Request(f"{base}/{rel}", headers={"User-Agent": "EEG-calibration-research/1.0"})
            with urlopen(request, timeout=40) as response:
                data = response.read()
            if sha256(data).hexdigest() != expected:
                raise ValueError("SHA-256 mismatch")
            temporary = path.with_suffix(path.suffix + ".part")
            temporary.write_bytes(data)
            temporary.replace(path)
            return
        except (OSError, ValueError) as exc:
            if attempt == 3:
                raise RuntimeError(f"Could not verify {rel}") from exc
            time.sleep(2 ** attempt)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--workers", type=int, default=6)
    args = parser.parse_args()
    checked_fetch(args.directory, "SHA256SUMS.txt", MANIFEST_HASH)
    entries = {}
    for line in (args.directory / "SHA256SUMS.txt").read_text().splitlines():
        digest, name = line.split(None, 1)
        entries[name.strip().lstrip("*")] = digest
    files = [f"S{s:03}/S{s:03}R{r:02}.edf" for s in range(1, 110) for r in RUNS]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for i, _ in enumerate(pool.map(lambda name: checked_fetch(args.directory, name, entries[name]), files), start=1):
            if i % 50 == 0 or i == len(files):
                print(f"Verified {i}/{len(files)} EEG recordings", flush=True)


if __name__ == "__main__":
    main()
