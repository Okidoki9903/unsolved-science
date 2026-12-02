"""Retrieve and authenticate the public CellBench plate design, counts and metadata."""

import argparse
import hashlib
import json
from pathlib import Path
import urllib.request


def sources():
    return json.loads(Path(__file__).with_name("source-files.json").read_text())


def fetch(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for entry in sources():
        dst = folder / entry["name"]
        if (
            dst.is_file()
            and hashlib.sha256(dst.read_bytes()).hexdigest() == entry["sha256"]
        ):
            continue
        with urllib.request.urlopen(entry["url"], timeout=90) as response:
            b = response.read()
        if hashlib.sha256(b).hexdigest() != entry["sha256"]:
            raise ValueError(entry["name"])
        dst.write_bytes(b)
    print("Verified the original plate design and all four primary data files")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    fetch(p.parse_args().directory)
