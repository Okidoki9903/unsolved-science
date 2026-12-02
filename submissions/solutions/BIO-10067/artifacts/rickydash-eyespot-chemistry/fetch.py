"""Fetch the primary workbook and two published copies of the spectroscopy figure."""

import hashlib
import json
from pathlib import Path
from urllib.request import Request, urlopen
import argparse


def entries():
    return json.loads(Path(__file__).with_name("source-files.json").read_text())


def verify(folder):
    for entry in entries():
        path = folder / entry["name"]
        if hashlib.sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
            raise ValueError(f"Checksum mismatch for {path.name}")


def fetch(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for entry in entries():
        path = folder / entry["name"]
        if (
            path.is_file()
            and hashlib.sha256(path.read_bytes()).hexdigest() == entry["sha256"]
        ):
            continue
        with urlopen(
            Request(
                entry["url"],
                headers={"User-Agent": "Mozilla/5.0 (scientific reproduction)"},
            ),
            timeout=75,
        ) as response:
            content = response.read()
        if hashlib.sha256(content).hexdigest() != entry["sha256"]:
            raise ValueError(entry["name"])
        path.write_bytes(content)
    verify(folder)
    print("Verified the original workbook and both editions of the figure.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    fetch(p.parse_args().directory)
