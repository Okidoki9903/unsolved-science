"""Retrieve and authenticate the five original OSF files without redistributing them."""
import argparse
import hashlib
import io
import json
from pathlib import Path
from urllib.request import Request, urlopen
import zipfile

ARCHIVE = "https://files.osf.io/v1/resources/n6gs2/providers/osfstorage/?zip="
MANIFEST = Path(__file__).with_name("sources.json")


def verify(data, record):
    if len(data) != record["bytes"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise ValueError(f"Source has changed: {record['name']}")


def inputs(directory, download=False):
    records = json.loads(MANIFEST.read_text())
    if download:
        with urlopen(Request(ARCHIVE, headers={"User-Agent": "Willow-field-reproduction/1.0"}), timeout=60) as response:
            archive = zipfile.ZipFile(io.BytesIO(response.read()))
        with archive:
            members = {Path(p).name: p for p in archive.namelist() if not p.endswith("/")}
            content = {r["name"]: archive.read(members[r["name"]]) for r in records}
        for record in records:
            verify(content[record["name"]], record)
        directory.mkdir(parents=True, exist_ok=True)
        for name, data in content.items():
            (directory / name).write_bytes(data)
    for record in records:
        verify((directory / record["name"]).read_bytes(), record)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    inputs(args.directory, download=True)
    print("Verified five OSF version-1 files.")
