"""Fetch both original files and verify the SHA-256 values in Dryad's version metadata."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import urllib.request
from zipfile import ZipFile

BASE = "https://datadryad.org/api/v2/versions/193517"
EXPECTED = {
    "DATA.zip": "3409a7f41dfaa531c56628036efdf1dcf321fd819d62d232894c8e58e7c25460",
    "README.txt": "e56b33414f8befcec324806b3c7c4b84bd71d92fda9e8f2e5e773a90a2833569",
}


def main(folder):
    metadata = json.loads(urllib.request.urlopen(BASE + "/files", timeout=60).read())
    recorded = {
        entry["path"]: entry["digest"] for entry in metadata["_embedded"]["stash:files"]
    }
    if recorded != EXPECTED:
        raise ValueError("The primary metadata have changed")
    with urllib.request.urlopen(BASE + "/download", timeout=120) as response:
        payload = response.read()
    folder.mkdir(parents=True, exist_ok=True)
    with ZipFile(io.BytesIO(payload)) as archive:
        for name, recorded_hash in EXPECTED.items():
            content = archive.read(name)
            if hashlib.sha256(content).hexdigest() != recorded_hash:
                raise ValueError(name)
            (folder / name).write_bytes(content)
    print("Verified both original Dryad files")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    main(parser.parse_args().directory)
