"""Fetch the two versioned Dryad archives and check both published MD5 and recorded SHA-256."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import urllib.request
from zipfile import ZipFile

ARCHIVES = {
    2017: (
        21674,
        "Supplementary Data.zip",
        "d473fc41de04b5fcd90326d70f560c25",
        "ec86eacd946e121f0fb3f079dd0f3f32d3a50d20abc9044563483dcef1fb71d8",
    ),
    2018: (
        22073,
        "Supplementary Material.zip",
        "f1e2ff7ead08bf64718b817a463d222e",
        "c1d445a427e776351828ce098e434d239703a4d7a418d163cd0226f683b5f406",
    ),
}


def fetch(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for year, (version, name, md5, sha) in ARCHIVES.items():
        url = "https://datadryad.org/api/v2/versions/" + str(version)
        with urllib.request.urlopen(url + "/files", timeout=60) as response:
            entries = json.load(response)["_embedded"]["stash:files"]
        [entry] = [e for e in entries if e["path"] == name]
        assert entry["digestType"].lower() == "md5" and entry["digest"] == md5
        with urllib.request.urlopen(url + "/download", timeout=120) as response:
            with ZipFile(io.BytesIO(response.read())) as z:
                data = z.read(name)
        if (
            hashlib.md5(data).hexdigest() != md5
            or hashlib.sha256(data).hexdigest() != sha
        ):
            raise ValueError(f"Archive checksum mismatch for {year}")
        (folder / f"palci-{year}.zip").write_bytes(data)
    print("Verified both primary archives")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    fetch(ap.parse_args().directory)
