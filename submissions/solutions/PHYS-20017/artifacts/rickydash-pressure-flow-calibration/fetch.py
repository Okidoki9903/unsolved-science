"""Fetch the four pinned public files used for the historical pressure–flow replay."""

import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen


def fetch(cache):
    manifest = Path(__file__).with_name("data") / "source_manifest.json"
    cache.mkdir(parents=True, exist_ok=True)
    for entry in json.loads(manifest.read_text())["files"]:
        name = entry["local_file"]
        if name != Path(name).name:
            raise ValueError("Unexpected upstream filename")
        dest = cache / name
        if dest.is_file() and hashlib.sha256(dest.read_bytes()).hexdigest() == entry["sha256"]:
            continue
        with urlopen(entry["url"], timeout=45) as response:
            contents = response.read()
        if hashlib.sha256(contents).hexdigest() != entry["sha256"]:
            raise ValueError(f"Unexpected contents for {name}")
        dest.write_bytes(contents)
    (cache / manifest.name).write_bytes(manifest.read_bytes())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    fetch(parser.parse_args().cache)
