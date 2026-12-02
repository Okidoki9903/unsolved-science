"""Fetch version-pinned tree archives and authenticate them before analysis."""

from hashlib import file_digest
import json
from pathlib import Path
import shutil
import sys
from tempfile import NamedTemporaryFile
from urllib.request import urlopen

SOURCES = json.loads(Path(__file__).with_name("sources.json").read_text())


def authenticate(folder):
    for name, info in SOURCES.items():
        f = folder / name
        if f.stat().st_size != info["bytes"]:
            raise ValueError(f"Length mismatch for {name}")
        with f.open("rb") as src:
            actual = file_digest(src, "sha256").hexdigest()
        if actual != info["sha256"]:
            raise ValueError(f"Digest mismatch for {name}")


def fetch(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for name, info in SOURCES.items():
        target = folder / name
        if target.is_file() and target.stat().st_size == info["bytes"]:
            with target.open("rb") as source:
                if file_digest(source, "sha256").hexdigest() == info["sha256"]:
                    continue
        with NamedTemporaryFile(dir=folder, delete=False) as f:
            temp = Path(f.name)
        try:
            with urlopen(info["url"], timeout=300) as src, temp.open("wb") as dest:
                shutil.copyfileobj(src, dest)
            with temp.open("rb") as src:
                if file_digest(src, "sha256").hexdigest() != info["sha256"]:
                    raise ValueError(name)
            temp.replace(target)
        finally:
            temp.unlink(missing_ok=True)


if __name__ == "__main__":
    fetch(Path(sys.argv[1]))
