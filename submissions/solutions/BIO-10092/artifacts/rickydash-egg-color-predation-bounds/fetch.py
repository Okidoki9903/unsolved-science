"""Fetch and verify the two original field sources without republishing the archives."""

import hashlib
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile
from urllib.request import urlopen

SOURCES = {
    "kittlitz.csv": (
        "https://ndownloader.figshare.com/files/56739230",
        "4a4386e543fc5f73f89b2870bf5bcc39c923e2b76a01e3c9e00c31a0ac6cd8e3",
    ),
    "castilla-2007.pdf": (
        "https://pdfs.semanticscholar.org/0120/30475659cce31ae2b330d52a380eaa8e45f2.pdf",
        "281e720a929b40012caf52d0d4b9cb5097d7713e6a1a634dbf5246df2020a36b",
    ),
}


def fetch(dest):
    dest.mkdir(parents=True, exist_ok=True)
    for name, (url, expected) in SOURCES.items():
        target = dest / name
        if (
            target.exists()
            and hashlib.sha256(target.read_bytes()).hexdigest() == expected
        ):
            continue
        with urlopen(url, timeout=90) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"Source hash mismatch for {name}")
        with NamedTemporaryFile(dir=dest, delete=False) as handle:
            handle.write(data)
            temp = Path(handle.name)
        temp.replace(target)


if __name__ == "__main__":
    fetch(Path(sys.argv[1]))
