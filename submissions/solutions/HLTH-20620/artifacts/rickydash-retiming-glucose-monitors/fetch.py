"""Download the versioned source file and authenticate its public SHA-256 digest."""

from hashlib import file_digest
from pathlib import Path
import os
import shutil
import sys
from tempfile import NamedTemporaryFile
from urllib.request import urlopen

URL = "https://physionet.org/files/cgmacros/1.0.0/CGMacros_dateshifted365.zip"
SHA = "05c8b0e6f1a2757050aced55ce4bf6ab2ac9b30f2fd8ca193056812d9c621d4d"


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def fetch(path):
    if path.is_file() and digest(path) == SHA:
        return path
    path.parent.mkdir(exist_ok=True, parents=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        with urlopen(URL, timeout=150) as src, tmp.open("wb") as out:
            shutil.copyfileobj(src, out)
        if digest(tmp) != SHA:
            raise ValueError("Source differs from the pinned PhysioNet release")
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)
    return path


if __name__ == "__main__":
    print(fetch(Path(sys.argv[1])))
