"""Download and authenticate the versioned 4D-CTA research data release."""

from hashlib import file_digest
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile
from urllib.request import urlopen
import shutil

URL = "https://zenodo.org/api/records/15477710/files/4DCTA_AAA_Dataset.zip/content"
SHA = "036ddd6e13b89e001a8e3d96b06ffb71860eaa80a1a4477e9d5cad1ac94e51c5"


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def fetch(path):
    if path.is_file() and digest(path) == SHA:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
    try:
        with urlopen(URL, timeout=180) as inp, temp.open("wb") as out:
            shutil.copyfileobj(inp, out)
        if digest(temp) != SHA:
            raise ValueError("Archive digest differs from the pinned release")
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)


if __name__ == "__main__":
    fetch(Path(sys.argv[1]))
