"""Download the Lausanne Multi-Sensor Study files and verify their release hashes."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from hashlib import sha1, sha256
import json
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.parse import quote
from urllib.request import Request, urlopen

SOURCE = json.loads(Path(__file__).with_name("source.json").read_text())
BY_NAME = {entry["filename"]: entry for entry in SOURCE["files"]}


def checked_file(data, entry):
    obj = b"blob " + str(len(data)).encode() + b"\0" + data
    if (len(data) != entry["bytes"] or sha256(data).hexdigest() != entry["sha256"]
            or sha1(obj).hexdigest() != entry["git_blob"]):
        raise ValueError("Glucose source differs from the pinned release: " + entry["filename"])
    return data


def save(path, data):
    with NamedTemporaryFile(dir=path.parent, delete=False) as temp:
        temp.write(data)
    Path(temp.name).replace(path)


def fetch_file(directory, entry):
    path = directory / entry["filename"]
    if path.exists():
        checked_file(path.read_bytes(), entry)
        return
    url = "https://raw.githubusercontent.com/{}/{}/{}".format(
        SOURCE["repository"], SOURCE["commit"], quote(entry["repo_path"])
    )
    with urlopen(Request(url, headers={"User-Agent": "MultiSensor-replay/1.0"}), timeout=45) as response:
        data = checked_file(response.read(entry["bytes"] + 1), entry)
    save(path, data)


def fetch_archive(path):
    if path.exists():
        data = path.read_bytes()
    else:
        request = Request(SOURCE["zenodo_url"], headers={"User-Agent": "MultiSensor-replay/1.0"})
        with urlopen(request, timeout=120) as response:
            data = response.read(SOURCE["zip_bytes"] + 1)
    if len(data) != SOURCE["zip_bytes"] or sha256(data).hexdigest() != SOURCE["zip_sha256"]:
        raise ValueError("Zenodo archive checksum mismatch")
    if not path.exists():
        save(path, data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(partial(fetch_file, args.directory), SOURCE["files"]))
    if args.archive:
        args.archive.parent.mkdir(parents=True, exist_ok=True)
        fetch_archive(args.archive)
    print("Verified", len(BY_NAME), "pinned Git data files")
