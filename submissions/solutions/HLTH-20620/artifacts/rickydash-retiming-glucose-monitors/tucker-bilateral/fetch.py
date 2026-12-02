"""Download and check 13 public source blobs without deserializing them."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
import json
from pathlib import Path
from urllib.request import urlopen

MANIFEST = json.loads(Path(__file__).with_name("source.json").read_text())

def validate(data, entry):
    blob = b"blob " + str(len(data)).encode() + b"\0" + data
    if len(data) != entry["size"] or sha1(blob).hexdigest() != entry["sha"]:
        raise ValueError("Source blob does not match the pinned manifest")
    return data

def read_checked(directory, entry):
    return validate((directory / Path(entry["path"]).name).read_bytes(), entry)

def fetch(directory, entry):
    target = directory / Path(entry["path"]).name
    if not target.exists():
        url = "https://raw.githubusercontent.com/{}/{}/{}".format(
            MANIFEST["repository"], MANIFEST["commit"], entry["path"])
        with urlopen(url, timeout=35) as response:
            data = validate(response.read(entry["size"] + 1), entry)
        target.write_bytes(data)
    read_checked(directory, entry)
    return entry["size"]

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    directory = parser.parse_args().directory
    directory.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        sizes = list(pool.map(lambda entry: fetch(directory, entry), MANIFEST["files"]))
    combined = sha256()
    for entry in MANIFEST["files"]:
        combined.update(read_checked(directory, entry))
    if combined.hexdigest() != MANIFEST["concatenated_sha256"]:
        raise ValueError("Combined source hash differs from the manifest")
    print(f"Verified {len(sizes)} blobs, {sum(sizes)} bytes")
