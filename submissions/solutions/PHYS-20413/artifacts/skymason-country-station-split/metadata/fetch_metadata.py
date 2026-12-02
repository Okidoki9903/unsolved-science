"""Fetch only the metadata used in the audit from two pinned public Zenodo archives."""

import argparse
import hashlib
import io
import json
import lzma
import tarfile
import time
import zipfile
from pathlib import Path
from urllib.request import Request, urlopen

CORE_URL = "https://zenodo.org/records/14673536/files/Caravan-csv.tar.xz?download=1"
CORE_BYTES = 22097154380
GRDC_URL = "https://zenodo.org/records/15349031/files/GRDC_Caravan_extension_csv.zip?download=1"
GRDC_BYTES = 8842746230
EXPECTED = json.loads(Path(__file__).with_name("inputs.sha256.json").read_text())


class RangeFile(io.RawIOBase):
    """A read-only seekable view with bounded HTTP requests and strict range checks."""

    def __init__(self, url, size):
        super().__init__()
        self.url = url
        self.size = size
        self.pos = 0

    def seekable(self):
        return True

    def tell(self):
        return self.pos

    def seek(self, offset, whence=0):
        target = (0, self.pos, self.size)[whence] + offset
        if target < 0:
            raise OSError("negative seek")
        self.pos = target
        return target

    def read(self, n=-1):
        length = min(self.size - self.pos, n if n >= 0 else self.size - self.pos)
        if length <= 0:
            return b""
        if length > 25_000_000:
            raise ValueError("Range exceeds the metadata transfer limit")
        start = self.pos
        end = start + length - 1
        # Tag the range in the URL as well, so HTTP caching proxies cannot reuse a different partial response.
        url = f"{self.url}&slice={start}-{end}"
        req = Request(
            url,
            headers={"Range": f"bytes={start}-{end}", "Accept-Encoding": "identity"},
        )
        for attempt in range(3):
            try:
                with urlopen(req, timeout=60) as response:
                    expected = f"bytes {start}-{end}/{self.size}"
                    if (
                        response.status != 206
                        or response.getheader("Content-Range") != expected
                    ):
                        raise ValueError("Server did not honor the requested interval")
                    result = response.read(length + 1)
                    if len(result) != length:
                        raise IOError("Incomplete range")
                self.pos += length
                return result
            except (OSError, ValueError):
                if attempt == 2:
                    raise
                time.sleep(1 + attempt)


def install(folder, name, contents):
    if hashlib.sha256(contents).hexdigest() != EXPECTED[name]:
        raise ValueError(f"Checksum mismatch: {name}")
    path = folder / name
    temp = path.with_suffix(path.suffix + ".part")
    temp.write_bytes(contents)
    temp.replace(path)


def fetch_core(folder, names):
    remote = RangeFile(CORE_URL, CORE_BYTES)
    inflater = lzma.LZMADecompressor()
    data = bytearray()
    # All seven station tables precede the daily series in this particular tar archive.
    for _ in range(5):
        data.extend(inflater.decompress(remote.read(10_000_000)))
        try:
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
                for member in archive:
                    name = Path(member.name).name
                    if name in names and member.isfile():
                        contents = archive.extractfile(member).read()
                        install(folder, name, contents)
                        names.remove(name)
                        if not names:
                            return
        except tarfile.ReadError:
            continue  # The current prefix can end partway through a tar member.
    raise ValueError(f"Metadata not found in bounded prefix: {sorted(names)}")


def fetch_grdc(folder, names):
    with zipfile.ZipFile(RangeFile(GRDC_URL, GRDC_BYTES)) as archive:
        for member in archive.infolist():
            name = Path(member.filename).name
            if name in names and "/attributes/grdc/" in member.filename:
                install(folder, name, archive.read(member))
                names.remove(name)
        inventory = "grdc_timeseries_ids.txt"
        if inventory in names:
            ids = sorted(
                Path(name).stem.upper()
                for name in archive.namelist()
                if "/timeseries/" in name.lower() and name.lower().endswith(".csv")
            )
            install(folder, inventory, ("\n".join(ids) + "\n").encode("ascii"))
            names.remove(inventory)
    if names:
        raise ValueError(f"Missing GRDC metadata: {sorted(names)}")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--data", type=Path, required=True)
    folder = p.parse_args().data
    folder.mkdir(parents=True, exist_ok=True)
    missing = {
        name
        for name, digest in EXPECTED.items()
        if not (folder / name).is_file()
        or hashlib.sha256((folder / name).read_bytes()).hexdigest() != digest
    }
    core = {name for name in missing if "grdc" not in name}
    if core:
        fetch_core(folder, core.copy())
    if missing - core:
        fetch_grdc(folder, missing - core)
    print(f"Verified {len(EXPECTED)} metadata files and inventories.")


if __name__ == "__main__":
    main()
