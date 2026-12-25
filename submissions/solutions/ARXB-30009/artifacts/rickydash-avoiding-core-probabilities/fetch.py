"""Fetch the verified inner Experiment 3 ZIP from Pastva et al.'s versioned public archive."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import time
import urllib.request
import zipfile
import zlib

URL = "https://zenodo.org/api/records/13860057/files/experiments.zip/content"
TOTAL = 3670282555
MEMBER = "experiments/results/experiment_3.zip"
OFFSET = 2052988608
COMPRESSED = 186927723
SHA = "3a8aa9bb36df362de8ab5501fbbbb94cfa8c1007b5923b59d34302518bfc2009"


def checksum(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read_range(start, end):
    for attempt in range(4):
        try:
            req = urllib.request.Request(
                URL + "?segment=" + str(start),
                headers={
                    "Range": f"bytes={start}-{end}",
                    "Accept-Encoding": "identity",
                },
            )
            with urllib.request.urlopen(req, timeout=60) as response:
                if (
                    response.status != 206
                    or response.headers["Content-Range"]
                    != f"bytes {start}-{end}/{TOTAL}"
                ):
                    raise OSError(
                        "The public server must provide the requested byte range"
                    )
                b = response.read(end - start + 2)
                if len(b) != end - start + 1:
                    raise OSError("Incomplete range")
                return b
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2**attempt)


def fetch(dest, outer=None):
    dest.mkdir(exist_ok=True, parents=True)
    target = dest / "experiment3-data.zip"
    if target.exists() and checksum(target) == SHA:
        return target
    with TemporaryDirectory(dir=dest) as temp:
        directory = Path(temp)
        staged = directory / "verified.zip"
        if outer:
            with (
                zipfile.ZipFile(outer) as z,
                z.open(MEMBER) as src,
                staged.open("wb") as out,
            ):
                shutil.copyfileobj(src, out)
        else:
            import struct

            h = read_range(OFFSET, OFFSET + 29)
            if h[:4] != b"PK\x03\x04" or int.from_bytes(h[8:10], "little") != 8:
                raise ValueError("Unexpected ZIP member header")
            name, extra = struct.unpack_from("<HH", h, 26)
            base = OFFSET + 30 + name + extra
            block = 5 * 1024 * 1024
            starts = range(0, COMPRESSED, block)

            def download(i):
                (directory / str(i)).write_bytes(
                    read_range(base + i, base + min(i + block, COMPRESSED) - 1)
                )

            with ThreadPoolExecutor(max_workers=3) as pool:
                list(pool.map(download, starts))
            decoder = zlib.decompressobj(-15)
            with staged.open("wb") as out:
                for i in starts:
                    out.write(decoder.decompress((directory / str(i)).read_bytes()))
                out.write(decoder.flush())
            if not decoder.eof:
                raise ValueError("Incomplete ZIP member")
        if checksum(staged) != SHA:
            raise ValueError("Experiment 3 source hash mismatch")
        staged.replace(target)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("dest", type=Path)
    p.add_argument("--outer", type=Path)
    a = p.parse_args()
    print(fetch(a.dest, a.outer))
