"""Read the two author archives without using their precomputed velocities."""

from collections import defaultdict
from hashlib import file_digest
from io import BytesIO
from pathlib import Path
import re
from tempfile import NamedTemporaryFile
from urllib.request import urlopen
from zipfile import ZipFile
import shutil
import sys
import numpy as np

DATA = {
    "D1": (
        "https://coordinatedflock.elte.hu/data/trajectoriesD1.zip",
        "7b7f6636c0d8eba49dfb788a86da841216018cddf579984d974682e8affe7d2d",
    ),
    "D2": (
        "https://coordinatedflock.elte.hu/data/trajectoriesD2.zip",
        "715a3b91d31c0678be8ab5170ce824d25480ce061c1665b1f71733bc52384f34",
    ),
}
HEADER = re.compile(rb"(GPS[ _]signal)[ \t]*(\d{4,})", re.I)


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def fetch(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for url, expected in DATA.values():
        path = folder / url.rsplit("/", 1)[-1]
        if path.is_file() and digest(path) == expected:
            continue
        with NamedTemporaryFile(dir=folder, delete=False) as f:
            temp = Path(f.name)
        try:
            with urlopen(url, timeout=180) as resp, temp.open("wb") as out:
                shutil.copyfileobj(resp, out)
            if digest(temp) != expected:
                raise ValueError("Source checksum mismatch")
            temp.replace(path)
        finally:
            temp.unlink(missing_ok=True)


def flights(folder):
    for campaign, (url, expected) in DATA.items():
        p = folder / url.rsplit("/", 1)[-1]
        if digest(p) != expected:
            raise ValueError(p.name)
        with ZipFile(p) as z:
            groups = defaultdict(list)
            for name in z.namelist():
                parts = name.split("/")
                if (
                    len(parts) == 3
                    and re.fullmatch(r"ff[A-C]?\d+", parts[1])
                    and parts[2].startswith(parts[1] + "_")
                ):
                    groups[parts[1]].append(name)
            if len(groups) != {"D1": 11, "D2": 15}[campaign]:
                raise ValueError("Incomplete flight inventory")
            for flight in sorted(groups):
                tracks = []
                names = []
                repairs = {
                    "joined_header_rows": 0,
                    "duplicate_block_rows": 0,
                    "rounded_centisecond_rows": 0,
                }
                for file in sorted(groups[flight]):
                    raw, fixed = HEADER.subn(rb"\1\n\2", z.read(file))
                    repairs["joined_header_rows"] += fixed
                    track = np.loadtxt(
                        BytesIO(raw), usecols=(0, 1, 2, 10), encoding="bytes"
                    )
                    stamp = track[:, 0].astype(np.int64)
                    if not np.array_equal(stamp, track[:, 0]):
                        raise ValueError(f"Fractional centiseconds in {file}")
                    breaks = np.where(np.diff(stamp) <= 0)[0] + 1
                    if len(breaks):
                        if (
                            campaign != "D1"
                            or not file.endswith("/ff2_C.txt")
                            or len(breaks) != 1
                        ):
                            raise ValueError(f"Unexpected repeated block in {file}")
                        first_block, second_block = np.split(track, breaks)
                        if not np.array_equal(
                            first_block[:, 0], second_block[: len(first_block), 0]
                        ):
                            raise ValueError("Repeated block covers different times")
                        repairs["duplicate_block_rows"] += len(first_block)
                        track = second_block
                        stamp = track[:, 0].astype(np.int64)
                    step = 20 if campaign == "D1" else 10
                    closest = ((stamp + step // 2) // step) * step
                    if np.any(abs(closest - stamp) > 1) or np.any(
                        np.diff(closest) != step
                    ):
                        raise ValueError(f"Unexpected sampling clock in {file}")
                    repairs["rounded_centisecond_rows"] += int(np.sum(closest != stamp))
                    stamp = closest
                    if not np.isin(track[:, -1], [0, 1]).all():
                        raise ValueError(f"Invalid fix flag in {file}")
                    sel = stamp % 20 == 0
                    if not sel.any():
                        raise ValueError(f"No common grid points in {file}")
                    tracks.append((stamp[sel] // 20, track[sel, 1:]))
                    names.append(Path(file).stem.split("_")[-1])
                first = min(t[0] for t, _ in tracks)
                last = max(t[-1] for t, _ in tracks)
                if last - first > 5 * 7200:
                    raise ValueError("Flight exceeds two hours")
                grid = np.full((last - first + 1, len(tracks), 3), np.nan)
                for j, (t, arr) in enumerate(tracks):
                    grid[t - first, j] = arr
                yield campaign, flight, names, first, grid, repairs


if __name__ == "__main__":
    fetch(Path(sys.argv[1]))
