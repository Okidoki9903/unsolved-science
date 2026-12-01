"""Retrieve the specific CAMELS-US and GRDC discharge members used in the audit.
Uses immutable archive versions, byte ranges, member names, sizes, and CRC-32.
Emits only the daily streamflow column. The original data providers retain attribution.
"""

import argparse
import csv
import gzip
import hashlib
import io
import json
import struct
import time
import zlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
ARCHIVES = json.loads((HERE / "archives.json").read_text())


def byte_range(url, size, start, end):
    request = Request(
        f"{url}&slice={start}-{end}",
        headers={"Range": f"bytes={start}-{end}", "Accept-Encoding": "identity"},
    )
    for attempt in range(4):
        try:
            with urlopen(request, timeout=75) as response:
                if (
                    response.status != 206
                    or response.getheader("Content-Range")
                    != f"bytes {start}-{end}/{size}"
                ):
                    raise IOError("Server did not honor requested archive byte range")
                data = response.read(end - start + 2)
                if len(data) != end - start + 1:
                    raise IOError("Short archive byte range")
                return data
        except (OSError, ValueError) as error:
            if attempt == 3:
                raise
            delay = (3, 7, 15)[attempt]
            if isinstance(error, HTTPError) and error.code in (429, 503):
                value = error.headers.get("Retry-After", "")
                delay = max(delay, int(value) if value.isdigit() else 10)
            time.sleep(delay)


def fetch_one(record):
    url, size = ARCHIVES[record["archive"]]
    start = record["offset"]
    end = min(size - 1, start + record["compressed_bytes"] + 2048)
    data = byte_range(url, size, start, end)
    if data[:4] != b"PK\x03\x04":
        raise ValueError("Wrong local ZIP header")
    n_name, n_extra = struct.unpack_from("<HH", data, 26)
    offset = 30 + n_name + n_extra
    if data[30 : 30 + n_name].decode("utf-8") != record["member"]:
        raise ValueError("Wrong ZIP member")
    n = record["compressed_bytes"]
    compressed = data[offset : offset + n]
    if len(compressed) < n:
        compressed = byte_range(url, size, start + offset, start + offset + n - 1)
    if record["codec"] != 8:
        raise ValueError("Expected deflated archive member")
    raw = zlib.decompress(compressed, -15)
    if len(raw) != record["bytes"] or (zlib.crc32(raw) & 0xFFFFFFFF) != int(
        record["crc32"], 16
    ):
        raise ValueError("Member failed archive integrity check")
    digest = hashlib.sha256(raw).hexdigest()
    if "sha256" in record and record["sha256"] != digest:
        raise ValueError("Member SHA-256 mismatch")
    return raw, digest


def flow_rows(raw, record):
    if record["archive"] == "GRDC":
        rows = csv.DictReader(io.StringIO(raw.decode("utf-8-sig")))
        if not {"date", "streamflow"}.issubset(rows.fieldnames):
            raise ValueError(f"Unexpected columns {rows.fieldnames}")
        for r in rows:
            yield r["date"][:10], r["streamflow"]
    else:
        for line in raw.decode("ascii").splitlines():
            cols = line.split()
            if len(cols) < 5 or cols[0] != record["gauge"]:
                raise ValueError(f"Unexpected CAMELS daily line {line!r}")
            yield f"{int(cols[1]):04d}-{int(cols[2]):02d}-{int(cols[3]):02d}", cols[4]


def process(item):
    record, folder = item
    path = folder / (record["archive"] + "_" + record["gauge"] + ".csv.gz")
    receipt = path.with_suffix(".json")
    if path.exists() and receipt.exists():
        meta = json.loads(receipt.read_text())
        result = path.read_bytes()
        if hashlib.sha256(result).hexdigest() == meta.get("panel_sha256") and (
            record.get("sha256") in (None, meta["source_sha256"])
        ):
            return record["gauge"], meta
    raw, digest = fetch_one(record)
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(["date", "flow"])
    for day, value in flow_rows(raw, record):
        if "2000-12-31" <= day <= "2010-12-31":
            writer.writerow([day, value])
    compact = gzip.compress(output.getvalue().encode("ascii"), mtime=0)
    temp = path.with_suffix(".tmp")
    temp.write_bytes(compact)
    temp.replace(path)
    meta = {
        "source_sha256": digest,
        "panel_sha256": hashlib.sha256(compact).hexdigest(),
    }
    receipt.write_text(json.dumps(meta) + "\n")
    return record["gauge"], meta


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--data", type=Path, required=True)
    p.add_argument("--workers", type=int, default=4)
    a = p.parse_args()
    a.data.mkdir(parents=True, exist_ok=True)
    records = json.loads((HERE / "members.json").read_text())
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        for i, _ in enumerate(pool.map(process, ((r, a.data) for r in records)), 1):
            if i % 25 == 0 or i == len(records):
                print(f"{i}/{len(records)} discharge members verified", flush=True)


if __name__ == "__main__":
    main()
