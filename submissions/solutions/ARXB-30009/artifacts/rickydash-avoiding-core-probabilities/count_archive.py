"""Count primary tab-separated experiment logs by streaming bytes through the original nested ZIP."""

import csv
import hashlib
import json
from pathlib import Path
import re
import sys
import zipfile


def main(path, dest):
    dest.mkdir(exist_ok=True, parents=True)
    rows = []
    with zipfile.ZipFile(path) as archive:
        for info in sorted(archive.infolist(), key=lambda x: x.filename):
            match = re.fullmatch(r"experiment_3/(\d+)_(\d+)\.tsv", info.filename)
            if not match:
                continue
            n, k = map(int, match.groups())
            h = hashlib.sha256()
            carry = b""
            yes = no = lines = 0
            with archive.open(info) as f:
                header = f.readline()
                h.update(header)
                assert header.rstrip() == b"n\tk\tessential_k\thas_maa"
                first = f.readline()
                h.update(first)
                assert first.startswith(f"{n}\t{k}\t".encode())
                carry = first
                while True:
                    chunk = f.read(2**20)
                    h.update(chunk)
                    if not chunk:
                        break
                    body, sep, carry = (carry + chunk).rpartition(b"\n")
                    if not sep:
                        continue
                    full = body + b"\n"
                    yes += full.count(b"\tTrue\n")
                    no += full.count(b"\tFalse\n")
                    lines += full.count(b"\n")
                if carry.strip():
                    line = carry.rstrip()
                    yes += int(line.endswith(b"\tTrue"))
                    no += int(line.endswith(b"\tFalse"))
                    lines += 1
            assert yes + no == lines and lines > 0, (n, k, yes, no, lines)
            rows.append(
                dict(
                    N=n,
                    K=k,
                    networks=lines,
                    networks_with_MAA=yes,
                    percent=100 * yes / lines,
                    sha256=h.hexdigest(),
                    inner_zip_crc32=f"{info.CRC:08x}",
                    tsv_size=info.file_size,
                )
            )
    rows.sort(key=lambda r: (r["N"], r["K"]))
    (dest / "archive-counts.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(
        [
            (r["N"], r["networks"], r["networks_with_MAA"], r["percent"])
            for r in rows
            if r["K"] == 2
        ],
        flush=True,
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
