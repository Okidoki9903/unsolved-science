"""Verify the 40-node period by directly comparing full blocks of original TSV bytes."""

import hashlib
import json
from pathlib import Path
import sys
import zipfile


class RecordStream:
    def __init__(self, f):
        self.f = f
        self.pending = b""

    def through(self, n, keep=False):
        parts = []
        while n:
            buf = self.pending or self.f.read(2**20)
            if not buf:
                raise EOFError()
            self.pending = b""
            nr = buf.count(b"\n")
            if nr > n:
                # Find the requested line boundary within this chunk.
                partsplit = buf.split(b"\n", n)
                self.pending = partsplit[-1]
                consumed = buf[: len(buf) - len(self.pending)]
                if keep:
                    parts.append(consumed)
                break
            if keep:
                parts.append(buf)
            n -= nr
        return b"".join(parts)

    def bytes(self, n):
        if len(self.pending) >= n:
            result, self.pending = self.pending[:n], self.pending[n:]
            return result
        result = self.pending + self.f.read(n - len(self.pending))
        self.pending = b""
        return result


def one(path, dest, k):
    a = next(
        r
        for r in json.loads((dest / "archive-periods.json").read_text())
        if r["N"] == 40 and r.get("K", 2) == k
    )
    with zipfile.ZipFile(path) as z, z.open(f"experiment_3/40_{k}.tsv") as src:
        assert src.readline() == b"n\tk\tessential_k\thas_maa\n"
        r = RecordStream(src)
        r.through(a["transient_rows"])
        original = r.through(a["period_rows"], True)
        assert original.count(b"\n") == a["period_rows"]
        for _ in range(a["full_copies"] - 1):
            assert r.bytes(len(original)) == original
        tail = r.pending + src.read()
        assert original.startswith(tail) and tail.count(b"\n") == a["trailing_rows"]
    write = dict(
        copies_verified_byte_for_byte=a["full_copies"],
        period_rows=a["period_rows"],
        period_bytes=len(original),
        period_raw_tsv_sha256=hashlib.sha256(original).hexdigest(),
        trailing_matching_rows=a["trailing_rows"],
    )
    return dict(N=40, K=k, **write)


def main(path, dest):
    result = [one(path, dest, k) for k in [2, 3]]
    (dest / "raw-repetition.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
