"""Test the published experiment logs for exact repeated blocks of cohorts."""

from array import array
import hashlib
import json
from pathlib import Path
import sys
import zipfile
import numpy as np


def encode(z, n, k):
    path = f"experiment_3/{n}_{k}.tsv"
    # An integer losslessly codes both published measurements for the current N,K.
    # Verify that every source line uses the exact corresponding text format.
    table = {
        f"{n}\t{k}\t{edges / n}\t{str(bool(flag))}".encode(): 2 * edges + flag
        for edges in range(k * n + 1)
        for flag in (0, 1)
    }
    width = 1 if n * k < 128 else 2
    out = bytearray() if width == 1 else array("H")
    with z.open(path) as stream:
        assert stream.readline().rstrip() == b"n\tk\tessential_k\thas_maa"
        carry = b""
        while chunk := stream.read(2**20):
            body, sep, carry = (carry + chunk).rpartition(b"\n")
            if sep:
                out.extend(map(table.__getitem__, body.splitlines()))
        if carry:
            out.append(table[carry])
    if width == 2 and sys.byteorder != "little":
        out.byteswap()
    return (out if width == 1 else out.tobytes()), width


def detect(encoded, n, k):
    records, width = encoded
    a = np.frombuffer(records, dtype=np.uint8 if width == 1 else "<u2")
    c = 1000 // n
    aligned = len(a) // c * c
    length = 8 * c
    last = aligned - length
    if last < 0:
        raise ValueError("Fewer than eight full batches")
    needle = records[last * width : aligned * width]
    previous = records.rfind(needle, 0, aligned * width - 1)
    while previous >= 0 and previous % (c * width):
        previous = records.rfind(needle, 0, previous + len(needle) - 1)
    out = dict(
        N=n,
        K=k,
        cohort_size=c,
        rows=len(a),
        total_positive=int(np.sum(a & 1, dtype=np.int64)),
        last_eight_full_cohorts_seen_previously=previous >= 0,
    )
    if previous < 0:
        return out
    period = last - previous // width
    # Find the earliest index for which the entire remainder matches the
    # series shifted by the period. Comparing a byte compares the full row.
    offset = 0
    for stop in range(len(a) - period, 0, -(2**19)):
        start = max(0, stop - 2**19)
        mismatch = a[start:stop] != a[start + period : stop + period]
        if np.any(mismatch):
            offset = int(start + np.flatnonzero(mismatch)[-1] + 1)
            break
    first = (offset + c - 1) // c * c
    if first + period >= len(a):
        raise ValueError("Repetition inconsistent with the terminal anchor")
    assert (
        memoryview(records)[first * width : (len(a) - period) * width]
        == memoryview(records)[(first + period) * width :]
    )
    t = np.asarray(a[:first])
    cycle = np.asarray(a[first : first + period])
    # Validate every repeated positive, including the trailing partial period.
    rem = len(a) - first
    copies, trailing = divmod(rem, period)
    unique = first + period
    prefix = int(np.sum(t & 1))
    pc = int(np.sum(cycle & 1))
    assert (
        prefix + copies * pc + int(np.sum(cycle[:trailing] & 1))
        == out["total_positive"]
    )
    out.update(
        dict(
            transient_rows=first,
            period_rows=period,
            period_cohorts=period // c,
            full_copies=copies,
            trailing_rows=trailing,
            one_pass_rows=unique,
            one_pass_positive=prefix + pc,
            one_pass_rate_percent=100 * (prefix + pc) / unique,
            transient_positive=prefix,
            period_positive=pc,
            period_sha256=hashlib.sha256(
                memoryview(records)[first * width : unique * width]
            ).hexdigest(),
        )
    )
    return out


def main(path, dest):
    with zipfile.ZipFile(path) as z:
        counts = json.loads((dest / "archive-counts.json").read_text())
        rows = [detect(encode(z, x["N"], x["K"]), x["N"], x["K"]) for x in counts]
        assert all(
            a["rows"] == b["networks"] and a["total_positive"] == b["networks_with_MAA"]
            for a, b in zip(rows, counts, strict=True)
        )
    (dest / "archive-periods.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(
        [
            (r["N"], r["K"], r.get("period_cohorts"))
            for r in rows
            if r["last_eight_full_cohorts_seen_previously"]
        ]
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
