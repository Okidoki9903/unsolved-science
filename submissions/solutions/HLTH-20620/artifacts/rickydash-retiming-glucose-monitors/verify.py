"""Independent time joins and CDF-integral calculation for the primary retiming result."""

from collections import defaultdict, Counter
import csv
from datetime import datetime
import io
from itertools import permutations
import json
import math
from pathlib import Path
import re
import sys
from zipfile import ZipFile

import numpy as np

FIELDS = (
    "synchronous_mad",
    "sorting_floor",
    "threshold_low_mismatch",
    "threshold_low_floor",
    "threshold_high_mismatch",
    "threshold_high_floor",
)


def cdf_integral(a, b):
    vals = np.unique(np.concatenate((a, b)))[:-1]
    if not len(vals):
        return 0.0
    grid = np.r_[vals, max(max(a), max(b))]
    fa = np.searchsorted(np.sort(a), vals, side="right")
    fb = np.searchsorted(np.sort(b), vals, side="right")
    return float(np.dot(abs(fa - fb), np.diff(grid)) / len(a))


def solve(a, b):
    out = [float(np.mean(abs(a - b))), cdf_integral(a, b)]
    for cmp, cut in ((np.less, 70), (np.greater, 180)):
        v, w = cmp(a, cut), cmp(b, cut)
        aonly = int(np.sum(v & ~w))
        bonly = int(np.sum(w & ~v))
        out.extend([(aonly + bonly) / len(a), abs(aonly - bonly) / len(a)])
    return out


def verify(src, results):
    d = json.loads((results / "results.json").read_text())["main"]
    people = []
    corrected = []
    total_pairs = 0
    total_days = 0
    examples = 0
    with ZipFile(src) as z:
        for path in sorted(
            n
            for n in z.namelist()
            if re.fullmatch(r"CGMacros/CGMacros-\d{3}/CGMacros-\d{3}\.csv", n)
        ):
            days = defaultdict(dict)
            with z.open(path) as f:
                for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
                    stamp = datetime.fromisoformat(row["Timestamp"])
                    fields = [row["Libre GL"], row["Dexcom GL"]]
                    vals = tuple(
                        float(x)
                        if x.strip().lower() not in ("", "nan", "na", "n/a")
                        else None
                        for x in fields
                    )
                    entry = days[stamp.date()]
                    if stamp in entry and entry[stamp] != vals:
                        entry[stamp] = None
                    else:
                        entry[stamp] = vals
            blocks = []
            for date, entries in sorted(days.items()):
                pairs = [
                    v
                    for v in entries.values()
                    if v is not None
                    and all(x is not None and math.isfinite(x) for x in v)
                ]
                if len(pairs) >= 720:
                    blocks.append(np.array(pairs).T)
            if len(blocks) < 4:
                continue
            offset = np.median(blocks[0][1] - blocks[0][0])
            costs = []
            after = []
            for a, b in blocks[1:]:
                costs.append(solve(a, b))
                after.append(solve(a + offset, b))
                total_days += 1
                total_pairs += len(a)
                if examples < 45:
                    small_a = a[1:7]
                    small_b = b[1:7][::-1]
                    smallest = (
                        min(
                            sum(abs(x - y) for x, y in zip(small_a, seq))
                            for seq in permutations(small_b)
                        )
                        / 6
                    )
                    assert abs(smallest - cdf_integral(small_a, small_b)) < 1e-8
                    examples += 1
            people.append(np.mean(costs, axis=0))
            corrected.append(np.mean(after, axis=0))
    assert (len(people), total_days, total_pairs) == (
        d["participants"],
        d["evaluation_days"],
        d["evaluation_pairs"],
    )
    for arm, values in [("raw", people), ("offset_corrected", corrected)]:
        aggregate = np.mean(values, axis=0)
        for key, x in zip(FIELDS, aggregate, strict=True):
            if abs(x - d[arm][key]) > 1e-9:
                raise ValueError((arm, key, x, d[arm][key]))
    print(
        f"Verified {len(people)} people, {total_days} days, {total_pairs} paired minutes, both offsets, six metrics, and {examples} exhaustive six-point assignments."
    )


if __name__ == "__main__":
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
