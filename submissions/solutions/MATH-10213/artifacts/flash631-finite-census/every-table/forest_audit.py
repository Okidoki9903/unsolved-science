"""Reconstruct ordinary and hooked examples and reject damaged triples."""

from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from forest import build, flipped, inventory, shape, size
from check import bank

if not __debug__:
    raise SystemExit("Run forest_audit.py without -O so all independent assertions execute.")


def examples():
    tip = ()
    leaf = ((tip, tip),)
    fork = ((leaf, leaf),)
    full = ((fork, leaf), (tip, fork))
    path = tip
    for _ in range(9):
        path = ((tip, path),)
    return (full, path, fork)


def run(n):
    rows = bank(n)
    pieces = examples()
    blocks, optional, degree = build(rows, pieces)
    baseline = inventory(rows, blocks)
    expected = shape(blocks)
    k = sum(map(size, pieces))
    assert len(optional) >= n - len(pieces) - 3 * k
    label_sets = set()
    for length in range(5):
        for subset in combinations(optional[:4], length):
            altered = flipped(rows, blocks, subset)
            label_sets.add(inventory(rows, altered))
            assert shape(altered) == expected
    assert len(label_sets) == 16
    all_flips = flipped(rows, blocks, optional)
    after = inventory(rows, all_flips)
    assert len(after - baseline) == len(optional) and shape(all_flips) == expected
    damaged = list(blocks)
    damaged[0] = damaged[1]
    try:
        inventory(rows, damaged)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted corrupted row")
    return {"order": n, "off_hub_triangles": k, "root_vanes": len(pieces),
            "core_minimum_degree": degree, "independent_vane_flips": len(optional),
            "distinct_sets_on_four_optional_vanes": len(label_sets),
            "witness": [{"row": i, "triple": tri} for i, tri in enumerate(blocks)
                        if tri != (0, n + rows[i][0], n + rows[i][1])]}


if __name__ == "__main__":
    runs = []
    for n in (160, 161, 162, 163, 400, 401, 402, 403):
        try:
            runs.append({"status": "constructed", **run(n)})
        except ValueError as exc:
            runs.append({"order": n, "status": "greedy attempt failed", "reason": str(exc)})
            if n >= 400:
                raise
    print(json.dumps(runs, separators=(",", ":")))
