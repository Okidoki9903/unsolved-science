"""Independently sort actual irrational eigenvalues with quadratic-field signs."""

import csv
from functools import cmp_to_key
from math import isqrt
from pathlib import Path


def sign(a, b):
    """Sign of a+b*sqrt(2) for integer a,b, with no floating point arithmetic."""
    if a == 0:
        return (b > 0) - (b < 0)
    if b == 0 or (a > 0) == (b > 0):
        return (a > 0) - (a < 0)
    larger = (a * a > 2 * b * b)
    return (1 if a > 0 else -1) * (1 if larger else -1)


def direct_count(cutoff):
    scale = 100 * cutoff ** 2
    upper = (2 * cutoff + 1) * scale
    ordered = []
    for m in range(1, isqrt(cutoff + 1) + 1):
        for n in range(1, isqrt(cutoff + 1) + 1):
            a, b = (m * m + n * n) * scale, n * n
            if sign(2 * a - upper, 2 * b) < 0:
                ordered.append((a, b))
    ordered.sort(key=cmp_to_key(lambda a, b: sign(a[0] - b[0], a[1] - b[1])))
    assert all(sign(b[0] - a[0], b[1] - a[1]) > 0 for a, b in zip(ordered, ordered[1:]))
    gap_cut = 2 * cutoff
    small_gaps = sum(sign(b[0] - a[0] - gap_cut, b[1] - a[1]) < 0 for a, b in zip(ordered, ordered[1:]))
    return len(ordered), small_gaps


if __name__ == "__main__":
    path = Path(__file__).with_name("siddsg7-rectangle-gap-counts.csv")
    with path.open(newline="") as source:
        for row in csv.DictReader(source):
            cutoff = int(row["square_cutoff"])
            if cutoff > 10000:
                break
            states, gaps = direct_count(cutoff)
            assert states == int(row["states"]) and gaps == int(row["small_gaps"])
            print(f"R={cutoff}: {states} distinct irrational levels, {gaps} small gaps")
