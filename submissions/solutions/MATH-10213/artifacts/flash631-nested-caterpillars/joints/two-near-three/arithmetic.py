"""Symbolic failures of the complete two-pass O'Keefe tip choice."""

from pathlib import Path
from runpy import run_path

import z3


LAYOUT = run_path(str(Path(__file__).with_name("geometry.py")))["Layout"]


def fails(geometry, cap, tag):
    s, n = geometry.s, geometry.n
    i, j = z3.Ints(f"i_{tag} j_{tag}")
    safe_left = geometry.moves_left(2 * s - 1)
    # These indices are in the actually retained prefix.
    pins = [z3.IntVal(0), 2 * s - 1]
    if geometry.mode != "F":
        pins.append(2 * s)
    if geometry.mode != "C":
        pins.append(geometry.length - 1)
    additions, failure = [], []
    if cap is not None:
        anchor_mode, shape = cap
        l, r, _, _, p = geometry.raw(geometry.length - 1)
        prev_left = geometry.moves_left(n - 3)
        repeat = prev_left == geometry.moves_left(n - 2)
        old, other = z3.If(prev_left, r, l), z3.If(prev_left, l, r)
        if anchor_mode:
            failure.append(repeat)
            anchor = p
            if geometry.mode == "C":
                pins.append(geometry.length - 1)
        else:
            anchor = z3.If(repeat, old, other)
        w, g, _ = geometry.data(geometry.remove)
        points = (z3.IntVal(0), g if shape < 3 else w - g, w)
        additions = [anchor + x - points[shape % 3] for k, x in enumerate(points) if k != shape % 3]
    reserved = [geometry.raw(idx)[-1] for idx in pins] + additions
    bands = [(z3.IntVal(0), z3.IntVal(0)), (z3.IntVal(1), 2 * s - 1)]
    # Width drops of one inside each such interval visit a contiguous rail on either side.
    if geometry.mode == "C":
        bands.append((2 * s, n - 2))
    else:
        bands.extend(((2 * s, geometry.length - 2), (geometry.length - 1, geometry.length - 1)))
    intervals = []
    for first, last in bands:
        l, r, *_ = geometry.raw(first)
        ll, rr, *_ = geometry.raw(last)
        intervals.extend(((l, ll), (rr, r)))

    def rail(v):
        return z3.Or(*(z3.And(lo <= v, v <= hi) for lo, hi in intervals))

    def blockage(v):
        return z3.Or(rail(v), v == geometry.top - 1, *(v == z for z in reserved))

    failure.append(z3.Not(z3.Distinct(*reserved)))
    failure.extend(z3.Or(v < 0, v > geometry.top, v == geometry.top - 1, rail(v)) for v in reserved)

    def early(row):
        return z3.And(1 <= row, row <= 2 * s - 2)

    def late(row):
        start = 2 * s if geometry.mode == "F" else 2 * s + 1
        stop = geometry.length - int(geometry.mode != "C" or cap is not None and cap[0])
        return z3.And(start <= row, row < stop)

    def tips(row):
        l, r, gap, *_ = geometry.raw(row)
        return z3.If(safe_left, l + gap, r - gap), z3.If(safe_left, r - gap, l + gap)

    p, q = tips(i)
    u, v = tips(j)
    failure.append(z3.And(z3.Or(early(i), late(i)), blockage(p), blockage(q)))
    failure.append(z3.And(early(i), late(j), q == v, blockage(p), blockage(u)))
    return z3.Or(*failure)
