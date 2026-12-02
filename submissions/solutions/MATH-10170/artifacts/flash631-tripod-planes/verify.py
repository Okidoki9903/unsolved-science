#!/usr/bin/env python3
"""Check a packing of equal, positively oriented lattice tripods.

Input: one space-separated integer triple per nonempty line.
Coordinates of apexes must lie in [0,n)^3; the
three arms extend from each apex in the positive coordinate directions and may
extend outside that cube. No external code or libraries are required.

Definition: Ostergard and Pollanen, New Results on Tripod Packings,
Discrete & Computational Geometry 61 (2019), doi:10.1007/s00454-018-0012-2.
"""

import argparse
import hashlib
import itertools
import json
import re
import sys
from pathlib import Path


def two_comparable(a, b):
    """At least two coordinates are strictly ordered in the same direction."""
    return (sum(x < y for x, y in zip(a, b)) >= 2 or
            sum(x > y for x, y in zip(a, b)) >= 2)


def occupied_cells(apex, n):
    """Construct all 3n-2 cells, including the center exactly once."""
    x, y, z = apex
    cells = {(x, y, z)}
    for step in range(1, n):
        cells.add((x + step, y, z))
        cells.add((x, y + step, z))
        cells.add((x, y, z + step))
    return cells


def verify(n, apexes, expected_size=None, baseline_size=None):
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    if not isinstance(apexes, list) or not apexes:
        raise ValueError("apexes must be a nonempty array")
    for label, value in (("expected size", expected_size), ("baseline size", baseline_size)):
        if value is not None and (type(value) is not int or value < 0):
            raise ValueError(f"{label} must be a nonnegative integer")

    points = []
    for index, triple in enumerate(apexes):
        if not isinstance(triple, list) or len(triple) != 3:
            raise ValueError(f"apex {index} must be an array of exactly three integers")
        if any(type(value) is not int for value in triple):
            raise ValueError(f"apex {index} contains a non-integer coordinate")
        if any(value < 0 or value >= n for value in triple):
            raise ValueError(f"apex {index} is outside [0,{n})^3")
        points.append(tuple(triple))

    bad_pairs = []
    for i, j in itertools.combinations(range(len(points)), 2):
        if not two_comparable(points[i], points[j]):
            bad_pairs.append([i, j])

    owner = {}
    overlapping_cells = 0
    first_overlap = None
    for i, point in enumerate(points):
        cells = occupied_cells(point, n)
        if len(cells) != 3 * n - 2:
            raise RuntimeError("internal error: incorrect tripod cell count")
        for cell in sorted(cells):
            if cell in owner:
                overlapping_cells += 1
                if first_overlap is None:
                    first_overlap = {"cell": list(cell), "apex_indices": [owner[cell], i]}
            else:
                owner[cell] = i

    unique_count = len(set(points))
    expected_ok = expected_size is None or len(points) == expected_size
    verified = (unique_count == len(points) and not bad_pairs and
                overlapping_cells == 0 and expected_ok)
    report = {
        "verified": verified,
        "n": n,
        "apex_count": len(points),
        "unique_apex_count": unique_count,
        "pairs_checked": len(points) * (len(points) - 1) // 2,
        "noncomparable_pair_count": len(bad_pairs),
        "first_noncomparable_pair": bad_pairs[0] if bad_pairs else None,
        "cells_per_tripod": 3 * n - 2,
        "unique_occupied_cells": len(owner),
        "overlapping_cell_insertions": overlapping_cells,
        "first_overlap": first_overlap,
        "expected_size": expected_size,
        "expected_size_matches": expected_ok,
        "baseline_size": baseline_size,
        "gain_over_baseline": (len(points) - baseline_size if baseline_size is not None and verified else None),
    }
    return report


def parse_witness(raw):
    points = []
    for line_number, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        tokens = line.split()
        if not tokens:
            continue
        if len(tokens) != 3 or any(re.fullmatch(r"[+-]?[0-9]+", s) is None for s in tokens):
            raise ValueError(f"line {line_number} must contain exactly three decimal integers")
        points.append([int(token) for token in tokens])
    return points


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="side length of the apex cube")
    parser.add_argument("witness", type=Path, help="plain-text witness")
    parser.add_argument("--expected-size", type=int)
    parser.add_argument("--baseline", type=int, help="comparison count, independently supplied")
    args = parser.parse_args()
    try:
        raw = args.witness.read_bytes()
        apexes = parse_witness(raw)
        report = verify(args.n, apexes, args.expected_size, args.baseline)
        report["witness_sha256"] = hashlib.sha256(raw).hexdigest()
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0 if report["verified"] else 1
    except (OSError, UnicodeError, ValueError, TypeError) as exc:
        print(json.dumps({"verified": False, "error": str(exc)}, sort_keys=True))
        return 1


if __name__ == "__main__":
    sys.exit(main())
