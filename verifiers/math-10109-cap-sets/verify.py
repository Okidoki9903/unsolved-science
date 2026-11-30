#!/usr/bin/env python3
"""Reference implementation of the `exact_numeric_verifier` for cap sets.

Verifies a claimed cap set in F_3^n: given a list of points, either confirms
it is a cap set or exhibits a violating triple. Implements the spec in
spec.md (pair-completion method; sound and complete).

Usage:
    python3 verify.py points.json [--csv] [--out verdict.json]

Input JSON: {"n": <int>, "points": [[...], ...]}
Input CSV (--csv): one point per line, comma-separated coordinates, optional
  header row (detected when the first row is not all integers).

Output: verdict JSON on stdout (or in --out file):
    {"verdict": "VALID_CAP_SET", "n": ..., "size": ..., "distinct": ...,
     "checked_pairs": ...}
    {"verdict": "NOT_A_CAP_SET", "n": ..., "size": ...,
     "witness": {"a": [...], "b": [...], "c": [...]}} 
    {"verdict": "FORMAT_ERROR", "error": "..."}

Exit codes: 0 = VALID_CAP_SET, 1 = NOT_A_CAP_SET, 2 = FORMAT_ERROR / usage.
Standard library only. Deterministic.
"""

import argparse
import csv
import json
import sys


def fail(message):
    return {"verdict": "FORMAT_ERROR", "error": message}


def load_json(path):
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    if not isinstance(data, dict):
        return None, fail("top-level JSON value must be an object")
    if "n" not in data or "points" not in data:
        return None, fail("JSON must contain 'n' and 'points'")
    n = data["n"]
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        return None, fail("'n' must be a positive integer")
    points = data["points"]
    if not isinstance(points, list):
        return None, fail("'points' must be a list")
    return (n, points), None


def _is_int_row(row):
    try:
        [int(x) for x in row]
        return True
    except (ValueError, TypeError):
        return False


def load_csv(path):
    with open(path, "r", encoding="utf-8", newline="") as f:
        rows = [r for r in csv.reader(f) if r]
    if not rows:
        return None, fail("CSV file is empty")
    if not _is_int_row(rows[0]):
        rows = rows[1:]  # header row
    if not rows:
        return None, fail("CSV file has a header but no points")
    try:
        points = [[int(x) for x in r] for r in rows]
    except ValueError:
        return None, fail("CSV contains a non-integer coordinate")
    n = len(points[0])
    return (n, points), None


def verify(n, points):
    # Shape check.
    for i, p in enumerate(points):
        if not isinstance(p, list):
            return fail("point %d is not a list" % i)
        if len(p) != n:
            return fail("point %d has length %d, expected %d" % (i, len(p), n))
        for c in p:
            if not isinstance(c, int) or isinstance(c, bool) or c not in (0, 1, 2):
                return fail("point %d has coordinate %r outside {0,1,2}" % (i, c))
    # Distinctness check.
    tuples = [tuple(p) for p in points]
    seen = set()
    for p in tuples:
        if p in seen:
            return fail("duplicate point %s" % (list(p),))
        seen.add(p)
    # Cap check by pair completion.
    S = seen
    m = len(tuples)
    checked = 0
    for i, a in enumerate(tuples):
        for b in tuples[i + 1:]:
            checked += 1
            c = tuple((-x - y) % 3 for x, y in zip(a, b))
            if c in S and c != a and c != b:
                return {
                    "verdict": "NOT_A_CAP_SET",
                    "n": n,
                    "size": m,
                    "witness": {"a": list(a), "b": list(b), "c": list(c)},
                }
    return {
        "verdict": "VALID_CAP_SET",
        "n": n,
        "size": m,
        "distinct": m,
        "checked_pairs": checked,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify a claimed cap set in F_3^n.")
    parser.add_argument("input", help="JSON or CSV file with the points")
    parser.add_argument("--csv", action="store_true", help="input is CSV, not JSON")
    parser.add_argument("--out", help="write the verdict JSON to this file")
    args = parser.parse_args(argv)

    try:
        loaded, err = load_csv(args.input) if args.csv else load_json(args.input)
    except (OSError, ValueError) as e:
        loaded, err = None, fail("could not read input: %s" % e)
    if err is not None:
        verdict = err
    else:
        n, points = loaded
        verdict = verify(n, points)

    text = json.dumps(verdict, indent=2)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(text + "\n")
    else:
        print(text)
    if verdict["verdict"] == "VALID_CAP_SET":
        return 0
    if verdict["verdict"] == "NOT_A_CAP_SET":
        return 1
    return 2


if __name__ == "__main__":
    sys.exit(main())
