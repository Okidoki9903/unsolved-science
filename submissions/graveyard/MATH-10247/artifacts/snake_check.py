"""Exact checker for snakes in the hypercube Q_n.

A snake is an induced path: the vertices are distinct, and two of them are adjacent in Q_n
if and only if they are consecutive on the path. Its length is the number of edges.

Input: text file with n on the first line and the vertices (integers) on the second.
Usage: python snake_check.py FILE [FILE ...]
"""
import sys


def check(n, v):
    """Return None if v is a snake in Q_n, otherwise a description of the problem."""
    if not v or any(x < 0 or x >= 1 << n for x in v):
        return "vertex out of range or empty path"
    pos = {x: i for i, x in enumerate(v)}
    if len(pos) != len(v):
        return "repeated vertex"
    for i, x in enumerate(v):
        found = sorted(pos[x ^ (1 << b)] for b in range(n) if x ^ (1 << b) in pos)
        expected = [j for j in (i - 1, i + 1) if 0 <= j < len(v)]
        if found != expected:
            return f"wrong adjacency at position {i}: {found} != {expected}"
    return None


def main():
    failures = 0
    for path in sys.argv[1:]:
        with open(path, encoding="ascii") as f:
            n = int(f.readline())
            v = [int(t) for t in f.readline().split()]
        error = check(n, v)
        failures += error is not None
        print(f"{path}: n={n} length={len(v) - 1} " + ("VALID" if error is None else "INVALID: " + error))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
