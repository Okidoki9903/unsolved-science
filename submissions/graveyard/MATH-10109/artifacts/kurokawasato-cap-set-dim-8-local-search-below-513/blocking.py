"""How far a cap in AG(n,3) is from a larger one by exchanges. Standard library only.

For every point p outside the cap C, count the pairs {x, y} of C with x + y + p = 0 (mod 3), i.e. the lines through p
that meet C twice. These pairs are disjoint (each x has exactly one partner, -x - p), so a cap containing p must miss at
least one point from each of them. If every outside point has count >= m, a cap C' with |C'| > |C| must remove at least
m points of C and add at least m + 1, so it differs from C in at least 2m + 1 points.

  python3 -I blocking.py n8_size512.txt

The input has one point per line, n digits from 0 to 2 with any separators, e.g. "[1, 1, 1, 1, 1, 1, 1, 1]" as in
FunSearch's cap_set/n8_size512.txt.
"""
import sys
from collections import Counter


def read_cap(path):
    pts = ["".join(ch for ch in ln if ch.isdigit()) for ln in open(path)]
    pts = [p for p in pts if p]
    n = len(pts[0])
    if any(len(p) != n or set(p) - set("012") for p in pts):
        raise ValueError("every line must be %d digits from 0 to 2" % n)
    cap = {tuple(int(c) for c in p) for p in pts}
    if len(cap) != len(pts):
        raise ValueError("points must be distinct")
    return n, cap


def third(x, y):
    return tuple((-a - b) % 3 for a, b in zip(x, y))


def main(path):
    n, cap = read_cap(path)
    pts = sorted(cap)
    blocked = Counter()
    for i, x in enumerate(pts):
        for y in pts[i + 1:]:
            z = third(x, y)
            if z in cap:
                raise ValueError("not a cap: %s %s %s are on a line" % (x, y, z))
            blocked[z] += 1
    outside = 3 ** n - len(cap)
    hist = Counter(blocked[p] for p in blocked)
    hist[0] = outside - len(blocked)
    m = min(k for k, v in hist.items() if v)
    print("dimension %d, cap of %d points, %d points outside" % (n, len(cap), outside))
    print("outside points by number of disjoint cap pairs on a line through them:")
    for k in sorted(hist):
        if hist[k]:
            print("  %3d pairs: %5d points" % (k, hist[k]))
    print("every outside point is blocked by at least %d pairs: a larger cap differs from this one in at least %d points"
          % (m, 2 * m + 1))


if __name__ == "__main__":
    main(sys.argv[1])
