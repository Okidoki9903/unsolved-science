#!/usr/bin/env python3
"""Count flip opportunities in a Z-format scheme: pairs of terms whose factors in the same
slot are proportional (over Q, i.e. equal up to a nonzero scalar; ternary factors -> +-equal).
Also checks the scheme exactly over Z. Standard library only.
Usage: python count_flips.py scheme.txt"""
import sys
from collections import Counter, defaultdict

lines = [l.split() for l in open(sys.argv[1]) if l.strip()]
assert lines[0][0] == "Z"
m, k, n, r = map(int, lines[0][1:])
terms = [[int(x, 16) for x in l] for l in lines[1:]]
assert len(terms) == r


def vec(p, q, size):
    return tuple((p >> i & 1) - (q >> i & 1) for i in range(size))


def canon(v):
    for x in v:
        if x:
            return v if x > 0 else tuple(-y for y in v)
    return v


sizes = (m * k, k * n, m * n)
facs = [[vec(t[2 * s], t[2 * s + 1], sizes[s]) for s in range(3)] for t in terms]

# exact check over Z
acc = defaultdict(int)
for U, V, W in facs:
    for a, x in enumerate(U):
        if x:
            for b, y in enumerate(V):
                if y:
                    for c, z in enumerate(W):
                        if z:
                            acc[(a, b, c)] += x * y * z
ok = True
for a in range(m * k):
    for b in range(k * n):
        for c in range(m * n):
            i, j = divmod(a, k)
            jj, l = divmod(b, n)
            ii, ll = divmod(c, n)
            if acc.get((a, b, c), 0) != int(i == ii and j == jj and l == ll):
                ok = False
print(f"<{m},{k},{n}> rank {r}: exact over Z: {ok}")
total = 0
for s in range(3):
    cnt = Counter(canon(f[s]) for f in facs)
    pairs = sum(c * (c - 1) // 2 for c in cnt.values())
    total += pairs
    print(f"slot {'UVW'[s]}: {pairs} proportional term pairs, {sum(1 for c in cnt.values() if c > 1)} shared factors")
print(f"total flip pairs: {total} of {r * (r - 1) // 2 * 3} (term pair, slot) combinations")
