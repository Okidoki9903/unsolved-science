"""Independent numerical checks for NarayanaMatching.lean. Run: python check_rows.py (about one second)."""
import itertools
from math import comb


def row(n):
    return [comb(n, k) * comb(n, k - 1) // n for k in range(1, n + 1)]


def matchings(edges):
    """[m_0, m_1, ...] for a list of (a, b, multiplicity)."""
    res = {}

    def rec(i, used, k, weight):
        if i == len(edges):
            res[k] = res.get(k, 0) + weight
            return
        a, b, w = edges[i]
        rec(i + 1, used, k, weight)
        if not (used >> a & 1 or used >> b & 1):
            rec(i + 1, used | 1 << a | 1 << b, k + 1, weight * w)

    rec(0, 0, 0, 1)
    return [res[k] for k in sorted(res)]


# Rows 1 to 4 are the coronas of K_0 ... K_3; row 5 is missed by the corona and by the star of triangles.
def corona(m):
    return [(i, i + m, 1) for i in range(m)] + [(a, b, 1) for a, b in itertools.combinations(range(m), 2)]


for n in range(1, 5):
    assert matchings(corona(n - 1)) == row(n)
assert row(5) == [1, 10, 20, 10, 1]
assert matchings(corona(4)) == [1, 10, 21, 10, 1]
star = [(0, 1, 1)] + [e for i in (2, 4, 6) for e in ((0, i, 1), (0, i + 1, 1), (i, i + 1, 1))]
assert matchings(star) == [1, 10, 18, 10, 1]

# Row 5, exhaustively: m_4 = 1 and m_5 = 0 force 8 covered vertices with perfect matching (2i, 2i+1), and 6 more
# edges. Between two matching edges, two opposite cross edges would give a second perfect matching.
cross = [(0, 0), (1, 1), (0, 1), (1, 0)]
opts = [s for r in range(3) for s in itertools.combinations(cross, r)
        if not {(0, 0), (1, 1)} <= set(s) and not {(0, 1), (1, 0)} <= set(s)]
assert len(opts) == 9
pairs = list(itertools.combinations(range(4), 2))
seen = hits = 0
for choice in itertools.product(opts, repeat=6):
    if sum(map(len, choice)) != 6:
        continue
    seen += 1
    deg = [1] * 8
    for (i, j), s in zip(pairs, choice):
        for x, y in s:
            deg[2 * i + x] += 1
            deg[2 * j + y] += 1
    if comb(10, 2) - sum(comb(d, 2) for d in deg) != 20:
        continue
    e = [(2 * i, 2 * i + 1, 1) for i in range(4)]
    e += [(2 * i + x, 2 * j + y, 1) for (i, j), s in zip(pairs, choice) for x, y in s]
    hits += matchings(e) == row(5)
assert seen > 0 and hits == 0

# Scope: with parallel edges allowed, rows 5, 6 and 7 do occur (a pendant edge is added at every vertex).
multi = {
    5: {(0, 1): 2, (0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): 1},
    6: {(0, 2): 1, (0, 3): 1, (0, 4): 1, (1, 2): 1, (2, 3): 4, (3, 4): 2},
    7: {(0, 1): 5, (0, 3): 1, (0, 4): 2, (0, 5): 1, (1, 3): 1, (1, 4): 1, (1, 5): 2, (2, 3): 1, (3, 5): 1},
}
for n, h in multi.items():
    m = n - 1
    assert matchings([(i, i + m, 1) for i in range(m)] + [(a, b, w) for (a, b), w in h.items()]) == row(n)

print("rows 1-4 realized; row 5: 0 of", seen, "candidate graphs; multigraph examples for rows 5, 6, 7 confirmed")
