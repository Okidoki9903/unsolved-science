"""Literal undirected edge counts and independent star projections."""

from itertools import combinations
from nest import nesting


P49 = (15, 27, 39, 75, 87, 135, 183, 195)
P50 = (10, 12, 14, 16, 18, 20, 22, 24, 26, 27, 28, 30, 32, 33, 34, 38,
       39, 42, 44, 46, 52, 60, 94, 96, 98, 100, 102, 104, 106, 108, 110,
       116, 138, 140, 142, 146, 150, 154, 156, 158, 162, 166, 170, 172,
       174, 206, 228)


def check(v, h):
    counts = [[0] * (v*v) for _ in range(2)]
    seen = [set(), set()]
    rows = 0
    for row in nesting(v, h):
        assert len(row) == len(set(row)) == 5 and min(row) >= 0 and max(row) < v
        y, x, *leaves = row
        for layer, (center, terminals) in enumerate(((y, leaves), (x, [y, *leaves]))):
            if v >= 6 and h <= 2:
                seen[layer].add((center, *sorted(terminals)))
            for p in terminals:
                a, b = sorted((center, p))
                counts[layer][a*v+b] += 1
        rows += 1
    assert 2 * rows == h*v*(v-1)
    for i, expected in enumerate((3*h, 4*h)):
        if v >= 6 and h <= 2:
            assert len(seen[i]) == rows, (v, h, i)
        for a, b in combinations(range(v), 2):
            assert counts[i][a*v+b] == expected, (v, h, i, a, b)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python's -O option.")
    for label, orders, h in [(49, P49, 1), (50, P50, 2)]:
        total = sum(check(v, h) for v in orders)
        print(f"Problem {label} passed for {len(orders)} orders, {total} paired blocks.")
    for v, h in [(5, 1), (5, 2), (6, 2), (7, 1), (7, 2), (8, 2),
                 (9, 1), (9, 2), (15, 2), (25, 2), (45, 2), (46, 2),
                 (6, 4), (9, 3), (16, 4)]:
        print(f"v={v} h={h} passed with {check(v, h)} pairs.")
