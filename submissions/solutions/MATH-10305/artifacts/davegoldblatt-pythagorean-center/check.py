from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt

BOUND = 250_000


def generate(bound):
    offsets = defaultdict(set)
    for r in range(2, isqrt(bound) + 1):
        for s in range(1, r):
            hyp = r*r + s*s
            if hyp > bound:
                break
            if (r-s) % 2 == 0 or gcd(r, s) != 1:
                continue
            delta = 4*r*s*(r*r-s*s)
            for scale in range(1, bound//hyp + 1):
                offsets[scale*hyp].add(scale*scale*delta)
    return offsets


def is_square(n):
    return n >= 0 and isqrt(n)**2 == n


def line_sums(grid):
    lines = list(grid) + list(zip(*grid))
    lines += [[grid[i][i] for i in range(3)], [grid[i][2-i] for i in range(3)]]
    return {sum(line) for line in lines}


known = [[373**2, 289**2, 565**2], [360721, 425**2, 23**2], [205**2, 527**2, 222121]]
assert line_sums(known) == {3*425**2}
assert sum(is_square(x) for row in known for x in row) == 7
offsets = generate(BOUND)
for m in range(1, 251):
    expected = {m*m-u*u for u in range(m) if is_square(2*m*m-u*u)}
    assert expected == offsets.get(m, set())
tested = 0
for m, deltas in offsets.items():
    for b, a in combinations(sorted(deltas), 2):
        if a == 2*b:
            continue
        tested += 1
        if a+b in deltas and a-b in deltas:
            raise AssertionError(f"Candidate at center {m}^2, offsets {a},{b}")
print(f"All m=1..{BOUND}; {tested} nondegenerate offset pairs; no square.")
