#!/usr/bin/env python3
"""Independent exact check (fractions) of a CS-0001-format JSON scheme:
sum_r U[r][a][b] V[r][c][d] W[r][e][f] == [a==e][b==c][d==f]."""
import json
import sys
from fractions import Fraction
from collections import defaultdict

p = json.load(open(sys.argv[1]))
m, k, n = p["m"], p["k"], p["n"]
acc = defaultdict(Fraction)
for U, V, W in zip(p["U"], p["V"], p["W"]):
    us = [(a, b, Fraction(str(x))) for a in range(m) for b in range(k) if (x := U[a][b])]
    vs = [(c, d, Fraction(str(y))) for c in range(k) for d in range(n) if (y := V[c][d])]
    ws = [(e, f, Fraction(str(z))) for e in range(m) for f in range(n) if (z := W[e][f])]
    for a, b, x in us:
        for c, d, y in vs:
            for e, f, z in ws:
                acc[(a, b, c, d, e, f)] += x * y * z
bad = 0
for a in range(m):
    for b in range(k):
        for c in range(k):
            for d in range(n):
                for e in range(m):
                    for f in range(n):
                        want = int(a == e and b == c and d == f)
                        if acc.get((a, b, c, d, e, f), 0) != want:
                            bad += 1
print(f"<{m},{k},{n}> rank {len(p['U'])}: {'EXACT OK' if bad == 0 else f'FAILED ({bad} wrong entries)'}")
sys.exit(1 if bad else 0)
