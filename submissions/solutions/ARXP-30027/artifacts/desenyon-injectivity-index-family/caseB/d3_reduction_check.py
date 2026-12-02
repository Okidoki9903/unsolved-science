#!/usr/bin/env python3
"""Sanity check of the D = 3 case-B reduction (Theorem 6): for random rational (A1 general, A2 = x y^T rank one) in
case B, the exact index equals the index of its normal form I(beta) / II(gamma) / II'. Exact arithmetic over Q
(fractions); index = least n with span of all length-n words = M_3. Usage: python d3_reduction_check.py [trials]"""
import random, sys
from fractions import Fraction as Fr
D = 3
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(D)) for j in range(D)] for i in range(D)]
def rank(vecs):
    rows = [v[:] for v in vecs]; r = 0
    for c in range(D * D):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r, rows[:r]
def index(A1, A2, nmax=12):
    basis = [sum(A1, []), sum(A2, [])]; _, basis = rank(basis)
    for n in range(1, nmax + 1):
        if len(basis) == D * D: return n
        new = []
        for b in basis:
            B = [b[i * D:(i + 1) * D] for i in range(D)]
            new += [sum(mul(B, A1), []), sum(mul(B, A2), [])]
        _, basis = rank(new)
    return None
def comp(c):
    A = [[Fr(0)] * D for _ in range(D)]
    for a in range(D - 1): A[a + 1][a] = Fr(1)
    for k in range(D): A[k][D - 1] = -Fr(c[k])
    return A
def outer(x, y): return [[Fr(x[i]) * Fr(y[j]) for j in range(D)] for i in range(D)]
def cbrt_rational(v):
    for num in range(1, 40):
        for den in range(1, 40):
            for s in (1, -1):
                if Fr(s * num, den) ** 3 == v: return Fr(s * num, den)
    return None
rng = random.Random(5); trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300; checked = 0
while checked < trials:
    m = rng.choice((2, 3))
    c = [Fr(rng.randint(-3, 3)) for _ in range(D)]
    if m == 2:
        kappa = c[0] - c[1] * c[2]
        a3 = 1 / kappa if kappa else None
        alpha = cbrt_rational(a3) if a3 else None
        if alpha is None: continue                     # keep alpha rational so that the normal form is exact
        nf = (comp((1, 0, c[2] * alpha)), outer((1, 0, 0), (0, 1, 0)))
        y = (0, 1, 0)
    else:
        y = (0, 0, 1)
        if c[2] != 0: nf = (comp((0, c[1] / c[2] ** 2, 1)), outer((1, 0, 0), y))
        elif c[1] != 0:
            continue                                   # point II' needs sqrt(c1); covered by d3_complete directly
        else: nf = None
    # random similarity to make the instance look general
    while True:
        P = [[Fr(rng.randint(-2, 2)) for _ in range(D)] for _ in range(D)]
        det = (P[0][0] * (P[1][1] * P[2][2] - P[1][2] * P[2][1]) - P[0][1] * (P[1][0] * P[2][2] - P[1][2] * P[2][0])
               + P[0][2] * (P[1][0] * P[2][1] - P[1][1] * P[2][0]))
        if det: break
    # P^{-1} via adjugate
    adj = [[(P[(j + 1) % 3][(i + 1) % 3] * P[(j + 2) % 3][(i + 2) % 3] - P[(j + 1) % 3][(i + 2) % 3] * P[(j + 2) % 3][(i + 1) % 3]) / det
            for j in range(D)] for i in range(D)]
    A1 = mul(mul(P, comp(c)), adj); A2 = mul(mul(P, outer((1, 0, 0), y)), adj)
    i_gen = index(A1, A2)
    i_nf = index(*nf) if nf else None
    assert i_gen == i_nf, (m, c, i_gen, i_nf)
    assert i_gen is None or i_gen <= 7
    checked += 1
print(f"{checked} random case-B instances: index equals that of the normal form, and is <= 7 when normal")
