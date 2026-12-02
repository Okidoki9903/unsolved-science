#!/usr/bin/env python3
"""Sanity checks for the D = 4 case-B normal forms used in d4_complete.py (pure Python, exact GF(P) ranks; integer
matrices, so 'full mod P' certifies the rational bound). (1) m = 3 tau-shift: comp(c0,c1,c2,c3) with y = e_2 has the
same index as comp(c0 - t c3, c1 - t, c2, c3). (2) Random integer case-B instances (m = 3, 4) never exceed 13, and the
generic-stratum bounds (11 for m = 4, 12 for m = 3) hold when the relevant s_b are nonzero."""
import random
P = 1000003
D = 4
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(D)) % P for j in range(D)] for i in range(D)]
def red(vecs):
    basis, pivs = [], []
    for v in vecs:
        v = [a % P for a in v]
        for b, pc in zip(basis, pivs):
            if v[pc]: f = v[pc]; v = [(a - f * c) % P for a, c in zip(v, b)]
        pc = next((i for i, a in enumerate(v) if a), None)
        if pc is None: continue
        inv = pow(v[pc], P - 2, P); v = [a * inv % P for a in v]
        for k, b in enumerate(basis):
            if b[pc]: f = b[pc]; basis[k] = [(a - f * c) % P for a, c in zip(b, v)]
        basis.append(v); pivs.append(pc)
    return basis
def index(A1, A2, nmax=30):
    basis = red([sum(A1, []), sum(A2, [])])
    for n in range(1, nmax + 1):
        if len(basis) == D * D: return n
        basis = red([sum(mm([b[i * D:(i + 1) * D] for i in range(D)], A), []) for b in basis for A in (A1, A2)])
    return None
def comp(c):
    A = [[0] * D for _ in range(D)]
    for a in range(D - 1): A[a + 1][a] = 1
    for k in range(D): A[k][D - 1] = -c[k] % P
    return A
def A2of(y): return [[(1 if i == 0 else 0) * y[j] for j in range(D)] for i in range(D)]
rng = random.Random(4); E2, E3 = (0, 0, 1, 0), (0, 0, 0, 1)
for _ in range(200):
    c = [rng.randint(-3, 3) for _ in range(4)]; t = rng.randint(-3, 3)
    assert index(comp(c), A2of(E2)) == index(comp((c[0] - t * c[3], c[1] - t, c[2], c[3])), A2of(E2)), c
print("m=3 tau-shift invariance: 200/200")
worst = {3: 0, 4: 0}
for _ in range(3000):
    c = [rng.randint(-3, 3) for _ in range(4)]
    for m, y in ((3, E2), (4, E3)):
        i = index(comp(c), A2of(y))
        if i is None: continue
        assert i <= 13, (m, c, i)
        worst[m] = max(worst[m], i)
        c0, c1, c2, c3 = c
        if m == 4 and c3 != 0 and c3 * c3 - c2 != 0 and -c3 ** 3 + 2 * c2 * c3 - c1 != 0: assert i <= 11, (c, i)
        if m == 3:
            s4 = -c2; s6 = -c2 * c3 * c3 + c2 * c2 + c3 * c1 - c0
            if s4 != 0 and s6 != 0: assert i <= 12, (c, i)
print("random D=4 case-B instances: max index", worst, "(bound 13); generic-stratum bounds hold")
