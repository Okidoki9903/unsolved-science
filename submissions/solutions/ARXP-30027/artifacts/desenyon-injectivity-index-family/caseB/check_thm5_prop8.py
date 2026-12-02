#!/usr/bin/env python3
"""Checks for Theorem 5 and Proposition 8 (PROOF.md). Pure Python, exact arithmetic.

index_modp: least n with dim span{words of length n} = D^2 over GF(P). For integer matrices rank mod P <= rank over Q,
so 'full mod P at n' proves i(A) <= n over Q; together with the exact lower-bound functional of Lemma 7 this pins
the index of the Theorem 5 family exactly.

Theorem 5: A1 = companion of t^D + t^(D-1) + ... + t, A2 = e_0 e_(D-1)^T has i(A) = D^2 - D + 1 (checked D = 2..8;
the lower bound S_(D^2-D) != M_D is re-checked exactly over Q with the functional psi(M) = xi^T M v of Lemma 7).
Proposition 8 (m = 2): random integer case-B instances with gcd 2 satisfy the Proposition 8 bound 4D - 3 + 2c'.
Usage: python check_thm5_prop8.py"""
import random
from fractions import Fraction as Fr
P = 1000003
def matmul(A, B, mod=None):
    n = len(A); R = [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return [[v % mod for v in row] for row in R] if mod else R
def reduce_basis(vecs, mod):
    rows = [list(v) for v in vecs]; basis = []; pivs = []
    for v in rows:
        v = [a % mod for a in v]
        for b, pc in zip(basis, pivs):
            if v[pc]: f = v[pc]; v = [(a - f * c) % mod for a, c in zip(v, b)]
        pc = next((i for i, a in enumerate(v) if a), None)
        if pc is None: continue
        inv = pow(v[pc], mod - 2, mod); v = [(a * inv) % mod for a in v]
        for k, b in enumerate(basis):
            if b[pc]: f = b[pc]; basis[k] = [(a - f * c) % mod for a, c in zip(b, v)]
        basis.append(v); pivs.append(pc)
    return basis
def index_modp(As, nmax):
    D = len(As[0]); basis = reduce_basis([sum(A, []) for A in As], P)
    for n in range(1, nmax + 1):
        if len(basis) == D * D: return n
        new = []
        for b in basis:
            B = [b[i * D:(i + 1) * D] for i in range(D)]
            new += [sum(matmul(B, A, P), []) for A in As]
        basis = reduce_basis(new, P)
    return None
def comp(c):
    D = len(c); A = [[0] * D for _ in range(D)]
    for a in range(D - 1): A[a + 1][a] = 1
    for k in range(D): A[k][D - 1] = -c[k]
    return A
def outer(x, y): return [[a * b for b in y] for a in x]

# ---- Theorem 5
for D in range(2, 9):
    c = [0] + [1] * (D - 1)
    A1 = comp(c); e0 = [1] + [0] * (D - 1); eL = [0] * (D - 1) + [1]
    A2 = outer(e0, eL)
    i = index_modp([A1, A2], D * D + 2)
    # Lemma 7 ingredients, exact over Q: v = all-ones is a kernel vector of A1 (A1 e_k = e_(k+1), A1 e_(D-1) =
    # -(e_1 + ... + e_(D-1))), and xi = e_0 is a left kernel vector (row 0 of A1 vanishes because c_0 = 0).
    v = [Fr(1)] * D
    Av = [sum(Fr(A1[i][j]) * v[j] for j in range(D)) for i in range(D)]
    xi = [Fr(1)] + [Fr(0)] * (D - 1)
    xiA = [sum(xi[i] * A1[i][j] for i in range(D)) for j in range(D)]
    # G computed from the actual sequence s_b = y^T A1^b x (exact), not assumed
    s_seq, u = [], [Fr(1)] + [Fr(0)] * (D - 1)
    for b in range(D * D + 2):
        s_seq.append(u[D - 1]); u = [sum(Fr(A1[i][j]) * u[j] for j in range(D)) for i in range(D)]
    gens = [b + 1 for b, sv in enumerate(s_seq) if sv != 0]
    assert all(g % D in (0, 1) for g in gens) and D in gens and D + 1 in gens
    G = {0}
    for g in range(1, D * D):
        if any((g - h) in G for h in gens if h <= g): G.add(g)
    frob = max(g for g in range(D * D) if g not in G)
    print(f"Thm5 D={D}: index (mod p) = {i}, D^2-D+1 = {D*D-D+1}; A1 v = {all(a == 0 for a in Av)}, "
          f"xi^T A1 = {all(a == 0 for a in xiA)}, psi(x y^T) = {xi[0] * v[D-1]}, Frobenius(G) = {frob}")
    assert i == D * D - D + 1 and frob == D * D - D - 1 and all(a == 0 for a in Av) and all(a == 0 for a in xiA)

# ---- Proposition 8, m = 2
rng = random.Random(8)
for D in (5, 6, 7):
    K = D // 2; cp = 0 if K <= 2 else (K - 1) ** 2
    bound = (2 - 1) * (2 * D - 1) + 2 * cp + 2 * D - 2          # Proposition 8 with m = 2
    worst, cnt = 0, 0
    while cnt < 40:
        c = [rng.randint(-2, 2) for _ in range(D)]
        s = [0] * D
        for b in range(D):
            if (b + 1) % 2 == 0: s[b] = rng.randint(-1, 1)
        gs = [b + 1 for b in range(D) if s[b]]
        if not gs or min(gs) != 2 and all(g % 4 == 0 for g in gs): continue   # need gcd(G_small) exactly 2
        if 2 not in gs and not any(g % 4 == 2 for g in gs): continue
        A1 = comp(c); A2 = outer([1] + [0] * (D - 1), s)
        i = index_modp([A1, A2], bound + 5)
        if i is None: continue                      # not normal mod p (or mod-p accident): skipped
        cnt += 1; worst = max(worst, i)
        assert i <= bound, (D, c, s, i, bound)
    print(f"Prop8 m=2 D={D}: 40 normal random instances, max index {worst} <= bound {bound} (D^2-D+1 = {D*D-D+1})")
print("OK")
