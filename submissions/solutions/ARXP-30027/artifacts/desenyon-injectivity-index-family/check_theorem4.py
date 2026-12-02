#!/usr/bin/env python3
"""Machine checks for Theorem 4 (general A1, rank-one A2 = x y^T, small generators with gcd 1 => i(A) <= D^2-D+1).

(1) Filtration lemma, exactly over Q: with u_a = A1^a x, w_c = (A1^T)^c y cyclic, F_j = span{u_a w_c^T : a, c < D,
    a + c <= j}, V_j = span{u_a w_c^T : a + c = j} (all a, c >= 0): V_j is inside F_j and V_j + F_{j-1} = F_j.
(2) The bound itself on random NON-nilpotent integer instances in the theorem's class: S_n = M_D at n = D^2-D+1,
    checked over GF(p). This is rigorous for integer matrices: rank over GF(p) <= rank over Q, so full mod p implies full.
(3) Negative control: a nilpotent instance with G = {D} (gcd D) must NOT be normal.
Usage: python3 check_theorem4.py D trials seed"""
import math, random, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr

P = 32749


def mm(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mv(A, v):
    return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]


def tr(A):
    return [list(r) for r in zip(*A)]


def rank_q(rows):
    M = [[Fr(v) for v in r] for r in rows]; r = 0
    if not M:
        return 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def rref_p(rows, p=P):
    M = [[v % p for v in r] for r in rows]; out = []; r = 0
    if not M:
        return M
    for c in range(len(M[0])):
        q = next((i for i in range(r, len(M)) if M[i][c]), None)
        if q is None:
            continue
        M[r], M[q] = M[q], M[r]
        inv = pow(M[r][c], p - 2, p); M[r] = [v * inv % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return M[:r]


def index_p(As, D, nmax, p=P):
    B = rref_p([[v for row in A for v in row] for A in As], p)
    for n in range(1, nmax + 1):
        if len(B) == D * D:
            return n
        W = [[v for row in mm(A, [b[i * D:(i + 1) * D] for i in range(D)]) for v in row] for A in As for b in B]
        B = rref_p(W, p)
    return None


def outer(u, w):
    return [ui * wj for ui in u for wj in w]


def krylov(A, v, k):
    out = [v]
    for _ in range(k - 1):
        out.append(mv(A, out[-1]))
    return out


def instance(D, rng):
    while True:
        A1 = [[rng.randint(-2, 2) for _ in range(D)] for _ in range(D)]
        x = [rng.randint(-2, 2) for _ in range(D)]; y = [rng.randint(-2, 2) for _ in range(D)]
        U = krylov(A1, x, D); W = krylov(tr(A1), y, D)
        if rank_q(U) < D or rank_q(W) < D:
            continue
        Ak = A1; nil = True
        for _ in range(D - 1):
            Ak = mm(Ak, A1)
        if any(v for r in Ak for v in r):
            nil = False
        if nil:
            continue
        s = [sum(yi * ui for yi, ui in zip(y, u)) for u in U]
        gens = [b + 1 for b in range(D) if s[b] != 0]
        g = 0
        for v in gens:
            g = math.gcd(g, v)
        if g == 1:
            return A1, x, y


def check_lemma(A1, x, y, D):
    U = krylov(A1, x, 3 * D); W = krylov(tr(A1), y, 3 * D)
    for j in range(2 * D - 1):
        F_j = [outer(U[a], W[c]) for a in range(D) for c in range(D) if a + c <= j]
        F_jm = [outer(U[a], W[c]) for a in range(D) for c in range(D) if a + c <= j - 1]
        V_j = [outer(U[a], W[j - a]) for a in range(j + 1)]
        if rank_q(F_j + V_j) != rank_q(F_j):          # V_j inside F_j
            return False
        if rank_q(F_jm + V_j) != rank_q(F_j):         # V_j + F_{j-1} = F_j
            return False
    return rank_q([outer(U[a], W[c]) for a in range(D) for c in range(D)]) == D * D


if __name__ == "__main__":
    D, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed); n0 = D * D - D + 1; worst = 0; lemma_ok = 0
    for _ in range(trials):
        A1, x, y = instance(D, rng)
        lemma_ok += check_lemma(A1, x, y, D)
        A2 = [[xi * yj for yj in y] for xi in x]
        i = index_p([A1, A2], D, n0)
        if i is None:
            print("VIOLATION (or mod-p artifact, recheck over Q):", A1, x, y); sys.exit(1)
        worst = max(worst, i)
    # negative control: nilpotent shift with A2 = e_0 e_{D-1}^T has G = {D}: never normal
    N = [[1 if i == j + 1 else 0 for j in range(D)] for i in range(D)]
    E = [[1 if (i, j) == (0, D - 1) else 0 for j in range(D)] for i in range(D)]
    ctrl = index_p([N, E], D, D ** 3)
    print(f"D={D}: filtration lemma exact on {lemma_ok}/{trials} instances; all {trials} non-nilpotent instances with "
          f"gcd(small G)=1 have i(A) <= {n0} (max seen {worst}); control (gcd D) normal? {ctrl is not None}")
    sys.exit(0 if lemma_ok == trials and ctrl is None else 1)
