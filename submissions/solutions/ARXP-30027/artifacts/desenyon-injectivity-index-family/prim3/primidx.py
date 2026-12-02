#!/usr/bin/env python3
"""Exact primitivity index of a CP map T(X) = sum_i A_i X A_i^dagger on M_3 with integer Kraus operators.
p(T) = least n such that T^n(v v^*) > 0 for every v != 0, i.e. such that S_n^perp (trace pairing) contains no
rank-one matrix over C, where S_n = span of all words of length n. Rank-one test over C: if dim S_n^perp >= 5 a
rank-one exists (projective dimension count against the Segre variety P^2 x P^2, dim 4, in P^8); otherwise the
2x2 minors of a generic element of S_n^perp are tested for a nontrivial common zero by a Groebner basis over Q
(the homogeneous ideal is zero-dimensional iff the only solution is 0)."""
from fractions import Fraction as Fr
import sympy as sp
D = 3

def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(D)) for j in range(D)] for i in range(D)]

def rref(vecs):
    rows = [[Fr(x) for x in v] for v in vecs]; basis, piv = [], []
    for v in rows:
        for b, pc in zip(basis, piv):
            if v[pc]: f = v[pc]; v = [a - f * c for a, c in zip(v, b)]
        pc = next((i for i, a in enumerate(v) if a), None)
        if pc is None: continue
        v = [a / v[pc] for a in v]
        for k, b in enumerate(basis):
            if b[pc]: f = b[pc]; basis[k] = [a - f * c for a, c in zip(b, v)]
        basis.append(v); piv.append(pc)
    return basis, piv

def perp(basis, piv):
    """basis of {X : sum_ij X_ij W_ij = 0 for all W in span(basis)} (bilinear pairing tr(X^T W))."""
    free = [j for j in range(D * D) if j not in piv]; out = []
    for f in free:
        x = [Fr(0)] * (D * D); x[f] = Fr(1)
        for b, pc in zip(basis, piv): x[pc] = -b[f]
        out.append(x)
    return out

T = sp.symbols('t0:9')
def has_rank_one(K):
    k = len(K)
    if k == 0: return False
    if k >= 5: return True
    t = T[:k]
    X = [[sum(sp.Rational(K[i][r * D + c].numerator, K[i][r * D + c].denominator) * t[i] for i in range(k)) for c in range(D)] for r in range(D)]
    minors = []
    for r1 in range(D):
        for r2 in range(r1 + 1, D):
            for c1 in range(D):
                for c2 in range(c1 + 1, D):
                    minors.append(sp.expand(X[r1][c1] * X[r2][c2] - X[r1][c2] * X[r2][c1]))
    minors = [m for m in minors if m != 0]
    if k == 1: return len(minors) == 0
    if not minors: return True
    G = sp.groebner(minors, *t, order='grevlex')
    return not G.is_zero_dimensional

def prim_index(As, nmax=12):
    """returns (p, dims) with p = primitivity index (None if not reached by nmax)."""
    S, piv = rref([sum(A, []) for A in As]); dims = []
    for n in range(1, nmax + 1):
        dims.append(len(S))
        if not has_rank_one(perp(S, piv)): return n, dims
        new = [sum(mm([b[i * D:(i + 1) * D] for i in range(D)], A), []) for b in S for A in As]
        S, piv = rref(new)
    return None, dims

if __name__ == "__main__":
    # control: the Theorem-1 type family for D = 3 (A2 = e0 e1^T) should give p = 7
    A1 = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    # D=3 family: e_0 -> e_1 + e_2, e_2 -> e_1, e_1 -> 0 ; A2 = |e_0><e_1|
    A1 = [[0, 0, 0], [1, 0, 1], [1, 0, 0]]; A2 = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
    print("family D=3:", prim_index([A1, A2]))
    # control: classical Wielandt matrix pattern as diagonal-free Kraus (cyclic shift + extra) 
    A1 = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]; A2 = [[0, 0, 0], [0, 0, 1], [0, 0, 0]]
    print("shift + E_12:", prim_index([A1, A2]))
