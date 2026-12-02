#!/usr/bin/env python3
"""EXACT primitivity index of T(X) = sum_i A_i X A_i^T for the family (pure Python, fractions).

T^n(v v^T) is singular  <=>  some u != 0 has u^T W v = 0 for every word W of length n
                       <=>  the trace-orthogonal complement S_n^perp of S_n = span{words of length n} contains the
                            rank-one matrix u v^T.
So p(T) = min n such that S_n^perp contains no nonzero rank-one matrix (for a primitive map this property persists
for all larger n). We decide it exactly when dim S_n^perp <= 2:
  dim 0: no rank-one element.   dim 1: spanned by Y; rank-one iff rank Y = 1.
  dim 2: a Y1 + b Y2 has rank <= 1 iff every 2x2 minor (a binary quadratic form in (a, b)) vanishes; we test for a
         common nontrivial root exactly (b = 0 separately, else the gcd over Q of the forms in t = a/b).
The lower bound comes from a rank-one element at n - 1 (found here too), so the output is an exact value.
Usage: python3 exact_primitivity.py 3 4 5 6 7"""
import itertools
import pathlib
import sys
from fractions import Fraction as Fr

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_family as V


def nullspace(rows, ncol):
    R = V.rref([r[:] for r in rows]) if rows else []
    piv = []
    for r in R:
        piv.append(next(i for i, x in enumerate(r) if x != 0))
    free = [c for c in range(ncol) if c not in piv]
    basis = []
    for f in free:
        x = [Fr(0)] * ncol
        x[f] = Fr(1)
        for r, pc in zip(R, piv):
            x[pc] = -r[f]
        basis.append(x)
    return basis


def mat(vec, D):
    return [vec[i * D:(i + 1) * D] for i in range(D)]


def rank(M):
    return len(V.rref([r[:] for r in M]))


def minors(Y, D):
    for (i, j), (k, l) in itertools.product(itertools.combinations(range(D), 2), repeat=2):
        yield (i, j, k, l)


def poly_trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def poly_mod(a, b):
    a = a[:]
    while len(a) >= len(b) and a:
        f = a[-1] / b[-1]
        sh = len(a) - len(b)
        for i, c in enumerate(b):
            a[sh + i] -= f * c
        a = poly_trim(a)
    return a


def poly_gcd(a, b):
    a, b = poly_trim(a), poly_trim(b)
    while b:
        a, b = b, poly_mod(a, b)
    return a


def has_rank_one(Ys, D):
    """Does span(Ys) contain a nonzero matrix of rank <= 1?  (exact for len(Ys) <= 2)"""
    if not Ys:
        return False, None
    if len(Ys) == 1:
        return rank(Ys[0]) == 1, (Ys[0] if rank(Ys[0]) == 1 else None)
    if len(Ys) == 2:
        Y1, Y2 = Ys
        if rank(Y1) == 1:             # (a, b) = (1, 0)
            return True, Y1
        g = None                      # forms in t: minor of t*Y1 + Y2 is c2 t^2 + c1 t + c0
        for (i, j, k, l) in minors(Y1, D):
            a11, a12, a21, a22 = Y1[i][k], Y1[i][l], Y1[j][k], Y1[j][l]
            b11, b12, b21, b22 = Y2[i][k], Y2[i][l], Y2[j][k], Y2[j][l]
            c2 = a11 * a22 - a12 * a21
            c1 = a11 * b22 + b11 * a22 - a12 * b21 - b12 * a21
            c0 = b11 * b22 - b12 * b21
            p = poly_trim([c0, c1, c2])
            if not p:
                continue
            g = p if g is None else poly_gcd(g, p)
            if len(g) == 1:           # nonzero constant gcd: no common root
                return False, None
        if g is None:                 # every minor identically zero: whole pencil rank <= 1
            return True, Y2
        # common root t of all forms exists iff deg gcd >= 1 (roots may be irrational; still a real/complex rank-one
        # element). Over R we need a real root: check discriminant for degree 2.
        if len(g) == 2:
            return True, "rational root"
        disc = g[1] ** 2 - 4 * g[2] * g[0]
        return disc >= 0, ("real root" if disc >= 0 else None)
    raise ValueError("complement too large for exact test")


def exact_p(D):
    A1, A2 = V.family(D)
    As = [A1, A2]
    basis = V.rref([[v for row in A for v in row] for A in As])
    prev_has = None
    for n in range(1, D * D + 3):
        perp = [mat(v, D) for v in nullspace([list(b) for b in basis], D * D)]
        if len(perp) <= 2:
            h, _ = has_rank_one(perp, D)
            if not h:
                if prev_has is None:
                    return None, "complement was too large at n-1 to certify the lower bound"
                return n, f"dim S_n^perp = {len(perp)} has no rank-one element; at n-1 it does"
            prev_has = n
        nxt = []
        for A in As:
            for b in basis:
                W = mat(b, D)
                nxt.append([sum(A[i][k] * W[k][j] for k in range(D)) for i in range(D) for j in range(D)])
        basis = V.rref(nxt)
    return None, "not reached"


if __name__ == "__main__":
    for D in map(int, sys.argv[1:] or ["3", "4", "5", "6"]):
        p, why = exact_p(D)
        print(f"D={D}: exact p(T) = {p}  [{why}]   classical (D-1)^2+1 = {(D-1)**2+1}, D^2-2D+5 = {D*D-2*D+5}, i(A) = {D*D-D+1}")
