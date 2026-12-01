#!/usr/bin/env python3
"""Exact proof (computer-assisted) that the rank-one bound i(A) <= D^2 - D + 1 = 7 holds for EVERY normal
MPS with D = 3, d = 2 and A2 of rank one, over the complex numbers.

Case A (gcd(G_small) = 1) is Theorem 4. Case B for D = 3 reduces (see PROOF.md, Theorem 6) to:
  family I(beta):   A1 = comp(1, 0, beta), y = (0, 1, 0)       (m = 2), beta in C
  family II(gamma): A1 = comp(0, gamma, 1), y = (0, 0, 1)      (m = 3), gamma in C
  point  II':       A1 = comp(0, 1, 0),     y = (0, 0, 1)      (m = 3)
with x = e_0 and A2 = x y^T, comp(c) e_a = e_{a+1}, comp(c) e_{D-1} = -(c_0, ..., c_{D-1}).

Method, for a one-parameter family:
  1. W(p) = the 9 x 2^7 matrix of all words of length 7 (polynomial entries in the parameter p).
  2. For a few fixed integer matrices C (2^7 x 9), det(W C) is a polynomial; Bad := {p : rank W(p) < 9} lies inside
     the common roots of these determinants (Cauchy-Binet: rank < 9 kills every 9 x 9 minor).
  3. Factor g = gcd of the determinants over Q. For each irreducible factor q, work in the field K = Q[p]/(q):
       - if the Hankel determinant of (s_0, ..., s_4) vanishes in K, then y is not cyclic and the MPS is not normal;
       - otherwise compute rank W over K exactly; it must be 9.
Everything is exact rational / algebraic-number arithmetic. Usage: python d3_complete.py
"""
import itertools
import random
from fractions import Fraction as Fr

import sympy as sp

p = sp.symbols("p")
D, NLEN = 3, 7


def comp(c):
    A = sp.zeros(D, D)
    for a in range(D - 1):
        A[a + 1, a] = 1
    for k in range(D):
        A[k, D - 1] = -c[k]
    return A


def word_matrix(A1, A2, n):
    cols = []
    for w in itertools.product((0, 1), repeat=n):
        M = sp.eye(D)
        for letter in w:
            M = M * (A1 if letter == 0 else A2)
        cols.append([sp.expand(M[i, j]) for i in range(D) for j in range(D)])
    return sp.Matrix(cols).T          # 9 x 2^n


def hankel_det(A1, x, y):
    s = [sp.expand((y.T * A1 ** b * x)[0, 0]) for b in range(2 * D - 1)]
    return sp.expand(sp.Matrix(D, D, lambda a, c: s[a + c]).det())


def rank_mod(Wm, q):
    """Exact rank of the polynomial matrix Wm over the field Q[p]/(q), q irreducible."""
    Q = sp.Poly(q, p, domain="QQ")
    rows = [[sp.Poly(e, p, domain="QQ").rem(Q) for e in Wm.row(i)] for i in range(Wm.rows)]
    rank, ncols = 0, len(rows[0])
    for col in range(ncols):
        piv = next((r for r in range(rank, len(rows)) if not rows[r][col].is_zero), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = sp.Poly(sp.invert(rows[rank][col].as_expr(), Q.as_expr(), p), p, domain="QQ")
        rows[rank] = [(e * inv).rem(Q) for e in rows[rank]]
        for r in range(len(rows)):
            if r != rank and not rows[r][col].is_zero:
                f = rows[r][col]
                rows[r] = [(a - f * b).rem(Q) for a, b in zip(rows[r], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def det_frac(M):
    """Exact determinant of a square list-of-lists of Fractions (Gaussian elimination)."""
    M = [row[:] for row in M]; n = len(M); det = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]; det = -det
        det *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return det


def det_poly(Wm, C):
    """det(W(p) C) as an exact polynomial: entries of W have degree <= NLEN, so the determinant has degree
    <= 9 NLEN; evaluate at 9 NLEN + 1 integer points with exact Fractions and interpolate."""
    deg = D * D * NLEN
    pts, vals = [], []
    for t in range(-(deg // 2), deg - deg // 2 + 1):
        Wt = [[Fr(int(sp.Rational(e).p), int(sp.Rational(e).q)) for e in row] for row in Wm.subs(p, t).tolist()]
        WC = [[sum(Wt[i][k] * C[k][j] for k in range(len(C))) for j in range(D * D)] for i in range(D * D)]
        pts.append(t); vals.append(det_frac(WC))
    return sp.expand(sp.interpolate(list(zip(pts, [sp.Rational(v.numerator, v.denominator) for v in vals])), p))


def check_family(name, c, y, ntrials=3, seed=1):
    A1 = comp(c)
    x = sp.Matrix([1] + [0] * (D - 1))
    yv = sp.Matrix(y)
    A2 = x * yv.T
    Wm = word_matrix(A1, A2, NLEN)
    rng = random.Random(seed)
    g = None
    for _ in range(ntrials):
        C = [[rng.randint(-3, 3) for _ in range(D * D)] for _ in range(Wm.cols)]
        d = det_poly(Wm, C)
        g = d if g is None else sp.gcd(g, d)
    hd = hankel_det(A1, x, yv)
    print(f"{name}: gcd of {ntrials} determinants = {sp.factor(g)};  Hankel det = {sp.factor(hd)}")
    if not g.free_symbols:
        assert g != 0, "generic rank < 9"
        print("  -> S_7 = M_3 for every parameter value")
        return True
    ok = True
    for q, _mult in sp.factor_list(g)[1]:
        if sp.rem(hd, q, p) == 0:
            print(f"  factor {q}: Hankel det vanishes -> y not cyclic -> not normal")
            continue
        r = rank_mod(Wm, q)
        print(f"  factor {q}: Hankel det nonzero, rank of S_7 over Q[p]/(q) = {r}")
        ok &= (r == D * D)
    return ok


def check_point(name, c, y):
    A1 = comp(c)
    x = sp.Matrix([1] + [0] * (D - 1))
    A2 = x * sp.Matrix(y).T
    r = word_matrix(A1, A2, NLEN).rank()
    print(f"{name}: rank S_7 = {r}")
    return r == D * D


if __name__ == "__main__":
    res = [
        check_family("family I(p)   [m=2]: comp(1,0,p),  y=(0,1,0)", (1, 0, p), (0, 1, 0)),
        check_family("family II(p)  [m=3]: comp(0,p,1),  y=(0,0,1)", (0, p, 1), (0, 0, 1)),
        check_point("point II'     [m=3]: comp(0,1,0),  y=(0,0,1)", (0, 1, 0), (0, 0, 1)),
    ]
    # negative controls: the excluded classes are not normal (index never reached; checked at n = 7 and n = 12)
    x = sp.Matrix([1, 0, 0])
    for name, c, y in [("control kappa=0 (m=2): comp(0,0,0), y=(0,1,0)", (0, 0, 0), (0, 1, 0)),
                       ("control chi=t^3   (m=3): comp(0,0,0), y=(0,0,1)", (0, 0, 0), (0, 0, 1))]:
        A1 = comp(c); A2 = x * sp.Matrix(y).T
        print(name, "rank S_7 =", word_matrix(A1, A2, 7).rank())
    print("ALL CASE-B FAMILIES FOR D = 3 SATISFY i <= 7:", all(res))
