#!/usr/bin/env python3
"""Exact computer part of Theorem 10 (PROOF.md): every primitive CP map on M_3 has primitivity index <= 7,
and 7 is attained, so the optimal quantum Wielandt bound for the primitivity index at D = 3 is exactly 7.

The hand part of the proof (PROOF.md, Theorem 10) reduces everything to this statement:
  (*) Let q be one of (1,1,0), (1,0,1), (1,1,1), let K(a) = a0 E21 + a1 E32 + a2 q e3^T, i.e.
         K(a) e1 = a0 e2,  K(a) e2 = a1 e3,  K(a) e3 = a2 q,
      and let A = {K(a) : a in Lambda} for a subspace Lambda of C^3 of dimension 2 or 3.
      If A is primitive, then A^4 q = span{K_1 K_2 K_3 K_4 q : K_i in A} = C^3.
(and: if q1 = 0 then span(e2, e3) is invariant, so A is never primitive.)

This script proves (*) exactly. For dim Lambda = 3 it exhibits a nonzero 3x3 minor. For dim Lambda = 2,
Lambda = {a : l.a = 0} with l in P^2, covered by the charts l = (x, y, 1), l = (x, 1, 0) and l = (1, 0, 0). In each chart
it computes ALL 3x3 minors of the 3 x 16 matrix [K_w q] (words of length 4 in a basis of Lambda) and a Groebner
basis of the ideal they generate, which shows the bad set {rank < 3} is a finite list of points. At each bad point it
verifies exactly that A is NOT primitive (a common kernel vector or a common eigenvector).
Finally it recomputes the primitivity index 7 of the extremal family exactly.
Usage: python qutrit_optimal.py   (needs sympy)
"""
import itertools
from fractions import Fraction as Fr
import sympy as sp

x, y = sp.symbols("x y")
QS = [(1, 1, 0), (1, 0, 1), (1, 1, 1)]


def K(a, q):
    return sp.Matrix([[0, 0, a[2] * q[0]], [a[0], 0, a[2] * q[1]], [0, a[1], a[2] * q[2]]])


def all_minors(q, basis, L=4):
    Ks = [K(b, q) for b in basis]
    cache = {(): sp.Matrix(q)}

    def vec(w):
        if w not in cache:
            cache[w] = (Ks[w[0]] * vec(w[1:])).applyfunc(sp.expand)
        return cache[w]

    V = [vec(w) for w in itertools.product(range(len(Ks)), repeat=L)]
    out = set()
    for i, j, k in itertools.combinations(range(len(V)), 3):
        m = sp.expand(sp.Matrix.hstack(V[i], V[j], V[k]).det())
        if m != 0:
            out.add(m)
    return sorted(out, key=sp.default_sort_key)


def zero_points(polys, gens):
    """common zeros of a zero-dimensional polynomial system (over C), via sympy's solver on the Groebner basis."""
    G = sp.groebner(polys, *gens, order="lex")
    assert G.is_zero_dimensional, "bad set is not finite"
    return G, sp.solve_poly_system(list(G), *gens)


def not_primitive_certificate(Ms):
    """return a string certificate that span(Ms) is not primitive: a common kernel vector or a common eigenvector."""
    Ms = [sp.Matrix(M) for M in Ms]
    ker = sp.Matrix.vstack(*Ms).nullspace()
    if ker:
        v = ker[0]
        assert all((M * v).is_zero_matrix for M in Ms)
        return f"common kernel vector {list(v)}"
    # common eigenvector: v in ker(M - mu I) for all M; search over eigenvectors of the first matrix
    for mu, _, vecs in Ms[0].eigenvects():
        for v in vecs:
            if all(sp.Matrix.hstack(M * v, v).rank() <= 1 for M in Ms[1:]):
                return f"common eigenvector {list(v)} (invariant line)"
    raise AssertionError("no certificate found")


def check_q(q):
    ok = True
    # dim Lambda = 3
    full = all_minors(q, [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
    print(f"q = {q}: whole space K(q): A^4 q = C^3 ({len(full)} distinct nonzero 3x3 minor values)")
    ok &= len(full) > 0
    charts = [("l = (x, y, 1)", [(1, 0, -x), (0, 1, -y)], (x, y)),
              ("l = (x, 1, 0)", [(1, -x, 0), (0, 0, 1)], (x,)),
              ("l = (1, 0, 0)", [(0, 1, 0), (0, 0, 1)], ())]
    for name, basis, gens in charts:
        mins = all_minors(q, basis)
        if not gens:
            pts = [()] if not mins else []
            print(f"  chart {name}: bad = {bool(pts)}")
        else:
            G, pts = zero_points(mins, gens)
            print(f"  chart {name}: Groebner basis {[sp.factor(g) for g in G]} -> bad points {pts}")
        for pt in pts:
            sub = dict(zip(gens, pt))
            Ms = [K([sp.sympify(c).subs(sub) for c in b], q) for b in basis]
            cert = not_primitive_certificate(Ms)
            print(f"     bad point {sub}: NOT primitive, {cert}")
    return ok


# ---- exact primitivity index (for the lower bound): least n with no rank-one matrix in S_n^perp ----
D = 3


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(D)) for j in range(D)] for i in range(D)]


def rref(vecs):
    basis, piv = [], []
    for v in vecs:
        v = [Fr(t) for t in v]
        for b, pc in zip(basis, piv):
            if v[pc]:
                f = v[pc]; v = [s - f * t for s, t in zip(v, b)]
        pc = next((i for i, t in enumerate(v) if t), None)
        if pc is None:
            continue
        v = [t / v[pc] for t in v]
        for k, b in enumerate(basis):
            if b[pc]:
                f = b[pc]; basis[k] = [s - f * t for s, t in zip(b, v)]
        basis.append(v); piv.append(pc)
    return basis, piv


def bad_pair_exists(S):
    """is there (u, w) != 0 with w^T X u = 0 for all X in span(S)?  Equivalently a rank-one matrix in S^perp.
    Decided exactly: the 3 x 3 matrix X(u) = [rows w -> ...]; we test whether some u != 0 has dim S u <= 2, i.e. all
    3x3 minors of the 3 x |S| matrix [X u] vanish, by a Groebner basis in u (homogeneous, so zero-dim iff only u = 0)."""
    u = sp.symbols("u0:3")
    cols = [sp.Matrix(3, 3, [sp.Rational(t.numerator, t.denominator) for t in X]) * sp.Matrix(u) for X in S]
    if len(cols) < 3:
        return True
    mins = [sp.expand(sp.Matrix.hstack(*c).det()) for c in itertools.combinations(cols, 3)]
    mins = [m for m in mins if m != 0]
    if not mins:
        return True
    return not sp.groebner(mins, *u, order="grevlex").is_zero_dimensional


def prim_index(As, nmax=10):
    S, _ = rref([sum(A, []) for A in As])
    for n in range(1, nmax + 1):
        if not bad_pair_exists(S):
            return n
        S, _ = rref([sum(mm([b[i * D:(i + 1) * D] for i in range(D)], A), []) for b in S for A in As])
    return None


if __name__ == "__main__":
    print("q1 = 0: K(a) e2 = a1 e3, K(a) e3 = a2 (0, q2, q3) lie in span(e2, e3): invariant subspace, never primitive.")
    res = [check_q(q) for q in QS]
    A1 = [[0, 0, 0], [1, 0, 1], [1, 0, 0]]
    A2 = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
    p = prim_index([A1, A2])
    print("lower bound: the example A1 = e_1 e_0^T + e_2 e_0^T + e_1 e_2^T, A2 = e_0 e_1^T (0-based) has primitivity index", p)
    print("THEOREM 10 COMPUTER PART VERIFIED:", all(res) and p == 7)
