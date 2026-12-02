#!/usr/bin/env python3
"""Exact (computer-assisted) proof that i(A) <= 13 = D^2 - D + 1 for every normal MPS with D = 4, d = 2 and A2 of
rank one, in the cases left open by Theorem 4 and Proposition 8: gcd m = 3 and m = 4. See PROOF.md, Theorem 9.

Normal form (Lemma 5): A1 = comp(c0, c1, c2, c3), x = e_0, A2 = x y^T with y = e_2 (m = 3) or y = e_3 (m = 4).
Generic strata are settled by the semigroup argument of Theorem 4 (no computation needed):
  m = 4: s4 = -c3, s5 = c3^2 - c2, s6 = -c3^3 + 2 c2 c3 - c1; if all nonzero, G contains 4,5,6,7 so i <= 11.
  m = 3 (c1 = 0 after the tau-shift): s4 = -c2, s6 = c2^2 - c2 c3^2 - c0; if both nonzero, G contains <3,5,7>, i <= 12.
The remaining strata are one-parameter families (after scaling), listed in FAMILIES, plus isolated points.
For each family: W(p) = a fixed set of words of length 13 (all words with at most KMAX letters A2); exact
determinants det(W(p) C) for fixed integer C are interpolated from integer evaluations (degree <= 16 * 13); if their gcd
is 1, rank W(p) = 16 for every complex p. Otherwise each irreducible factor q of the gcd is examined in Q[p]/(q):
not normal if the Hankel determinant vanishes there; otherwise the FULL span S_13 is computed in Q[p]/(q).
Usage: python d4_complete.py   (needs sympy)"""
import itertools
import random
from fractions import Fraction as Fr
import sympy as sp

p = sp.symbols("p")
D, NLEN, KMAX = 4, 13, 3


def comp_num(c):
    A = [[0] * D for _ in range(D)]
    for a in range(D - 1):
        A[a + 1][a] = 1
    for k in range(D):
        A[k][D - 1] = -c[k]
    return A


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(D)) for j in range(D)] for i in range(D)]


def word_list():
    out = []
    for k in range(0, KMAX + 1):
        for pos in itertools.combinations(range(NLEN), k):
            out.append(tuple(1 if t in pos else 0 for t in range(NLEN)))
    return out


WORDS = word_list()


def word_vectors(A1, A2):
    """all chosen words, computed with a prefix cache (exact ints / Fractions)."""
    cache = {(): [[1 if i == j else 0 for j in range(D)] for i in range(D)]}
    vecs = []
    for w in WORDS:
        for L in range(1, NLEN + 1):
            if w[:L] not in cache:
                cache[w[:L]] = mm(cache[w[:L - 1]], A1 if w[L - 1] == 0 else A2)
        M = cache[w]
        vecs.append([M[i][j] for i in range(D) for j in range(D)])
    return vecs


def bareiss_det(M):
    M = [row[:] for row in M]; n = len(M); sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if M[r][k] != 0), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def family_dets(cfun, y, Cs):
    deg = D * D * NLEN
    pts = list(range(-(deg // 2), deg - deg // 2 + 1))
    vals = [[] for _ in Cs]
    for t in pts:
        c = cfun(t)
        A1 = comp_num(c); A2 = [[(1 if i == 0 else 0) * y[j] for j in range(D)] for i in range(D)]
        V = word_vectors(A1, A2)
        for idx, C in enumerate(Cs):
            WC = [[sum(V[w][r] * C[w][j] for w in range(len(V))) for j in range(D * D)] for r in range(D * D)]
            vals[idx].append(bareiss_det(WC))
    return [sp.expand(sp.interpolate(list(zip(pts, v)), p)) for v in vals]


def sym_comp(c):
    A = sp.zeros(D, D)
    for a in range(D - 1):
        A[a + 1, a] = 1
    for k in range(D):
        A[k, D - 1] = -c[k]
    return A


def hankel_det(c, y):
    A1 = sym_comp(c); x = sp.Matrix([1, 0, 0, 0]); yv = sp.Matrix(y)
    s = [sp.expand((yv.T * A1 ** b * x)[0, 0]) for b in range(2 * D - 1)]
    return sp.expand(sp.Matrix(D, D, lambda a, cc: s[a + cc]).det())


def graded_mod(c, y, q):
    """Lemma 6 test in K = Q[p]/(q): returns d >= 2 if supp f is contained in dZ (then the MPS is not normal).
    Uses Proposition 8's progression argument: each progression k -> s_(beta + d k) is a recurrence of order <= D,
    so it vanishes identically iff its first D terms vanish."""
    A1 = sym_comp(c); x = sp.Matrix([1, 0, 0, 0]); yv = sp.Matrix(y)
    s, u = [], x
    for b in range(D * D + D):
        s.append(sp.rem(sp.expand((yv.T * u)[0, 0]), q, p)); u = (A1 * u).applyfunc(sp.expand)
    for d in range(2, D + 1):
        if all(s[beta + d * k] == 0 for beta in range(d) if (beta + 1) % d for k in range(D)):
            return d
    return None


def span_full_mod(c, y, q, nmax=NLEN):
    """Full S_n over K = Q[p]/(q) by iterating S_{n+1} = S_n A1 + S_n A2; returns least n <= nmax with S_n = M_4."""
    Q = sp.Poly(q, p, domain="QQ")
    R = lambda e: sp.Poly(e, p, domain="QQ").rem(Q)  # noqa: E731
    A1 = sym_comp(c); A2 = sp.Matrix(D, D, lambda i, j: (1 if i == 0 else 0) * y[j])
    A1p = [[R(A1[i, j]) for j in range(D)] for i in range(D)]
    A2p = [[R(A2[i, j]) for j in range(D)] for i in range(D)]

    def reduce(vecs):
        basis, pivs = [], []
        for v in vecs:
            v = [e.rem(Q) for e in v]
            for b, pc in zip(basis, pivs):
                if not v[pc].is_zero:
                    f = v[pc]; v = [(a - f * bb).rem(Q) for a, bb in zip(v, b)]
            pc = next((i for i, e in enumerate(v) if not e.is_zero), None)
            if pc is None:
                continue
            inv = sp.Poly(sp.invert(v[pc].as_expr(), Q.as_expr(), p), p, domain="QQ")
            v = [(e * inv).rem(Q) for e in v]
            for k, b in enumerate(basis):
                if not b[pc].is_zero:
                    f = b[pc]; basis[k] = [(a - f * bb).rem(Q) for a, bb in zip(b, v)]
            basis.append(v); pivs.append(pc)
        return basis

    def mul(Bv, Am):
        B = [Bv[i * D:(i + 1) * D] for i in range(D)]
        return [sum((B[i][k] * Am[k][j] for k in range(D)), sp.Poly(0, p, domain="QQ")) for i in range(D) for j in range(D)]

    basis = reduce([[A1p[i][j] for i in range(D) for j in range(D)], [A2p[i][j] for i in range(D) for j in range(D)]])
    for n in range(1, nmax + 1):
        if len(basis) == D * D:
            return n
        basis = reduce([mul(b, Am) for b in basis for Am in (A1p, A2p)])
    return None


def check_family(name, cfun, y, ntrials=3, seed=11):
    rng = random.Random(seed)
    Cs = [[[rng.randint(-2, 2) for _ in range(D * D)] for _ in range(len(WORDS))] for _ in range(ntrials)]
    dets = family_dets(cfun, y, Cs)
    g = dets[0]
    for d in dets[1:]:
        g = sp.gcd(g, d)
    csym = [sp.sympify(v) for v in cfun(p)]
    hd = hankel_det(csym, y)
    print(f"{name}: degrees {[sp.degree(d, p) for d in dets]}, gcd = {sp.factor(g)}, Hankel det = {sp.factor(hd)}", flush=True)
    if not g.free_symbols:
        assert g != 0
        print("  -> S_13 = M_4 for every parameter value", flush=True)
        return True
    ok = True
    for q, _ in sp.factor_list(g)[1]:
        if sp.rem(hd, q, p) == 0:
            print(f"  factor {q}: Hankel det vanishes -> y not cyclic -> not normal", flush=True)
            continue
        d = graded_mod(csym, y, q)
        if d:
            print(f"  factor {q}: supp f lies in {d}Z -> graded -> not normal (Lemma 6)", flush=True)
            continue
        n = span_full_mod(csym, y, q)
        print(f"  factor {q}: Hankel det nonzero, not graded; full span S_n reached at n = {n}", flush=True)
        ok &= (n is not None and n <= NLEN)
    return ok


def check_point(name, c, y):
    A1 = comp_num(c); A2 = [[(1 if i == 0 else 0) * y[j] for j in range(D)] for i in range(D)]
    n = span_full_mod([sp.Integer(v) for v in c], y, p)  # mod p (the variable) is harmless: entries are constants
    print(f"{name}: full span at n = {n}", flush=True)
    return n is not None and n <= NLEN


E2, E3 = (0, 0, 1, 0), (0, 0, 0, 1)
FAMILIES = [
    # m = 4 (y = e_3); c0 = 0 by Lemma 5; scaling c3 in {0, 1}
    ("m=4 (a) c3=0, c2=1, c1=p", lambda t: (0, t, 1, 0), E3),
    ("m=4 (b) c3=1, s5=0: c2=1, c1=p", lambda t: (0, t, 1, 1), E3),
    ("m=4 (c) c3=1, s6=0: c1=2p-1, c2=p", lambda t: (0, 2 * t - 1, t, 1), E3),
    # m = 3 (y = e_2); c1 = 0 by the tau-shift; scaling c3 in {0, 1}
    ("m=3 (i) c2=0 (s4=0), c3=1, c0=p", lambda t: (t, 0, 0, 1), E2),
    ("m=3 (ii) c3=1, s6=0: c0=p^2-p, c2=p", lambda t: (t * t - t, 0, t, 1), E2),
]
POINTS = [
    ("m=4 c3=c2=0, c1=1", (0, 1, 0, 0), E3),
    ("m=3 c2=0, c3=0, c0=1", (1, 0, 0, 0), E2),
    ("m=3 c3=0, s6=0: c2=1, c0=1", (1, 0, 1, 0), E2),
]
NONNORMAL = [("m=4 chi=t^4", (0, 0, 0, 0), E3), ("m=3 c3=c2=c0=0", (0, 0, 0, 0), E2)]

if __name__ == "__main__":
    print(f"{len(WORDS)} words of length {NLEN} with at most {KMAX} letters A2", flush=True)
    res = [check_family(*f) for f in FAMILIES] + [check_point(*pt) for pt in POINTS]
    for name, c, y in NONNORMAL:
        print(f"control {name}: full span at n = {span_full_mod([sp.Integer(v) for v in c], y, p, nmax=20)} (None = never, up to 20)")
    print("ALL D = 4 CASE-B STRATA (m = 3, 4) SATISFY i <= 13:", all(res))
