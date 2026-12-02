#!/usr/bin/env python3
"""Exact (computer-assisted) proof that i(A) <= D^2 - D + 1 for every normal MPS with D = 5 (21),
d = 2 and A2 of rank one, in the cases not covered by Theorem 4 / Proposition 8: gcd m >= 3.  (hand-written strata; rank1_auto.py automates this for any D)

Normal form (Lemma 5): A1 = comp(c), x = e_0, A2 = x y^T, y = e_{m-1}; span shift sets c_{D-m} = 0; weighted scaling.
`d5_strata.py` (log d5_strata.log) shows that the conductor argument ([N-2D+2, N] in G, N = D^2 - D, hence S_{N+1} = M_D as in Theorem 4) covers every
instance except the strata listed below (FAMILIES, POINTS).

Families: rows of a matrix W(p) are ACTUAL words of length 21: for each (a, c) with 20 - a - c in G_gen (the generic
semigroup of the family) one word A1^a A2 A1^{b_1} A2 ... A2 A1^c, whose value is (prod s_{b_i}(p)) u_a w_c^T, an
element of S_21(p) for every p.  Three 25 x 25 row subsets give determinants (degree <= 500), computed exactly by
evaluation at integer points + exact Newton interpolation.  If their gcd is 1, S_21(p) = M_5 for every complex p.
Each irreducible factor q of the gcd is examined in Q[p]/(q): not normal (Hankel / grading certificate), or the FULL
span S_n is computed there.  Points: full span S_n computed exactly (over Q, or Q[p]/(q) for algebraic points).
Usage: python d5_complete.py  (needs sympy)"""
import random
import sys
from fractions import Fraction as Fr
import sympy as sp

p = sp.symbols("p")
D = int(sys.argv[1]) if len(sys.argv) > 1 else 5
NLEN = D * D - D + 1
N = NLEN - 1


def comp_num(c):
    A = [[0] * D for _ in range(D)]
    for a in range(D - 1):
        A[a + 1][a] = 1
    for k in range(D):
        A[k][D - 1] = -c[k]
    return A


def mv(A, v):
    return [sum(A[i][j] * v[j] for j in range(D)) for i in range(D)]


def tr(A):
    return [list(r) for r in zip(*A)]


def seqs(c, m, L):
    A = comp_num(c); AT = tr(A)
    u = [[1] + [0] * (D - 1)]
    w = [[1 if i == m - 1 else 0 for i in range(D)]]
    for _ in range(L):
        u.append(mv(A, u[-1])); w.append(mv(AT, w[-1]))
    s = [u[b][m - 1] for b in range(L)]
    return u, w, s


def generic_compositions(cfun, m):
    """one composition (parts g = b+1 with s_b not identically 0) for every total <= N; uses sympy polys in p."""
    csym = [sp.sympify(v) for v in cfun(p)]
    A = sp.Matrix(comp_num(csym)); u = sp.Matrix([1] + [0] * (D - 1)); sy = []
    for b in range(N + 1):
        sy.append(sp.expand(u[m - 1])); u = (A * u).applyfunc(sp.expand)
    gens = [b + 1 for b in range(N + 1) if sy[b] != 0]
    best = {0: ()}
    for t in range(1, N + 1):
        for g in gens:
            if g <= t and (t - g) in best:
                best[t] = best[t - g] + (g,); break
    return best, gens


def row_value(u, w, s, a, cc, compo):
    coef = 1
    for g in compo:
        coef *= s[g - 1]
    return [coef * u[a][i] * w[cc][k] for i in range(D) for k in range(D)]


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


def rank_mod(rows, P=1000003):
    basis = []; used = []
    for idx, v in enumerate(rows):
        v = [x % P for x in v]
        for b, pc in basis:
            if v[pc]:
                f = v[pc]; v = [(x - f * y) % P for x, y in zip(v, b)]
        pc = next((i for i, x in enumerate(v) if x), None)
        if pc is None:
            continue
        inv = pow(v[pc], P - 2, P); v = [x * inv % P for x in v]; basis.append((v, pc)); used.append(idx)
    return used


def newton_interp(xs, ys):
    coef = [Fr(y) for y in ys]; n = len(xs)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    poly = sp.Poly(0, p, domain="QQ")
    for i in range(n - 1, -1, -1):
        poly = poly * sp.Poly(p - xs[i], p, domain="QQ") + sp.Poly(sp.Rational(coef[i].numerator, coef[i].denominator), p, domain="QQ")
    return poly


def sym_comp(c):
    A = sp.zeros(D, D)
    for a in range(D - 1):
        A[a + 1, a] = 1
    for k in range(D):
        A[k, D - 1] = -c[k]
    return A


def hankel_det(c, m):
    A1 = sym_comp(c); x = sp.Matrix([1] + [0] * (D - 1))
    s = [sp.expand((A1 ** b * x)[m - 1, 0]) for b in range(2 * D - 1)]
    return sp.expand(sp.Matrix(D, D, lambda a, cc: s[a + cc]).det())


def graded_mod(c, m, q):
    """Lemma 6 / Proposition 8 progression test in Q[p]/(q): d >= 2 with supp f in dZ => not normal."""
    A1 = sym_comp(c); u = sp.Matrix([1] + [0] * (D - 1)); s = []
    for b in range(D * D + D):
        s.append(sp.rem(sp.expand(u[m - 1, 0]), q, p) if q is not None else sp.expand(u[m - 1, 0])); u = (A1 * u).applyfunc(sp.expand)
    for d in range(2, D + 1):
        if all(s[beta + d * k] == 0 for beta in range(d) if (beta + 1) % d for k in range(D)):
            return d
    return None


def span_full_mod(c, m, q, nmax=NLEN):
    """least n <= nmax with S_n = M_D over K = Q[p]/(q) (q = None: over Q), by S_{n+1} = S_n A1 + S_n A2."""
    if q is None:
        R = lambda e: sp.Poly(e, p, domain="QQ")  # noqa: E731
    else:
        Q = sp.Poly(q, p, domain="QQ"); R = lambda e: sp.Poly(e, p, domain="QQ").rem(Q)  # noqa: E731
    def inv_of(e):
        if q is None:
            return sp.Poly(1 / e.as_expr(), p, domain="QQ")
        return sp.Poly(sp.invert(e.as_expr(), q, p), p, domain="QQ")
    A1 = sym_comp(c); A2 = sp.Matrix(D, D, lambda i, j: (1 if i == 0 else 0) * (1 if j == m - 1 else 0))
    A1p = [[R(A1[i, j]) for j in range(D)] for i in range(D)]
    A2p = [[R(A2[i, j]) for j in range(D)] for i in range(D)]

    def reduce(vecs):
        basis, pivs = [], []
        for v in vecs:
            v = [R(e.as_expr()) for e in v]
            for b, pc in zip(basis, pivs):
                if not v[pc].is_zero:
                    f = v[pc]; v = [R((a - f * bb).as_expr()) for a, bb in zip(v, b)]
            pc = next((i for i, e in enumerate(v) if not e.is_zero), None)
            if pc is None:
                continue
            iv = inv_of(v[pc]); v = [R((e * iv).as_expr()) for e in v]
            for k, b in enumerate(basis):
                if not b[pc].is_zero:
                    f = b[pc]; basis[k] = [R((a - f * bb).as_expr()) for a, bb in zip(b, v)]
            basis.append(v); pivs.append(pc)
            if len(basis) == D * D:
                break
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


def check_family(name, cfun, m, nsub=3, seed=7):
    csym0 = [sp.sympify(v) for v in cfun(p)]
    d0 = graded_mod(csym0, m, None)
    if d0:
        print(f"{name}: supp f lies in {d0}Z for EVERY p (identically in p) -> whole family graded -> not normal (Lemma 6)", flush=True)
        return True
    best, gens = generic_compositions(cfun, m)
    pairs = [(a, cc) for a in range(N + 1) for cc in range(N + 1 - a) if (N - a - cc) in best]
    rng = random.Random(seed); t0 = 1000003 // 7 + 12345
    u, w, s = seqs(cfun(t0), m, N + 1)
    subsets = []
    for _ in range(nsub):
        order = pairs[:]; rng.shuffle(order)
        used = rank_mod([row_value(u, w, s, a, cc, best[N - a - cc]) for a, cc in order])
        assert len(used) == D * D, f"generic rank {len(used)} < 25"
        subsets.append([order[i] for i in used])
    deg = D * D * N
    xs = list(range(-(deg // 2), deg - deg // 2 + 1))
    vals = [[] for _ in subsets]
    for t in xs:
        u, w, s = seqs(cfun(t), m, N + 1)
        for k, sub in enumerate(subsets):
            vals[k].append(bareiss_det([row_value(u, w, s, a, cc, best[N - a - cc]) for a, cc in sub]))
    dets = [newton_interp(xs, v) for v in vals]
    g = dets[0]
    for d in dets[1:]:
        g = sp.gcd(g, d)
    csym = [sp.sympify(v) for v in cfun(p)]
    hd = hankel_det(csym, m)
    print(f"{name}: G_gen gens {gens[:8]}..., degrees {[d.degree() for d in dets]}, gcd = {sp.factor(g.as_expr())}, "
          f"Hankel det = {sp.factor(hd)}", flush=True)
    if g.degree() == 0:
        assert not g.is_zero
        print("  -> S_n = M_D for every parameter value", flush=True)
        return True
    ok = True
    for qf, _ in sp.factor_list(g.as_expr())[1]:
        if sp.rem(hd, qf, p) == 0:
            print(f"  factor {qf}: Hankel det vanishes -> y not cyclic -> not normal", flush=True); continue
        d = graded_mod(csym, m, qf)
        if d:
            print(f"  factor {qf}: supp f lies in {d}Z -> graded -> not normal (Lemma 6)", flush=True); continue
        n = span_full_mod(csym, m, qf)
        print(f"  factor {qf}: Hankel det nonzero, not graded; full span S_n reached at n = {n}", flush=True)
        ok &= (n is not None and n <= NLEN)
    return ok


def check_point(name, c, m, q=None):
    csym = [sp.sympify(v) for v in c]
    if q is None:
        d0 = graded_mod(csym, m, None)
        if d0:
            print(f"{name}: supp f lies in {d0}Z -> graded -> not normal (Lemma 6)", flush=True)
            return True
    n = span_full_mod(csym, m, q)
    print(f"{name}: full span at n = {n}", flush=True)
    return n is not None and n <= NLEN


# chi = t^D + c_{D-1} t^{D-1} + ... + c_1 t + c_0 ; tuples are (c_0, ..., c_{D-1})
if D == 5:
    FAMILIES = [
        ("m=4: chi = t^5 + t^4 + p t^3 + p t^2", lambda t: (0, 0, t, t, 1), 4),
        ("m=3: chi = t^5 + t^4 + p t^3", lambda t: (0, 0, 0, t, 1), 3),
    ]
    POINTS = [
        ("m=5: chi = t^5 + t^2", (0, 0, 1, 0, 0), 5, None),
        ("m=5: chi = t^5 + t", (0, 1, 0, 0, 0), 5, None),
        ("m=5: chi = t^5 + t^3 + phi t, phi^2 - 3 phi + 1 = 0", (0, p, 0, 1, 0), 5, p**2 - 3 * p + 1),
        ("m=5: chi = t^5 + t^4 + t^3 + t^2 + t (Theorem 5)", (0, 1, 1, 1, 1), 5, None),
        ("m=4: chi = t^5 + t^4", (0, 0, 0, 0, 1), 4, None),
        ("m=4: chi = t^5 + t^3", (0, 0, 0, 1, 0), 4, None),
        ("m=4: chi = t^5 + 1", (1, 0, 0, 0, 0), 4, None),
        ("m=3: chi = t^5 + t^3", (0, 0, 0, 1, 0), 3, None),
    ]
else:
    raise SystemExit('d5_complete.py is the hand-written D = 5 check; use rank1_auto.py for other D')
NONNORMAL = [(f"m={m} chi = t^{D}", (0,) * D, m) for m in range(3, D + 1)]

if __name__ == "__main__":
    res = [check_point(*pt) for pt in POINTS]
    res += [check_family(*f) for f in FAMILIES]
    for name, c, m in NONNORMAL:
        print(f"control {name}: graded with d = {graded_mod([sp.Integer(v) for v in c], m, None)}; full span at n = {span_full_mod([sp.Integer(v) for v in c], m, None, nmax=30)} (None = never, up to 30)")
    print(f"ALL D = {D} CASE-B STRATA (m >= 3) SATISFY i <= {NLEN}:", all(res))
