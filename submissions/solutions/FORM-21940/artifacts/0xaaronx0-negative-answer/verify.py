#!/usr/bin/env python3
"""
FORM-21940  --  verification script (python3, standard library only).

Question (De Koninck - Katai 2021, diagonal case): let M = diag(m_1..m_k) satisfy
the paper's standing hypothesis (k distinct eigenvalues with
|lambda_1| > ... > |lambda_k| > 1, i.e. the |m_j| are pairwise distinct and > 1),
and let A be a complete residue system (CRS) mod M Z^k with 0 in A and
gcd of the j-th coordinates of the nonzero digits = 1 for every j.
Is (A, M) then always a just touching covering system (JTCS), i.e.
lambda(H) = 1, where H = { sum_{j>=1} M^{-j} b_j : b_j in A } ?

Answer checked here: NO.  Main example: M = diag(2,5),
A = {(b,b) : 0 <= b <= 9}, L = {x == y mod 3}  (2 == 5 mod 3, so M L <= L).
The note writes Lambda for this L (the paper uses the letter L for M Z^k).

Part I   : examples that satisfy the paper's hypotheses (distinct |m_j|).
Part II  : scalar matrices m I_k (repeated eigenvalue).  These are OUTSIDE the
           paper's hypotheses and are kept only for comparison.
Sweep    : all diag(m1,m2), 2 <= m_i <= 9, reported separately for m1 != m2
           (inside the hypotheses) and m1 == m2 (outside).
Vandermonde: k >= 3, pairwise coprime m_i, digits (b,...,b): finite facts for
           the lower bound lambda(H) >= prod_{i<j} |m_i - m_j|.
Remark   : escape-case check (Proposition 5.1 of solution.md).

What the script does (all "finite facts" are checked in exact integer arithmetic):
  (F1) A is a CRS mod M Z^k and contains 0;
  (F2) the coordinate-gcd condition holds;
  (F3) A is contained in L = {x : x_i == x_j (mod p)};
  (F4) M L is contained in L (checked on a generating set of L) and the
       generators really generate L (det = +-[Z^k:L]);
  (F5) [Z^k : L] = p (counted on residues mod p, legitimate because pZ^k <= L);
  (F6) A is a CRS of L / M L, and D_n = A + M A + ... + M^{n-1} A is a CRS of
       L / M^n L for n = 1, 2, 3 (this is the lemma D_n + M^n L = L);
  (H)  for the main example: every finite fact used in the HAND proof of
       lambda(H) = 3 (solution.md, Theorem 3.9): the parallelogram containing H,
       the 13 candidates, the pruning, the successor table with multiplicities,
       and det(10 I - C') != 0 (so the only solution of 10 f = C' f is f = 0);
  (E)  EXACT value of lambda(H): with the neighbour ("contact") graph on the
       lattice L one gets an integer certificate  max_row_sum(C'^K) < t^K,
       which (see solution.md, Section 3) proves that the translates H + l,
       l in L, are measure-disjoint; together with H + L = R^k this gives
       lambda(H) = covolume(L) = [Z^k : L]  exactly.
       As a control, the same computation over the full lattice Z^k does NOT
       give a certificate (the growth rate is exactly t, as it must be when
       lambda(H) > 1), while for the unit-square digit set it does.
  (N)  NUMERICAL estimate: Monte Carlo average over x in [0,1)^2 of the
       multiplicity N_n(x) = #{g in Z^2 : x - g in H_n}, where
       H_n = M^{-n}(D_n + B0) (B0 an M-invariant box) is an outer
       approximation, H_n decreasing to H; so E[N_n] = lambda(H_n) -> lambda(H)
       from above, and min N_n >= min N >= [Z^2 : L].  Exact rational
       arithmetic is used for the points (denominator 2^61 - 1).
"""

import itertools
import math
import random
import sys
from collections import Counter
from fractions import Fraction
from functools import reduce

# ----------------------------------------------------------------------------
# small helpers
# ----------------------------------------------------------------------------


def prod(xs):
    return reduce(lambda a, b: a * b, xs, 1)


def vadd(x, y):
    return tuple(a + b for a, b in zip(x, y))


def vsub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mapply(m, x):  # M = diag(m) applied to x
    return tuple(mi * xi for mi, xi in zip(m, x))


def det_int(rows):
    """exact determinant of a square integer matrix (Fraction Gaussian elim.)"""
    n = len(rows)
    a = [[Fraction(v) for v in r] for r in rows]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if a[r][c] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            det = -det
        det *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            if f:
                for cc in range(c, n):
                    a[r][cc] -= f * a[c][cc]
    assert det.denominator == 1
    return int(det)


# A lattice is either None (= Z^k) or a triple (i, j, p) meaning
#   L = { x in Z^k : x_i == x_j (mod p) }.


def in_lat(x, L):
    if L is None:
        return True
    i, j, p = L
    return (x[i] - x[j]) % p == 0


def lat_index(k, L):
    """[Z^k : L], computed by counting residues mod p (valid since pZ^k <= L)."""
    if L is None:
        return 1
    p = L[2]
    cnt = sum(1 for x in itertools.product(range(p), repeat=k) if in_lat(x, L))
    assert (p ** k) % cnt == 0
    return p ** k // cnt


def lat_generators(k, L):
    """k vectors generating L = {x_i == x_j mod p}: e_l (l != i,j), e_i+e_j, p e_i."""
    i, j, p = L
    gens = []
    for l in range(k):
        if l not in (i, j):
            gens.append(tuple(1 if r == l else 0 for r in range(k)))
    gens.append(tuple(1 if r in (i, j) else 0 for r in range(k)))
    gens.append(tuple(p if r == i else 0 for r in range(k)))
    return gens


def in_ML(x, m, L):
    """is x in M L ?  (M diagonal)"""
    if any(xi % mi != 0 for xi, mi in zip(x, m)):
        return False
    y = tuple(xi // mi for xi, mi in zip(x, m))
    return in_lat(y, L)


def in_MnL(x, m, n, L):
    mn = tuple(mi ** n for mi in m)
    return in_ML(x, mn, L)


# ----------------------------------------------------------------------------
# (F) finite facts
# ----------------------------------------------------------------------------


def finite_checks(name, m, A, L, verbose=True):
    k = len(m)
    t = prod(abs(mi) for mi in m)
    ok = True
    out = []
    # F1
    keys = [tuple(a_i % abs(mi) for a_i, mi in zip(a, m)) for a in A]
    f1 = len(A) == t and len(set(keys)) == t and tuple([0] * k) in A
    out.append(("F1 CRS mod M, 0 in A", f1))
    # F2
    nz = [a for a in A if any(a)]
    gcds = [reduce(math.gcd, [abs(a[j]) for a in nz], 0) for j in range(k)]
    f2 = all(g == 1 for g in gcds)
    out.append(("F2 coordinate gcds = %s" % gcds, f2))
    # F3
    f3 = all(in_lat(a, L) for a in A)
    out.append(("F3 A subset L", f3))
    # F4
    gens = lat_generators(k, L)
    f4a = all(in_lat(g, L) for g in gens)
    f4b = all(in_lat(mapply(m, g), L) for g in gens)
    idx = lat_index(k, L)
    f4c = abs(det_int(gens)) == idx
    f4 = f4a and f4b and f4c
    out.append(("F4 M L subset L (generators generate L: %s)" % f4c, f4))
    # F5
    f5 = idx == L[2]
    out.append(("F5 [Z^k:L] = %d" % idx, f5))
    # F6
    f6 = True
    Dn = [tuple([0] * k)]
    Mn = tuple([1] * k)
    for n in range(1, 4):
        Dn = [vadd(d, mapply(Mn, a)) for d in Dn for a in A]  # D_n = D_{n-1} + M^{n-1} A
        Mn = mapply(m, Mn)
        if len(Dn) != t ** n:
            f6 = False
        if not all(in_lat(d, L) for d in Dn):
            f6 = False
        # pairwise incongruent mod M^n L ; enough to test classes mod M^n Z^k
        # first (equal classes mod M^n Z^k would already be a collision).
        seen = {}
        for d in Dn:
            key = tuple(di % mi for di, mi in zip(d, Mn))
            seen.setdefault(key, []).append(d)
        for key, lst in seen.items():
            for d1, d2 in itertools.combinations(lst, 2):
                if in_MnL(vsub(d1, d2), m, n, L):
                    f6 = False
        if n == 1:
            # [L : M L] = |det M| = t and |A| = t, pairwise incongruent => CRS
            pass
    out.append(("F6 D_n is a CRS of L/M^n L for n=1,2,3", f6))
    ok = all(v for _, v in out)
    if verbose:
        print("  finite facts for %s:" % name)
        for s, v in out:
            print("    [%s] %s" % ("ok" if v else "FAIL", s))
    return ok


# ----------------------------------------------------------------------------
# (E) exact measure via neighbour graph certificate
# ----------------------------------------------------------------------------


def neighbour_certificate(m, A, L, kmax=400):
    """
    Returns dict with
      size    : |Gamma_max \\ {0}|  (finite superset of the support of
                f(g) = lambda(H cap (H+g)), g in Lambda \\ {0}),
      cert_K  : smallest K with max row sum of C'^K < t^K (None if not found),
      ratio   : growth-rate estimate of C'^K (power iteration).
    Lambda = L (or Z^k if L is None).
    """
    k = len(m)
    t = prod(abs(mi) for mi in m)
    w = []
    for idx, mi in enumerate(m):
        col = [a[idx] for a in A]
        if mi > 0:
            width = Fraction(max(col) - min(col), mi - 1)
        else:
            width = Fraction(2 * max(abs(c) for c in col), abs(mi) - 1)
        w.append(math.floor(width))
    zero = tuple([0] * k)
    cands = set(
        g
        for g in itertools.product(*[range(-wi, wi + 1) for wi in w])
        if in_lat(g, L)
    )
    deltas = Counter(vsub(d2, d1) for d1 in A for d2 in A)  # d' - d, multiplicity
    S = set(cands)
    while True:
        S2 = set(g for g in S if any(vadd(mapply(m, g), dl) in S for dl in deltas))
        if S2 == S:
            break
        S = S2
    contains_zero = zero in S
    Sp = S - {zero}
    rows = {}
    for g in Sp:
        mg = mapply(m, g)
        r = []
        for dl, mult in deltas.items():
            g2 = vadd(mg, dl)
            assert g2 != zero  # impossible for g != 0 (standard digit set)
            if g2 in Sp:
                r.append((g2, mult))
        rows[g] = r
    res = {"size": len(Sp), "cert_K": None, "ratio": None, "zero_in": contains_zero,
           "cands": len(cands)}
    if not Sp:
        res["cert_K"] = 0
        res["ratio"] = 0.0
        return res
    v = {g: 1 for g in Sp}
    prev = None
    for K in range(1, kmax + 1):
        v = {g: sum(mult * v[g2] for g2, mult in rows[g]) for g in Sp}
        mx = max(v.values())
        if prev:
            res["ratio"] = mx / prev if prev else None
        prev = mx
        if mx < t ** K and res["cert_K"] is None:
            res["cert_K"] = K
            res["cert_max"] = mx
            res["cert_tK"] = t ** K
            break
        if mx == 0:
            res["cert_K"] = K
            res["cert_max"] = 0
            res["cert_tK"] = t ** K
            break
    # growth-rate estimate (independent of certificate): run a few more steps
    w2 = {g: 1 for g in Sp}
    m1 = None
    for K in range(1, 120):
        w2 = {g: sum(mult * w2[g2] for g2, mult in rows[g]) for g in Sp}
        mx = max(w2.values())
        if mx == 0:
            res["ratio"] = 0.0
            break
        if m1 is not None:
            res["ratio"] = (mx / m1)
        m1 = mx
        # renormalise to keep numbers small
        if mx > 10 ** 30:
            s = mx // 10 ** 10
            w2 = {g: val // s for g, val in w2.items()}
            m1 = max(w2.values())
    return res


# ----------------------------------------------------------------------------
# (N) Monte Carlo multiplicity estimate (2-D, positive diagonal entries)
# ----------------------------------------------------------------------------

QDEN = (1 << 61) - 1  # prime denominator, coprime to every m_i used here


def mc_estimate(m, A, L, levels, samples, seed=12345):
    k = len(m)
    assert all(mi > 0 for mi in m)
    lo = [Fraction(min(a[i] for a in A), m[i] - 1) for i in range(k)]
    hi = [Fraction(max(a[i] for a in A), m[i] - 1) for i in range(k)]
    amin = [min(a[i] for a in A) for i in range(k)]
    amax = [max(a[i] for a in A) for i in range(k)]
    Q = QDEN
    # B0 = prod [lo_i, hi_i] satisfies M^{-1}(a + B0) <= B0 for every a in A
    for a in A:
        for i in range(k):
            assert (a[i] + lo[i]) / m[i] >= lo[i] and (a[i] + hi[i]) / m[i] <= hi[i]

    def inbox(Y):  # Y/Q in B0 ?
        for i in range(k):
            if (m[i] - 1) * Y[i] < amin[i] * Q or (m[i] - 1) * Y[i] > amax[i] * Q:
                return False
        return True

    def inH(Y, n):
        if not inbox(Y):
            return False
        if n == 0:
            return True
        for a in A:
            Y2 = tuple(m[i] * Y[i] - a[i] * Q for i in range(k))
            if inH(Y2, n - 1):
                return True
        return False

    rng = random.Random(seed)
    p = L[2] if L is not None else 1
    tot = 0
    tot2 = 0
    mn = None
    coset_min = [None] * p
    coset_tot = [0] * p
    for _ in range(samples):
        X = tuple(rng.randrange(Q) for _ in range(k))
        # gamma ranges: x - gamma in B0  <=>  x - hi <= gamma <= x - lo
        ranges = []
        for i in range(k):
            x = Fraction(X[i], Q)
            ranges.append(range(math.ceil(x - hi[i]), math.floor(x - lo[i]) + 1))
        N = 0
        per = [0] * p
        for g in itertools.product(*ranges):
            Y = tuple(X[i] - g[i] * Q for i in range(k))
            if inH(Y, levels):
                N += 1
                c = 0 if L is None else (g[L[0]] - g[L[1]]) % p
                per[c] += 1
        tot += N
        tot2 += N * N
        mn = N if mn is None else min(mn, N)
        for c in range(p):
            coset_tot[c] += per[c]
            coset_min[c] = per[c] if coset_min[c] is None else min(coset_min[c], per[c])
    mean = tot / samples
    var = tot2 / samples - mean * mean
    se = math.sqrt(max(var, 0) / samples)
    return mean, se, mn, coset_min, [ct / samples for ct in coset_tot]


# ----------------------------------------------------------------------------
# general construction (Theorem 4.1 of solution.md)
# ----------------------------------------------------------------------------


def construct_digits(m, i, j, p):
    """
    CRS A of Z^k / M Z^k inside L = {x_i == x_j mod p}, containing 0 and (1,..,1).
    Requires p prime, p !| m_i, p | m_i - m_j.  Representative of the class r
    (0 <= r_l < |m_l|) is r + m_i c e_i, c in {0..p-1} with r_i + m_i c == r_j (p).
    """
    k = len(m)
    assert m[i] % p != 0 and (m[i] - m[j]) % p == 0
    inv = pow(m[i] % p, -1, p)
    A = []
    for r in itertools.product(*[range(abs(ml)) for ml in m]):
        c = ((r[j] - r[i]) * inv) % p
        a = list(r)
        a[i] += m[i] * c
        A.append(tuple(a))
    assert tuple([0] * k) in A and tuple([1] * k) in A
    return A


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, int(n ** 0.5) + 1))


# ----------------------------------------------------------------------------
# (H) hand proof of lambda(H) = 3 for the main example: re-check its finite data
# ----------------------------------------------------------------------------


def hand_proof_main():
    """
    M = diag(2,5), A = {(b,b) : 0 <= b <= 9}, Lambda = {x == y mod 3}.
    Re-checks, in exact arithmetic, each finite fact used in solution.md, Theorem 3.9.
    """
    m = (2, 5)
    A = [(b, b) for b in range(10)]
    t = 10
    F = Fraction
    out = []

    # (a) P = {0 <= y <= 9/4, 0 <= 2x - 5y <= 27/4} is the parallelogram with the
    #     four vertices below, and x -> M^{-1}(x + a) maps P into P for every a in A
    #     (enough to check the vertices: P is convex and the maps are affine).
    def inP(x, y):
        return 0 <= y <= F(9, 4) and 0 <= 2 * x - 5 * y <= F(27, 4)

    verts = [(F(0), F(0)), (F(27, 8), F(0)), (F(9), F(9, 4)), (F(45, 8), F(9, 4))]
    tight = all(
        sum([y == 0, y == F(9, 4), 2 * x - 5 * y == 0, 2 * x - 5 * y == F(27, 4)]) == 2
        for x, y in verts
    )
    okP = tight and all(inP(*v) for v in verts) and all(
        inP((x + a[0]) / 2, (y + a[1]) / 5) for (x, y) in verts for a in A
    )
    # the series form: 2x - 5y = sum_{j>=2} (2^{1-j} - 5^{1-j}) b_j, coefficients
    # >= 0 with sum 1 - 1/4 = 3/4, so 2x - 5y in [0, 27/4]; y in [0, 9/4].
    coeff_sum = F(1) - F(1, 4)
    okP = okP and coeff_sum * 9 == F(27, 4)
    out.append(("H lies in the parallelogram 0<=y<=9/4, 0<=2x-5y<=27/4", okP))

    # (b) candidates C0 = {g in Lambda : |g2| <= 2, |2 g1 - 5 g2| <= 6}  (13 points)
    C0 = set(
        g for g in itertools.product(range(-20, 21), range(-2, 3))
        if (g[0] - g[1]) % 3 == 0 and abs(2 * g[0] - 5 * g[1]) <= 6
    )
    pos = [(1, 1), (3, 0), (4, 1), (5, 2), (8, 2)]
    expC0 = {(0, 0), (2, 2), (-2, -2)} | set(pos) | set((-a, -b) for a, b in pos)
    out.append(("C0 = {0, +-(1,1), +-(3,0), +-(4,1), +-(2,2), +-(5,2), +-(8,2)} "
                "(%d points)" % len(C0), C0 == expC0))

    # (c) differences d' - d = (s,s), multiplicity 10 - |s|
    deltas = Counter(vsub(d2, d1) for d1 in A for d2 in A)
    out.append(("A - A = {(s,s)} with multiplicity 10-|s|",
                deltas == Counter({(s, s): 10 - abs(s) for s in range(-9, 10)})))

    # (d) pruning: +-(2,2) have no successor in C0; S* = C0 \ {+-(2,2)} is stable
    def succ(g, S):
        mg = mapply(m, g)
        c = Counter()
        for dl, mult in deltas.items():
            g2 = vadd(mg, dl)
            if g2 in S:
                c[g2] += mult
        return c

    Sstar = C0 - {(2, 2), (-2, -2)}
    okprune = (not succ((2, 2), C0)) and (not succ((-2, -2), C0)) and all(
        succ(g, Sstar) for g in Sstar
    )
    out.append(("pruning removes exactly +-(2,2); S* (11 points) is stable", okprune))

    # (e) successor table on S* \ {0} (positive representatives; -g is the mirror image)
    exp_table = {
        (8, 2): {(8, 2): 2},
        (3, 0): {(8, 2): 8},
        (5, 2): {(1, 1): 1},
        (4, 1): {(3, 0): 5, (4, 1): 6, (5, 2): 7},
        (1, 1): {(-5, -2): 3, (-4, -1): 4, (-3, 0): 5},
    }
    oktab = all(dict(succ(g, Sstar)) == exp_table[g] for g in pos) and all(
        dict(succ((-a, -b), Sstar)) == {(-u, -v): c for (u, v), c in exp_table[(a, b)].items()}
        for a, b in pos
    )
    okzero = all((0, 0) not in succ(g, Sstar) for g in Sstar if g != (0, 0))
    out.append(("successor table with multiplicities as in Theorem 3.9", oktab))
    out.append(("M g + d' - d != 0 for g != 0", okzero))

    # (f) exact linear algebra: 10 f = C' f on S* \ {0} has only f = 0
    pts = sorted(Sstar - {(0, 0)})
    T = [[(t if g == h else 0) - succ(g, Sstar).get(h, 0) for h in pts] for g in pts]
    dT = det_int(T)
    out.append(("det(10 I - C') on S*\\{0} = %d (nonzero => f = 0 on Lambda\\{0})" % dT,
                dT != 0))

    print("  hand-proof data for Theorem 3.9 (lambda(H) = 3 exactly):")
    for s, v in out:
        print("    [%s] %s" % ("ok" if v else "FAIL", s))
    return all(v for _, v in out)


# ----------------------------------------------------------------------------
# Vandermonde lower bound for diagonal digit sets (Corollary 4.2 of solution.md)
# ----------------------------------------------------------------------------


def vandermonde_checks(m):
    """
    M = diag(m), m_i pairwise coprime with pairwise distinct |m_i| >= 2,
    A = {(b,...,b) : 0 <= b < t}.  Checks: A is a CRS mod M containing 0 and
    (1,...,1); Lambda_V = span(v, Mv, ..., M^{k-1} v), v = (1,...,1), is
    M-invariant (M^k v has integer coordinates in that basis) and has index
    |det V| = prod_{i<j} |m_j - m_i|.  Theorem 3.3 then gives lambda(H) >= index.
    """
    k = len(m)
    t = prod(abs(mi) for mi in m)
    hyp = len(set(abs(x) for x in m)) == k and all(abs(x) >= 2 for x in m)
    cop = all(math.gcd(m[i], m[j]) == 1 for i in range(k) for j in range(i + 1, k))
    crs = len(set(tuple(b % abs(mi) for mi in m) for b in range(t))) == t
    v = tuple([1] * k)
    cols = [v]
    for _ in range(1, k):
        cols.append(mapply(m, cols[-1]))
    V = [[cols[r][i] for r in range(k)] for i in range(k)]
    dV = det_int(V)
    vdm = prod(m[j] - m[i] for i in range(k) for j in range(i + 1, k))
    w = mapply(m, cols[-1])  # M^k v
    coords = []
    for r in range(k):
        Vr = [[(w[i] if c == r else V[i][c]) for c in range(k)] for i in range(k)]
        coords.append(Fraction(det_int(Vr), dV))
    inv = all(c.denominator == 1 for c in coords)
    ok = hyp and cop and crs and dV == vdm and inv
    print("  diag%s: hypotheses %s, pairwise coprime %s, (b,..,b) is a CRS %s, "
          "M^k v in Lambda_V %s, [Z^k:Lambda_V] = |det V| = %d  => lambda(H) >= %d"
          % (str(tuple(m)), hyp, cop, crs, inv, abs(dV), abs(dV)))
    return ok


# ----------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------


def report_exact(name, m, A, L, expect_index):
    t = prod(abs(mi) for mi in m)
    rL = neighbour_certificate(m, A, L)
    rZ = neighbour_certificate(m, A, None)
    print("  exact measure via contact graph on L (t = %d):" % t)
    print("    candidates in L-box: %d, |Gamma_max \\ {0}| = %d, growth rate ~ %.6f"
          % (rL["cands"], rL["size"], rL["ratio"] if rL["ratio"] is not None else -1))
    if rL["cert_K"] is not None:
        print("    CERTIFICATE: K = %d, max row sum of C'^K = %d < t^K = %d"
              % (rL["cert_K"], rL.get("cert_max", 0), rL.get("cert_tK", 1)))
        print("    => translates H + l (l in L) pairwise measure-disjoint, H + L = R^k,")
        print("    => lambda(H) = [Z^k : L] = %d  EXACTLY." % expect_index)
    else:
        print("    no certificate found (only lambda(H) >= %d is proved)" % expect_index)
    print("  control: same computation on the full lattice Z^k:")
    print("    |Gamma_max \\ {0}| = %d, growth rate ~ %.6f (t = %d), certificate: %s"
          % (rZ["size"], rZ["ratio"] if rZ["ratio"] is not None else -1, t,
             "none (as expected, lambda>1)" if rZ["cert_K"] is None else "K=%d ?!" % rZ["cert_K"]))
    return rL["cert_K"] is not None, rZ["cert_K"] is None


def main():
    allok = True
    print("=" * 78)
    print("FORM-21940: diagonal M, coordinate-gcd condition does NOT imply JTCS")
    print("=" * 78)

    # ---------------- control: unit square ----------------
    print("\n[control] M = 2I_2, A = {(0,0),(1,0),(0,1),(1,1)}  (H = unit square, lambda = 1)")
    r = neighbour_certificate((2, 2), [(0, 0), (1, 0), (0, 1), (1, 1)], None)
    print("  contact graph on Z^2: |Gamma_max\\{0}| = %d, growth ~ %.4f, certificate K = %s"
          % (r["size"], r["ratio"], r["cert_K"]))
    allok &= r["cert_K"] is not None

    ex_in = [
        ("MAIN  M=diag(2,5), A={(b,b): 0<=b<=9}, L={x==y mod 3}",
         (2, 5), [(b, b) for b in range(10)], (0, 1, 3)),
        ("M=diag(2,5), scout digits, L={x==y mod 3}",
         (2, 5), [(0, 0), (3, 0), (4, 1), (1, 1), (2, 2), (5, 2), (0, 3), (3, 3), (4, 4), (1, 4)],
         (0, 1, 3)),
        ("M=diag(2,5), digits of Theorem 4.1(b), L={x==y mod 3}",
         (2, 5), construct_digits((2, 5), 0, 1, 3), (0, 1, 3)),
    ]
    for (m1, m2) in [(3, 5), (2, 9), (3, 8), (5, 9), (7, 9)]:
        g = abs(m1 - m2)
        ex_in.append(("M=diag(%d,%d), A={(b,b): 0<=b<%d}, L={x==y mod %d}" % (m1, m2, m1 * m2, g),
                      (m1, m2), [(b, b) for b in range(m1 * m2)], (0, 1, g)))

    ex_out = [
        ("M=2I_2, A={(0,0),(1,1),(1,-2),(-2,1)}, L={x==y mod 3}  [earlier draft's example]",
         (2, 2), [(0, 0), (1, 1), (1, -2), (-2, 1)], (0, 1, 3)),
        ("M=2I_2, A={(0,0),(1,1),(3,0),(0,3)} (nonnegative digits)",
         (2, 2), [(0, 0), (1, 1), (3, 0), (0, 3)], (0, 1, 3)),
    ]
    for n in (5, 7, 9, 11):
        ex_out.append(("M=2I_2, A={(0,0),(1,1),(%d,0),(0,%d)}, L={x==y mod %d}" % (n, n, n),
                       (2, 2), [(0, 0), (1, 1), (n, 0), (0, n)], (0, 1, n)))
    for p in (5, 7):
        ex_out.append(("M=2I_2, A={(0,0),(1,1),(1,%d),(%d,1)}, L={x==y mod %d}" % (1 - p, 1 - p, p),
                       (2, 2), [(0, 0), (1, 1), (1, 1 - p), (1 - p, 1)], (0, 1, p)))
    ex_out.append(("M=3I_2, constructed digits, L={x==y mod 2}",
                   (3, 3), construct_digits((3, 3), 0, 1, 2), (0, 1, 2)))
    ex_out.append(("M=2I_3, constructed digits, L={x1==x2 mod 3}",
                   (2, 2, 2), construct_digits((2, 2, 2), 0, 1, 3), (0, 1, 3)))
    ex_out.append(("M=diag(2,2,3), constructed digits, L={x1==x2 mod 3}",
                   (2, 2, 3), construct_digits((2, 2, 3), 0, 1, 3), (0, 1, 3)))

    def run_example(tag, name, m, A, L, mc_levels, hand=False):
        ok_all = True
        print("\n[%s] %s" % (tag, name))
        print("  A =", A)
        ok_all &= finite_checks(name, m, A, L)
        index = lat_index(len(m), L)
        print("  => (Theorem 3.3) H + L = R^k, every x lies in >= %d translates H+g, "
              "lambda(H) >= %d, NOT a JTCS." % (index, index))
        if hand:
            ok_all &= hand_proof_main()
        c1, c2 = report_exact(name, m, A, L, index)
        ok_all &= c1 and c2
        for levels in mc_levels:
            samples = 3000
            mean, se, mn, cmin, cmean = mc_estimate(m, A, L, levels, samples)
            print("  Monte Carlo, level n=%2d, %d pts: lambda(H_n) ~ %.4f +- %.4f, "
                  "min N_n = %d, per-L-coset min %s, mean %s"
                  % (levels, samples, mean, se, mn, cmin,
                     ["%.3f" % c for c in cmean]))
            ok_all &= mn >= index and min(cmin) >= 1
        return ok_all

    print("\n" + "-" * 78)
    print("PART I: examples satisfying the paper's hypotheses")
    print("        (M = diag(m_1..m_k), |m_j| > 1 pairwise distinct = k distinct eigenvalues")
    print("        of distinct modulus)")
    print("-" * 78)
    for idx, (name, m, A, L) in enumerate(ex_in):
        mc = (8, 14, 22) if idx == 0 else ((8, 14) if idx == 1 else ())
        allok &= run_example("I.%d" % idx, name, m, A, L, mc, hand=(idx == 0))

    print("\n" + "-" * 78)
    print("PART II: scalar matrices m I_k (repeated eigenvalue): OUTSIDE the paper's")
    print("         hypotheses, kept for comparison only")
    print("-" * 78)
    for idx, (name, m, A, L) in enumerate(ex_out):
        mc = (8, 14) if idx == 0 else ()
        allok &= run_example("II.%d" % idx, name, m, A, L, mc)

    # ---------------- Vandermonde lower bound, k >= 3 ----------------
    print("\n[vandermonde] diagonal digit sets (b,...,b), pairwise coprime m_i (Corollary 4.2)")
    for m in [(2, 3, 5), (3, 5, 7), (2, 3, 5, 7)]:
        allok &= vandermonde_checks(m)

    # ---------------- sweep over diagonal 2x2 matrices ----------------
    print("\n[sweep] all M = diag(m1,m2), 2 <= m1,m2 <= 9, and every prime p <= 13 with")
    print("        p !| m1 and p | m1 - m2: constructed digit set, finite facts + exact lambda")
    nfound = 0
    nexact = 0
    nfound_d = 0
    nexact_d = 0
    sweep_ok = True
    escape = []
    for m1 in range(2, 10):
        for m2 in range(2, 10):
            ps = [p for p in range(2, 14) if is_prime(p) and m1 % p and (m1 - m2) % p == 0]
            if not ps:
                escape.append((m1, m2))
                continue
            for p in ps:
                m = (m1, m2)
                A = construct_digits(m, 0, 1, p)
                ok = finite_checks("", m, A, (0, 1, p), verbose=False)
                sweep_ok &= ok
                r = neighbour_certificate(m, A, (0, 1, p))
                nfound += 1
                nfound_d += m1 != m2
                if r["cert_K"] is not None:
                    nexact += 1
                    nexact_d += m1 != m2
                else:
                    print("    diag(%d,%d), p=%d: finite facts ok=%s, no exact certificate "
                          "(lambda >= %d only)" % (m1, m2, p, ok, p))
    allok &= sweep_ok
    print("  cases checked: %d, finite facts all ok: %s, exact lambda(H)=p certified in %d cases"
          % (nfound, sweep_ok, nexact))
    print("    of which m1 != m2 (inside the paper's hypotheses): %d cases, %d certified;"
          % (nfound_d, nexact_d))
    print("    m1 == m2 (scalar, outside the hypotheses): %d cases, %d certified"
          % (nfound - nfound_d, nexact - nexact_d))
    print("  pairs (m1,m2) in range NOT covered by the construction (no such p <= 13): %s" % escape)
    # every listed pair must satisfy the escape condition (E) exactly (no prime at all)
    def escape_cond(m1, m2):
        d = abs(m1 - m2)
        if d == 0:
            return False
        return all(m1 % q == 0 for q in range(2, d + 1) if is_prime(q) and d % q == 0)
    e_ok = all(escape_cond(a, b) for a, b in escape)
    print("  every uncovered pair satisfies the escape condition (E): %s" % e_ok)
    allok &= e_ok

    # ---------------- Remark (Prop. 5): escape case, gcd condition => Z[M,A] = Z^2 -----------
    print("\n[remark check] escape-case M: random admissible digit sets (gcd condition) have")
    print("               Z[M,A] = Z^2 (index of the M-invariant lattice generated by A is 1).")
    print("               Also reported (information only, not a claim): whether the contact")
    print("               graph on Z^2 certifies lambda(H) = 1 for these samples.")
    rng = random.Random(2021)
    n_tot = 0
    n_idx1 = 0
    n_cert = 0
    uncert = []
    for (m1, m2) in [(2, 3), (2, 4), (3, 4), (4, 5), (2, 6), (3, 2), (6, 7)]:
        m = (m1, m2)
        tries = 0
        got = 0
        while got < 6 and tries < 2000:
            tries += 1
            A = []
            for r in itertools.product(range(m1), range(m2)):
                if r == (0, 0):
                    A.append((0, 0))
                else:
                    A.append((r[0] + m1 * rng.randint(-1, 1), r[1] + m2 * rng.randint(-1, 1)))
            nz = [a for a in A if any(a)]
            if any(reduce(math.gcd, [abs(a[j]) for a in nz], 0) != 1 for j in range(2)):
                continue
            got += 1
            n_tot += 1
            gens = A + [mapply(m, a) for a in A]  # Cayley-Hamilton: A u MA generates Z[M,A]
            g = 0
            for u, v in itertools.combinations(gens, 2):
                g = math.gcd(g, abs(u[0] * v[1] - u[1] * v[0]))
            if g == 1:
                n_idx1 += 1
            r = neighbour_certificate(m, A, None, kmax=300)
            if r["cert_K"] is not None:
                n_cert += 1
            else:
                uncert.append((m, A, round(r["ratio"], 4) if r["ratio"] else r["ratio"]))
    print("  samples: %d, with [Z^2 : Z[M,A]] = 1: %d, lambda(H)=1 certified: %d"
          % (n_tot, n_idx1, n_cert))
    for u in uncert:
        print("    not certified (undecided here):", u)
    allok &= n_idx1 == n_tot

    print("\nALL CHECKS PASSED" if allok else "\nSOME CHECK FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
