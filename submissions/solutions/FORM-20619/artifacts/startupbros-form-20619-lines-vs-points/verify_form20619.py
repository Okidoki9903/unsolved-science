#!/usr/bin/env python3
"""Exact checks for FORM-20619 (Haridis, arXiv:2011.10700, Conjecture 1).

Claim proved in proof.md: a finite set L of n >= 3 real lines, not all
concurrent and not all parallel, has at least n-1 pairwise intersection
points.  With P = set of intersection points (the paper's rules (1),(2)),
k = |P| >= 3 forces both hypotheses, so n <= k+1.

Everything is integer / fractions.Fraction arithmetic; no floats.
A line is (a,b,c) meaning a*x + b*y = c, gcd 1, normalised.
The script runs the proof literally (ordinary-point lemma + induction) on
many instances and asserts every structural claim the proof makes.
"""
import itertools
import random
from fractions import Fraction as F
from math import gcd


def norm(a, b, c):
    g = gcd(gcd(abs(a), abs(b)), abs(c))
    a, b, c = a // g, b // g, c // g
    if a < 0 or (a == 0 and b < 0):
        a, b, c = -a, -b, -c
    return (a, b, c)


def meet(l, m):
    a, b, c = l
    d, e, f = m
    det = a * e - b * d
    if det == 0:
        return None
    return (F(c * e - b * f, det), F(a * f - c * d, det))


def on(p, l):
    return l[0] * p[0] + l[1] * p[1] == l[2]


def incidence(L):
    """point -> sorted tuple of indices of the lines through it (points on >= 2 lines)."""
    inc = {}
    for i, j in itertools.combinations(range(len(L)), 2):
        p = meet(L[i], L[j])
        if p is not None:
            inc.setdefault(p, set()).update((i, j))
    return {p: tuple(sorted(s)) for p, s in inc.items()}


def parallel(l, m):
    return l[0] * m[1] - l[1] * m[0] == 0


def concurrent(L):
    inc = incidence(L)
    return len(inc) == 1 and len(next(iter(inc.values()))) == len(L)


def all_parallel(L):
    return all(parallel(L[0], m) for m in L)


def good(L):
    return len(L) >= 2 and not concurrent(L) and not all_parallel(L)


def dist2(p, l):
    a, b, c = l
    v = a * p[0] + b * p[1] - c
    return v * v / (a * a + b * b)


def tcoord(p, l):
    """Coordinate of p along l (dot product with the direction (-b, a))."""
    return -l[1] * p[0] + l[0] * p[1]


def ordinary_point(L):
    """Lemma 1 of proof.md, executed literally: returns a point on exactly two lines of L."""
    inc = incidence(L)
    best = None
    for p in inc:
        for l in L:
            if not on(p, l):
                d = dist2(p, l)
                if best is None or d < best:
                    best = d
    assert best is not None and best > 0
    mins = [(p, l) for p in inc for l in L if not on(p, l) and dist2(p, l) == best]
    l = mins[0][1]
    p = min((q for (q, ll) in mins if ll == l), key=lambda q: tcoord(q, l))
    lines_p = [m for m in L if on(p, m)]
    par = [m for m in lines_p if parallel(m, l)]
    non = [m for m in lines_p if not parallel(m, l)]
    assert len(par) <= 1 and 1 <= len(non) <= 2  # claims (a),(b)
    if len(non) == 2:
        rs = [meet(l, m) for m in non]
        tp = tcoord(p, l)
        assert (tcoord(rs[0], l) - tp) * (tcoord(rs[1], l) - tp) < 0  # strictly opposite sides of the foot
    if len(lines_p) == 2:
        return p
    assert len(lines_p) == 3 and len(par) == 1 and len(non) == 2
    r = min((meet(l, m) for m in non), key=lambda q: tcoord(q, l))  # the left point r1
    assert tcoord(r, l) < tcoord(p, l)
    assert len(inc[r]) == 2, "left point r1 not ordinary"
    return r


def prove_count(L):
    """Run the induction of the theorem literally; assert |P| >= n-1 and each step's claims."""
    n = len(L)
    k = len(incidence(L))
    assert good(L)
    if n == 3:
        assert k >= 2
        return k
    p = ordinary_point(L)
    li, mi = incidence(L)[p]
    cands = [i for i in (li, mi) if good(L[:i] + L[i + 1:])]
    assert cands, "neither deletion keeps the hypotheses"
    i = cands[0]
    L2 = L[:i] + L[i + 1:]
    prove_count(L2)
    inc2 = incidence(L2)
    assert len(inc2) <= k - 1 and p not in inc2
    assert k >= n - 1
    return k


def all_lines(R):
    s = set()
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            if (a, b) == (0, 0):
                continue
            for c in range(-R, R + 1):
                s.add(norm(a, b, c))
    return sorted(s)


def lattice_lines(N):
    pts = [(x, y) for x in range(N) for y in range(N)]
    s = set()
    for (x1, y1), (x2, y2) in itertools.combinations(pts, 2):
        a, b = y2 - y1, x1 - x2
        s.add(norm(a, b, a * x1 + b * y1))
    return sorted(s)


def check_instance(S):
    k = len(incidence(S))
    assert k >= len(S) - 1
    if k >= 3:
        assert len(S) <= k + 1
    prove_count(S)


def main():
    random.seed(20619)
    checks = 0
    # 1. calibration: the paper's three families, for k = 3..11
    for k in range(3, 12):
        near = [norm(i + 1, -1, 0) for i in range(k - 1)] + [norm(0, 1, 1)]  # k-1 lines through O, plus y=1
        assert len(incidence(near)) == k and len(near) == k                  # near-pencil: k lines
        aug = near + [norm(0, 1, 0)]                                         # add y=0 through O, parallel to y=1
        assert len(incidence(aug)) == k and len(aug) == k + 1                # augmented: k+1 lines
        rail = [norm(0, 1, 0)] + [norm(1, 0, i) for i in range(k)]           # rail y=0, k transversals
        assert len(incidence(rail)) == k and len(rail) == k + 1              # railtrack: k+1 lines
        for S in (near, aug, rail):
            check_instance(S)
        checks += 3
    # 2. exhaustive over all subsets of the 12 lines with coefficients in {-1,0,1}
    L1 = all_lines(1)
    for n in range(3, len(L1) + 1):
        for S in itertools.combinations(L1, n):
            S = list(S)
            if good(S):
                check_instance(S)
                checks += 1
    # 3. exhaustive up to n = 4 over coefficients in {-2..2}
    L2 = all_lines(2)
    for n in range(3, 5):
        for S in itertools.combinations(L2, n):
            S = list(S)
            if good(S):
                check_instance(S)
                checks += 1
    # 4. random subsets of lines spanned by lattice points (many multiple points)
    for N, sizes, trials in ((4, range(4, 13), 3000), (5, range(4, 16), 3000), (6, range(6, 20), 1000)):
        LL = lattice_lines(N)
        for _ in range(trials):
            n = min(random.choice(list(sizes)), len(LL))
            S = random.sample(LL, n)
            if good(S):
                check_instance(S)
                checks += 1
    # 5. parallel class plus transversal: the bound n = k+1 is attained
    for n in range(4, 40):
        pa = [norm(0, 1, i) for i in range(n - 1)] + [norm(1, 0, 0)]
        assert len(incidence(pa)) == n - 1 and len(pa) == (n - 1) + 1
        check_instance(pa)
        checks += 1
    print("ALL PASS: %d exact checks, no counterexample; ordinary-point lemma and induction verified" % checks)


if __name__ == "__main__":
    main()
