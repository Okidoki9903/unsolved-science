#!/usr/bin/env python3
"""Exact verifier (Python standard library only) for the answer to Open Problem 6.1 of
arXiv:2303.11464v1 (Aksoy et al., "Seven open problems in applied combinatorics", Section 6,
"Price of Asynchrony").

Model (paper, Section 6): x_i^(t+1) = sum_j M_ij x_j^(t - delta_ji), delta_ii = 0.  For kappa >= max delta,
M^(delta,kappa) maps (x^(t), ..., x^(t-kappa)) to (x^(t+1), ..., x^(t-kappa+1)); by Lemma 6.1 its spectral
radius does not depend on kappa, and the paper writes M^(delta).  This script builds M^(delta,k) explicitly.

Open Problem 6.1: for real M with rho(M) = lam < 1 and delta in [k]^(l x l) with zero diagonal,
  Q1: is rho(M^(delta)) <= lam^(1/(k+1))?   Q2: if not, is there f:(0,1) x N -> (0,1) with rho(M^(delta)) <= f(lam,k)?

Part A (symmetric, ||M||_2 = rho(M)): M = lam*R, R = (1/3)[[-1,2,2],[2,-1,2],[2,2,-1]], 1x1 blocks,
  delta_ij = k (i != j).  Certifies rho(M^(delta)) > lam^(1/(k+1)) for every listed (lam, k), and
  rho(M^(delta)) > 1 for k = 1 and lam > 3/5.  (The proof file proves both for all lam in (0,1), k >= 1.)
Part B (symmetric, zero diagonal: block-Jacobi shape): the rational instances in zero_diag_instances.json.
  Certifies rho(M) < lam0 (lam0*I -+ M positive definite) and rho(M^(delta)) > r >= lam0^(1/(k+1)),
  or rho(M^(delta)) > 1 for the "diverge" instances.
Part C (unbounded): M = lam*I + T*N, N = [[1,-1],[1,-1]] (N^2 = 0), delta = [[0,k],[k,0]].
  Certifies chi_M = (x - lam)^2 (so rho(M) = lam) and rho(M^(delta)) > T for T in {10, 100, 1000}.
A real eigenvalue beyond r (or below -r) is certified by an exact sign change of the monic characteristic
polynomial chi of M^(delta,k): chi(r) < 0, or (-1)^deg chi(-r) < 0.
Exit status 0 only if every check passes.
"""
from fractions import Fraction as F
import json
import os
import sys


def matmul(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def charpoly(A):
    """Faddeev-LeVerrier: coefficients c[0..n] of det(zI - A) = sum c[i] z^(n-i), c[0] = 1."""
    n = len(A)
    c = [F(1)]
    Mk = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        Mk = [[Mk[i][j] + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        AM = matmul(A, Mk)
        c.append(-sum(AM[i][i] for i in range(n)) / k)
        Mk = AM
    return c


def peval(c, z):
    v = F(0)
    for a in c:
        v = v * z + a
    return v


def positive_definite(S):
    A = [row[:] for row in S]
    n = len(A)
    for i in range(n):
        if A[i][i] <= 0:
            return False
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return True


def delay_operator(M, delta, kappa):
    """1x1 blocks: x_i^(t+1) = sum_j M_ij x_j^(t - delta[j][i]); state (x^(t), ..., x^(t-kappa))."""
    n = len(M)
    N = (kappa + 1) * n
    A = [[F(0)] * N for _ in range(N)]
    for i in range(n):
        for j in range(n):
            A[i][delta[j][i] * n + j] += M[i][j]
    for s in range(kappa):
        for i in range(n):
            A[(s + 1) * n + i][s * n + i] = F(1)
    return A


def root_beyond(chi, r):
    deg = len(chi) - 1
    return chi[0] == 1 and (peval(chi, r) < 0 or ((-1) ** deg) * peval(chi, -r) < 0)


def rational_above_root(lam, k, digits=6):
    """Smallest m/10^digits whose (k+1)-th power exceeds lam."""
    den = 10 ** digits
    lo, hi = 0, den
    while lo < hi:
        mid = (lo + hi) // 2
        if F(mid, den) ** (k + 1) > lam:
            hi = mid
        else:
            lo = mid + 1
    return F(lo, den)


def part_a():
    ok = True
    R = [[F(-1, 3), F(2, 3), F(2, 3)], [F(2, 3), F(-1, 3), F(2, 3)], [F(2, 3), F(2, 3), F(-1, 3)]]
    RtR = matmul([list(r) for r in zip(*R)], R)
    ok &= all(RtR[i][j] == (1 if i == j else 0) for i in range(3) for j in range(3))
    ok &= all(R[i][j] == R[j][i] for i in range(3) for j in range(3))
    for lam in (F(1, 100), F(1, 10), F(1, 2), F(61, 100), F(7, 10), F(9, 10), F(99, 100)):
        M = [[lam * x for x in row] for row in R]
        # chi_M = (x - lam)(x + lam)^2 = x^3 + lam x^2 - lam^2 x - lam^3: eigenvalues lam, -lam, -lam
        spec = charpoly(M) == [F(1), lam, -lam ** 2, -lam ** 3]
        for k in range(1, 6):
            delta = [[0 if i == j else k for j in range(3)] for i in range(3)]
            chi = charpoly(delay_operator(M, delta, k))
            r = rational_above_root(lam, k)
            good = spec and r ** (k + 1) > lam and chi[0] == 1 and peval(chi, r) < 0
            msg = f"A lam={lam} k={k}: rho(M)=lam:{spec} chi({r})<0:{peval(chi, r) < 0}"
            if k == 1 and lam > F(3, 5):
                div = (len(chi) - 1) % 2 == 0 and peval(chi, F(-1)) < 0
                good &= div
                msg += f" | rho>1 via chi(-1)={peval(chi, F(-1))}<0:{div}"
            print(("PASS " if good else "FAIL ") + msg)
            ok &= good
    return ok


def part_b(path):
    ok = True
    data = json.load(open(path))
    for idx, inst in enumerate(data["instances"]):
        M = [[F(x) for x in row] for row in inst["M"]]
        delta, k = inst["delta"], int(inst["k"])
        lam0, r = F(inst["lam0"]), F(inst["r"])
        n = len(M)
        I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
        sym = all(M[i][j] == M[j][i] for i in range(n) for j in range(n))
        zdiag = all(M[i][i] == 0 for i in range(n))
        dok = all(delta[i][i] == 0 for i in range(n)) and all(0 <= delta[i][j] <= k for i in range(n) for j in range(n))
        rho_lt = (positive_definite([[lam0 * I[i][j] - M[i][j] for j in range(n)] for i in range(n)]) and
                  positive_definite([[lam0 * I[i][j] + M[i][j] for j in range(n)] for i in range(n)]))
        rok = (r ** (k + 1) >= lam0) if inst["claim"] == "bound" else (r == 1)
        beyond = root_beyond(charpoly(delay_operator(M, delta, k)), r)
        good = sym and zdiag and dok and rho_lt and rok and beyond
        print(f"{'PASS' if good else 'FAIL'} B#{idx} n={n} k={k} claim={inst['claim']} rho(M)<{lam0}:{rho_lt} "
              f"rho(M^delta)>{r}:{beyond} symmetric:{sym} zero_diagonal:{zdiag}")
        ok &= good
    return ok


def part_c():
    ok = True
    for lam in (F(1, 10), F(1, 2), F(9, 10)):
        for k in (1, 2, 3):
            for T in (10, 100, 1000):
                M = [[lam + T, F(-T)], [F(T), lam - T]]
                spec = charpoly(M) == [F(1), -2 * lam, lam ** 2]
                delta = [[0, k], [k, 0]]
                chi = charpoly(delay_operator(M, delta, k))
                good = spec and chi[0] == 1 and peval(chi, F(T)) < 0
                print(f"{'PASS' if good else 'FAIL'} C lam={lam} k={k} T={T}: chi_M=(x-lam)^2:{spec} rho(M^delta)>T:{peval(chi, F(T)) < 0}")
                ok &= good
    return ok


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    inst = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "zero_diag_instances.json")
    a, b, c = part_a(), part_b(inst), part_c()
    print(f"part A (symmetric lam*R): {'PASS' if a else 'FAIL'}; part B (zero-diagonal symmetric): "
          f"{'PASS' if b else 'FAIL'}; part C (unbounded): {'PASS' if c else 'FAIL'}")
    sys.exit(0 if (a and b and c) else 1)
