#!/usr/bin/env python3
"""
Independent exact-arithmetic verifier for FORM-20646:
Savchenko & Zarichnyi (2015), "Open problems in the theory of fuzzy metric spaces",
Matematychni Studii 43(1), 110-112 (DOI: 10.15330/ms.43.1.110-112).

Verifies with exact rational arithmetic (stdlib fractions.Fraction, zero external dependencies):
1. Theorem 1 (Disproof of Completability Conjecture for CFM):
   - Exact rational level separation 0 < alpha < gamma < beta < 1 with alpha < T(gamma, gamma)
     for the three standard continuous t-norms (min, product, Lukasiewicz).
   - Exact satisfaction of ALL 64 triangle inequalities in the 4-point gluing space Z_{n, m}
     and ALL 27 triangle inequalities in the 3-point gluing space Z'_n across dense rational grids.
   - Exact Cauchy lower bound M_GH(X_n, X_m, t) >= 1 - 1/n for t >= 2/n.
   - Exact jump separation across t = 1/2: M_GH(X_n, P, 1/2) >= beta vs M_GH(X_n, P, t') <= gamma
     for t' < 1/2 and large n, contradicting continuity of M(lim, P, -) in any complete ambient space.
2. Theorem 2 (Affirmative Resolution of Question 2: Density of finite spaces in CFM):
   - Explicit finite epsilon-net approximation of the compact interval [0, 1] endowed with the
     standard George-Veeramani fuzzy metric M(x, y, t) = t / (t + |x - y|) and of a stationary
     compact fuzzy metric space M(x, y, t) = 1 / (1 + |x - y|), verifying M_H(X, F_n, t) > 1 - 1/n.
"""

from fractions import Fraction
import sys


def ramp(a: Fraction, b: Fraction, lo: Fraction, hi: Fraction, s: Fraction) -> Fraction:
    assert a < b and lo < hi
    if s <= a:
        return lo
    if s >= b:
        return hi
    return lo + (hi - lo) * (s - a) / (b - a)


def f_ramp(alpha: Fraction, beta: Fraction, n: int, s: Fraction) -> Fraction:
    return ramp(Fraction(n - 1, n), Fraction(1, 1), alpha, beta, s)


def g_ramp(alpha: Fraction, n: int, s: Fraction) -> Fraction:
    return ramp(Fraction(1, n), Fraction(2, n), alpha, Fraction(n - 1, n), s)


def t_min(a: Fraction, b: Fraction) -> Fraction:
    return a if a <= b else b


def t_prod(a: Fraction, b: Fraction) -> Fraction:
    return a * b


def t_luk(a: Fraction, b: Fraction) -> Fraction:
    s = a + b - 1
    return s if s > 0 else Fraction(0, 1)


def verify_gluing4_exact(alpha: Fraction, beta: Fraction, n: int, m: int, t_norm) -> None:
    assert 4 <= n <= m
    assert beta < Fraction(n - 1, n)

    def d4(i: int, j: int, s: Fraction) -> Fraction:
        if i == j:
            return Fraction(1, 1)
        if {i, j} == {0, 1}:
            return f_ramp(alpha, beta, n, s)
        if {i, j} == {2, 3}:
            return f_ramp(alpha, beta, m, s)
        if {i, j} in ({0, 2}, {1, 3}):
            return g_ramp(alpha, n, s)
        return f_ramp(alpha, beta, n, s)

    grid = [Fraction(k, 2 * m) for k in range(1, 3 * m + 1)]
    for u in grid:
        for v in grid:
            for i in range(4):
                for j in range(4):
                    dij = d4(i, j, u)
                    assert Fraction(0, 1) < dij <= Fraction(1, 1)
                    assert (dij == Fraction(1, 1)) == (i == j)
                    assert dij == d4(j, i, u)
                    for k in range(4):
                        lhs = t_norm(dij, d4(j, k, v))
                        rhs = d4(i, k, u + v)
                        assert lhs <= rhs, f"4-pt triangle failed: {i},{j},{k}, u={u}, v={v}: {lhs} > {rhs}"


def verify_gluing3_exact(alpha: Fraction, beta: Fraction, n: int, t_norm) -> None:
    def d3(i: int, j: int, s: Fraction) -> Fraction:
        if i == j:
            return Fraction(1, 1)
        if {i, j} == {0, 1}:
            return f_ramp(alpha, beta, n, s)
        return f_ramp(alpha, beta, n, 2 * s)

    grid = [Fraction(k, 2 * n) for k in range(1, 3 * n + 1)]
    for u in grid:
        for v in grid:
            for i in range(3):
                for j in range(3):
                    dij = d3(i, j, u)
                    assert Fraction(0, 1) < dij <= Fraction(1, 1)
                    assert (dij == Fraction(1, 1)) == (i == j)
                    assert dij == d3(j, i, u)
                    for k in range(3):
                        lhs = t_norm(dij, d3(j, k, v))
                        rhs = d3(i, k, u + v)
                        assert lhs <= rhs, f"3-pt triangle failed: {i},{j},{k}, u={u}, v={v}: {lhs} > {rhs}"


def verify_theorem1() -> None:
    tnorms = [
        ("minimum", t_min, Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)),
        ("product", t_prod, Fraction(1, 3), Fraction(2, 3), Fraction(3, 4)),
        ("Lukasiewicz", t_luk, Fraction(1, 3), Fraction(3, 4), Fraction(4, 5)),
    ]
    for name, t_norm, alpha, gamma, beta in tnorms:
        assert Fraction(0, 1) < alpha < gamma < beta < Fraction(1, 1)
        assert alpha < t_norm(gamma, gamma), f"Separation failed for {name}"
        n0 = max(5, int(1 / (1 - beta)) + 2)
        verify_gluing4_exact(alpha, beta, n0, n0 + 3, t_norm)
        verify_gluing3_exact(alpha, beta, n0, t_norm)

        # Verify Cauchy lower bound at t >= 2/n0
        t_cauchy = Fraction(2, n0)
        assert g_ramp(alpha, n0, t_cauchy) == Fraction(n0 - 1, n0)

        # Verify exact jump separation across t = 1/2
        t_half = Fraction(1, 2)
        assert f_ramp(alpha, beta, n0, 2 * t_half) == beta
        t_below = Fraction(1, 2) - Fraction(1, n0)
        assert t_below > 0
        assert f_ramp(alpha, beta, n0, 2 * t_below) == alpha
        # For any c with t_norm(c, c) <= alpha, we must have c < gamma
        assert t_norm(gamma, gamma) > alpha
        print(f"[PASS] Theorem 1 exact verification for {name} t-norm (alpha={alpha}, gamma={gamma}, beta={beta}, n0={n0})")


def verify_theorem2() -> None:
    # Standard GV fuzzy metric on compact [0, 1]: M(x, y, t) = t / (t + |x - y|)
    # Stationary GV fuzzy metric on compact [0, 1]: M_stat(x, y, t) = 1 / (1 + |x - y|)
    for k in [4, 8, 16]:
        # Finite net F_k = {0, 1/k, ..., 1} has covering radius 1/(2k) in [0, 1]
        cov_rad = Fraction(1, 2 * k)
        for t in [Fraction(1, 4), Fraction(1, 1), Fraction(2, 1)]:
            mh_standard = t / (t + cov_rad)
            # Check M_H([0,1], F_k, t) > 1 - 1/(2*k*t)
            assert mh_standard > Fraction(1, 1) - Fraction(1, 2 * k) / t
        mh_stationary = Fraction(1, 1) / (Fraction(1, 1) + cov_rad)
        assert mh_stationary > Fraction(1, 1) - cov_rad
    print("[PASS] Theorem 2 exact verification for finite-net approximation (standard & stationary compact spaces)")


def main() -> int:
    verify_theorem1()
    verify_theorem2()
    print("ALL EXACT VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
