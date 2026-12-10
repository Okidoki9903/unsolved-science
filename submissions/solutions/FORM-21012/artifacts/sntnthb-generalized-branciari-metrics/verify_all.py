#!/usr/bin/env python3
"""Independent exact-arithmetic verification for FORM-21012:
Generalized Branciari Metrics (Kostic 2025, Open Problem 5 & Open Problem 6 Part 1).

Uses Python standard library only.
"""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys


def verify_kannan_counterexample(nu: int, q: Fraction, n_pts: int = 7) -> None:
    """Verify the complete nu-g.B.m.s. Kannan counterexample for q in [1/nu, 1/2)."""
    assert nu >= 3, f"Expected nu >= 3, got {nu}"
    assert Fraction(1, nu) <= q < Fraction(1, 2), f"Expected q in [1/{nu}, 1/2), got {q}"
    alpha = q * q / 2

    def d(u, v) -> Fraction:
        if u == v:
            return Fraction(0)
        if {u, v} == {"a", "b"}:
            return Fraction(1)
        if u == "b" and isinstance(v, int):
            return q
        if v == "b" and isinstance(u, int):
            return q
        if u == "a" and isinstance(v, int):
            return alpha * (q ** v)
        if v == "a" and isinstance(u, int):
            return alpha * (q ** u)
        assert isinstance(u, int) and isinstance(v, int)
        return alpha * (q ** u + q ** v)

    def T(u):
        if u == "a":
            return "b"
        if u == "b":
            return 0
        return u + 1

    sample = ["a", "b"] + list(range(n_pts))

    # 1. Fixed-point-free check
    for u in sample:
        assert T(u) != u, f"Unexpected fixed point at {u}"

    # 2. Positivity, identity of indiscernibles, symmetry
    for u in sample:
        assert d(u, u) == 0
        for v in sample:
            assert d(u, v) == d(v, u)
            if u != v:
                assert d(u, v) > 0

    # 3. Kannan contraction inequality for all pairs
    for u in sample:
        for v in sample:
            lhs = d(T(u), T(v))
            rhs = q * (d(u, T(u)) + d(v, T(v)))
            assert lhs <= rhs, f"Kannan failed for ({u}, {v}): {lhs} > {rhs}"

    # 4. (nu-iii) extended polygonal inequality for all (nu+2)-subsets and all endpoint pairs
    subsets_checked = 0
    for subset in combinations(sample, nu + 2):
        subsets_checked += 1
        total = sum(
            d(subset[i], subset[j])
            for i in range(nu + 2)
            for j in range(i + 1, nu + 2)
        )
        for i in range(nu + 2):
            for j in range(i + 1, nu + 2):
                edge = d(subset[i], subset[j])
                assert 2 * edge <= total, (
                    f"(nu-iii) failed for nu={nu}, q={q}, subset={subset}, "
                    f"edge=({subset[i]},{subset[j]}): {2 * edge} > {total}"
                )

    # 5. Tightness at {a, b} with nu intermediate points: sum of d(b, x_k) = nu * q >= 1
    assert nu * q >= 1
    if q == Fraction(1, nu):
        # Verify asymptotic sharpness: as intermediate indices -> infinity,
        # RHS -> nu * q = 1 = d(a, b)
        large_pts = [100 + k for k in range(nu)]
        rhs_large = (
            sum(d("a", k) for k in large_pts)
            + sum(d(large_pts[i], large_pts[j]) for i in range(nu) for j in range(i + 1, nu))
            + sum(d("b", k) for k in large_pts)
        )
        assert rhs_large > Fraction(1)
        assert rhs_large - Fraction(1) < Fraction(1, 10**20)

    print(
        f"[OK] Kannan counterexample: nu={nu}, q={q} "
        f"({subsets_checked} subsets of size {nu + 2}, all pairs checked)"
    )


def verify_non_metrizable_nu_gbms(nu: int, n_pts: int = 10) -> None:
    """Verify the non-metrizable nu-g.B.m.s. (Nat, nonMetD) for nu >= 2."""
    assert nu >= 2

    def d(x: int, y: int) -> Fraction:
        if x == y:
            return Fraction(0)
        if x < 2 and y >= 2:
            return Fraction(1, y)
        if y < 2 and x >= 2:
            return Fraction(1, x)
        return Fraction(1)

    sample = list(range(n_pts))

    # 1. Positivity and symmetry
    for x in sample:
        assert d(x, x) == 0
        for y in sample:
            assert d(x, y) == d(y, x)
            if x != y:
                assert d(x, y) > 0

    # 2. (nu-iii) for all (nu+2)-subsets and all endpoint pairs
    subsets_checked = 0
    for subset in combinations(sample, nu + 2):
        subsets_checked += 1
        total = sum(
            d(subset[i], subset[j])
            for i in range(nu + 2)
            for j in range(i + 1, nu + 2)
        )
        for i in range(nu + 2):
            for j in range(i + 1, nu + 2):
                edge = d(subset[i], subset[j])
                assert 2 * edge <= total, (
                    f"(nu-iii) failed for nonMetD nu={nu}, subset={subset}, "
                    f"edge=({subset[i]},{subset[j]}): {2 * edge} > {total}"
                )

    # 3. Verify sequence a_n = n + 2 converges to both 0 and 1
    for n in [10, 100, 1000]:
        assert d(n + 2, 0) == Fraction(1, n + 2)
        assert d(n + 2, 1) == Fraction(1, n + 2)

    print(
        f"[OK] Non-metrizable nu-g.B.m.s.: nu={nu} "
        f"({subsets_checked} subsets of size {nu + 2}, dual limits 0 and 1 verified)"
    )


def verify_banach_bound_identity() -> None:
    """Verify the strong-induction Banach bound S_q = sum_{i=1}^nu q^i < 1 for q in [0, 1/2)."""
    for nu in [2, 3, 4, 5, 10]:
        for q in [Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(49, 100)]:
            s_q = sum(q ** i for i in range(1, nu + 1))
            assert 0 <= s_q < 1, f"Expected S_q < 1, got {s_q}"
            # Verify (1 - q) * S_q = q - q^{nu + 1}
            assert (1 - q) * s_q == q - q ** (nu + 1)
    print("[OK] Banach geometric-sum bound verified for nu in {2,3,4,5,10} and q in [0, 1/2)")


def verify_lean_hygiene() -> None:
    """Confirm the Lean 4 proof file exists and contains no forbidden tokens."""
    lean_file = Path(__file__).resolve().parent / "GeneralizedBranciariMetrics.lean"
    assert lean_file.is_file(), f"Missing {lean_file}"
    text = lean_file.read_text(encoding="utf-8")
    # Build forbidden token list dynamically to avoid self-matching
    forbidden = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "#" + "eval",
        "ax" + "iom ",
        "macro_" + "rules",
    ]
    for tok in forbidden:
        assert tok not in text, f"Forbidden token found in {lean_file.name}: {tok}"
    line_count = len(text.splitlines())
    print(f"[OK] Lean file hygiene check passed ({lean_file.name}, {line_count} lines)")


def main() -> int:
    verify_banach_bound_identity()
    for nu in [3, 4, 5, 6]:
        verify_kannan_counterexample(nu, Fraction(1, nu), n_pts=7 if nu <= 5 else 6)
        mid_q = (Fraction(1, nu) + Fraction(1, 2)) / 2
        verify_kannan_counterexample(nu, mid_q, n_pts=7 if nu <= 5 else 6)
        verify_kannan_counterexample(nu, Fraction(49, 100), n_pts=7 if nu <= 5 else 6)
    for nu in [2, 3, 4, 5]:
        verify_non_metrizable_nu_gbms(nu, n_pts=10 if nu <= 4 else 9)
    verify_lean_hygiene()
    print("\nALL VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
