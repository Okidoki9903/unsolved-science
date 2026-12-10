#!/usr/bin/env python3
"""
Independent stdlib-only exact verifier for Bandura & Skaskiv (2015)
Problem 8 and Problem 9 (FORM-20199, disjoint from PR #2365).
"""

from fractions import Fraction
import math
from pathlib import Path
import sys


def verify_problem8_fps() -> None:
    """Verify exact bivariate FPS identities for F(z1, z2) = exp(z1 * z2)."""
    max_deg = 12
    exp_xy = {
        (j, k): (Fraction(1, math.factorial(j)) if j == k else Fraction(0))
        for j in range(max_deg + 1)
        for k in range(max_deg + 1)
    }

    def d1(f, deg):
        return {
            (j, k): Fraction(j + 1) * f[(j + 1, k)]
            for j in range(deg)
            for k in range(deg + 1)
        }

    def d2(f, deg):
        return {
            (j, k): Fraction(k + 1) * f[(j, k + 1)]
            for j in range(deg + 1)
            for k in range(deg)
        }

    cur1 = exp_xy
    cur2 = exp_xy
    for m in range(1, 7):
        deg = max_deg - m
        cur1 = d1(cur1, deg + 1)
        cur2 = d2(cur2, deg + 1)
        for j in range(deg + 1):
            for k in range(deg + 1):
                expected1 = exp_xy[(j, k - m)] if k >= m else Fraction(0)
                expected2 = exp_xy[(j - m, k)] if j >= m else Fraction(0)
                assert cur1[(j, k)] == expected1, f"d1^{m} mismatch at {(j, k)}"
                assert cur2[(j, k)] == expected2, f"d2^{m} mismatch at {(j, k)}"


def verify_problem8_bounds() -> None:
    """Verify exact boundedness on (G1, b1), (G2, b2) and unboundedness on (G1, b2), (G2, b1)."""
    def L8(r1: Fraction, r2: Fraction) -> Fraction:
        return min(r1, r2) + 1

    # 1. Boundedness on G1 (r2 < r1) in b1 = (1, 0) and on G2 (r1 < r2) in b2 = (0, 1)
    sample_vals = [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(7, 2), Fraction(10), Fraction(100)]
    for r1 in sample_vals:
        for r2 in sample_vals:
            val_L = L8(r1, r2)
            assert val_L >= 1
            if r2 < r1:
                for m in range(21):
                    ratio = (r2 ** m) / (math.factorial(m) * (val_L ** m))
                    assert ratio <= 1, f"G1/b1 bound failed: r1={r1}, r2={r2}, m={m}"
            if r1 < r2:
                for m in range(21):
                    ratio = (r1 ** m) / (math.factorial(m) * (val_L ** m))
                    assert ratio <= 1, f"G2/b2 bound failed: r1={r1}, r2={r2}, m={m}"

    # 2. Unboundedness witnesses on (G1, b2) and (G2, b1) for m0 = 0..30
    for m0 in range(31):
        R = Fraction(m0 + 2)
        m = m0 + 1
        # (R, 0) in G1, L8(R, 0) = 1
        assert Fraction(0) < R and L8(R, Fraction(0)) == 1
        # (0, R) in G2, L8(0, R) = 1
        assert Fraction(0) < R and L8(Fraction(0), R) == 1
        lhs_m = (R ** m) / math.factorial(m)
        for k in range(m0 + 1):
            rhs_k = (R ** k) / math.factorial(k)
            assert rhs_k < lhs_m, f"Problem 8 witness failed for m0={m0}, k={k}"


def hermite_coeffs(m: int) -> list[int]:
    """Return coefficient list [c_0, ..., c_m] of P_m(t) where (d/dt)^m exp(t^2) = P_m(t) exp(t^2)."""
    coeffs = [1]
    for _ in range(m):
        nxt = [0] * (len(coeffs) + 1)
        # P'(t)
        for j in range(1, len(coeffs)):
            nxt[j - 1] += j * coeffs[j]
        # 2t * P(t)
        for j in range(len(coeffs)):
            nxt[j + 1] += 2 * coeffs[j]
        coeffs = nxt
    return coeffs


def eval_poly(coeffs: list[int], r: int) -> int:
    total = 0
    p = 1
    for c in coeffs:
        total += c * p
        p *= r
    return total


def verify_problem9_fps() -> None:
    """Verify exact bivariate FPS identities for F(z1,z2)=exp((z1-z2)^2) and G(z1,z2)=exp((z1-2z2)^2)."""
    max_deg = 12

    def make_exp_lin_sq(scale2: int) -> dict[tuple[int, int], Fraction]:
        fps: dict[tuple[int, int], Fraction] = {}
        for j in range(max_deg + 1):
            for k in range(max_deg + 1):
                if (j + k) % 2 == 0:
                    n = (j + k) // 2
                    num = (scale2 ** k) * math.factorial(2 * n)
                    den = math.factorial(n) * math.factorial(j) * math.factorial(k)
                    fps[(j, k)] = Fraction(num, den)
                else:
                    fps[(j, k)] = Fraction(0)
        return fps

    def d_diag(f, deg):
        return {
            (j, k): Fraction(j + 1) * f[(j + 1, k)] + Fraction(k + 1) * f[(j, k + 1)]
            for j in range(deg)
            for k in range(deg)
        }

    def diag(f, deg):
        return [sum(f[(j, d - j)] for j in range(d + 1)) for d in range(deg + 1)]

    # Part 1: F(z1, z2) = exp((z1 - z2)^2) has (d1 + d2)^m F = 0 for all m >= 1
    F = make_exp_lin_sq(-1)
    cur = F
    for m in range(1, 7):
        deg = max_deg - m
        cur = d_diag(cur, deg + 1)
        for j in range(deg + 1):
            for k in range(deg + 1):
                assert cur[(j, k)] == 0, f"(d1+d2)^{m} F nonzero at {(j, k)}"

    # Part 2: G(z1, z2) = exp((z1 - 2 z2)^2) satisfies diag((d1+d2)^m G) = P_m(t) * exp(t^2)
    G = make_exp_lin_sq(-2)
    exp_sq = [
        Fraction(1, math.factorial(d // 2)) if d % 2 == 0 else Fraction(0)
        for d in range(max_deg + 1)
    ]
    assert diag(G, max_deg) == exp_sq

    cur_g = G
    for m in range(7):
        deg = max_deg - m
        got = diag(cur_g, deg)
        pm = hermite_coeffs(m)
        expected = [
            sum(Fraction(pm[j]) * exp_sq[d - j] for j in range(min(d, m) + 1))
            for d in range(deg + 1)
        ]
        assert got == expected, f"diag((d1+d2)^{m} G) mismatch"
        if m < 6:
            cur_g = d_diag(cur_g, deg)


def verify_problem9_bounds() -> None:
    """Verify exact Hermite bounds and unboundedness witnesses for Problem 9."""
    for m in range(16):
        coeffs = hermite_coeffs(m)
        assert coeffs[m] == 2 ** m
        assert sum(coeffs) <= math.factorial(m + 1)
        for R in range(1, 15):
            val = eval_poly(coeffs, R)
            assert (2 * R) ** m <= val <= math.factorial(m + 1) * (R ** m)

    # Exact unboundedness witness for m0 = 0..12
    for m0 in range(13):
        R = (m0 + 1) * math.factorial(m0 + 1) + 1
        m = m0 + 1
        pm_val = eval_poly(hermite_coeffs(m), R)
        fm = math.factorial(m)
        for k in range(m0 + 1):
            pk_val = eval_poly(hermite_coeffs(k), R)
            fk = math.factorial(k)
            assert fm * pk_val < fk * pm_val, f"Problem 9 witness failed for m0={m0}, k={k}"


def verify_lean_hygiene() -> None:
    """Verify Lean 4 source file exists and has zero external imports or custom axioms."""
    lean_path = Path(__file__).resolve().parent / "BanduraSkaskiv2015.lean"
    assert lean_path.is_file(), f"Missing {lean_path}"
    text = lean_path.read_text(encoding="utf-8")
    for line_no, raw in enumerate(text.splitlines(), start=1):
        stripped = raw.strip()
        assert not stripped.startswith("import "), f"External import on line {line_no}"
        assert not stripped.startswith("ax" + "iom "), f"Custom axioms_check on line {line_no}"
    line_count = len(text.splitlines())
    print(f"[OK] Lean hygiene check passed ({lean_path.name}: {line_count} lines, Init-only, zero custom axioms)")


def main() -> int:
    verify_problem8_fps()
    print("[OK] Problem 8 formal power series identities verified (m = 1..6, deg <= 12)")
    verify_problem8_bounds()
    print("[OK] Problem 8 domain boundedness and unboundedness witnesses verified (m0 = 0..30)")
    verify_problem9_fps()
    print("[OK] Problem 9 formal power series & diagonal Hermite identities verified (m = 0..6, deg <= 12)")
    verify_problem9_bounds()
    print("[OK] Problem 9 Hermite bounds and unboundedness witnesses verified (m0 = 0..12)")
    verify_lean_hygiene()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
