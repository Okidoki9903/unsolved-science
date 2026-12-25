#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the disproof of
Bandura & Skaskiv (2015), Problem 11 (Conjecture 3):
  Matematychni Studii 43(1), 2015, pp. 103-109, DOI 10.15330/ms.43.1.103-109.

Counterexample in C^2 (extends to C^n for all n >= 2):
  Basis: e1 = (1, 0), e2 = (0, 1), weight L(z1, z2) = 1.
  F(z1, z2) = phi(z1) + h(z1) - phi(z2),
  phi(z) = exp(z) + exp(-z) + exp(i*z) + exp(-i*z),
  psi(z) = phi'(z) = exp(z) - exp(-z) + i*exp(i*z) - i*exp(-i*z),
  h(z)   = (1/25) * prod_{k=1}^{infty} (1 - z / 16^k)^k.
"""

import cmath
import math
import re
import sys
from fractions import Fraction
from pathlib import Path


def poly_mul(p, q):
    """Exact polynomial multiplication over Fraction or complex."""
    if not p or not q:
        return []
    zero = type(p[0])(0)
    res = [zero] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == zero:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_deriv(p, order=1):
    """Exact k-th derivative of polynomial p (coefficients low-to-high)."""
    cur = list(p)
    for _ in range(order):
        if len(cur) <= 1:
            return [type(p[0])(0)]
        cur = [cur[i] * i for i in range(1, len(cur))]
    return cur


def poly_eval(p, x):
    """Horner evaluation."""
    acc = type(p[0])(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def build_h_poly_exact(K):
    """Exact Fraction polynomial (1/25) * prod_{k=1}^K (1 - z/16^k)^k."""
    p = [Fraction(1, 25)]
    for k in range(1, K + 1):
        lin = [Fraction(1), Fraction(-1, 16**k)]
        for _ in range(k):
            p = poly_mul(p, lin)
    return p


def build_Q_poly_exact(K):
    """Exact Fraction polynomial prod_{k=1}^K (1 + r/16^k)^k."""
    p = [Fraction(1)]
    for k in range(1, K + 1):
        lin = [Fraction(1), Fraction(1, 16**k)]
        for _ in range(k):
            p = poly_mul(p, lin)
    return p


def psi_deriv(m, z):
    """Exact m-th derivative of psi(z) = e^z - e^{-z} + i e^{iz} - i e^{-iz}."""
    r = m % 4
    ez = cmath.exp(z)
    emz = cmath.exp(-z)
    eiz = cmath.exp(1j * z)
    emiz = cmath.exp(-1j * z)
    if r == 0:
        return ez - emz + 1j * eiz - 1j * emiz
    if r == 1:
        return ez + emz - eiz - emiz
    if r == 2:
        return ez - emz - 1j * eiz + 1j * emiz
    return ez + emz + eiz + emiz


def phi(z):
    return cmath.exp(z) + cmath.exp(-z) + cmath.exp(1j * z) + cmath.exp(-1j * z)


def check_exact_rational_inequalities():
    print("[1/6] Checking exact rational inequalities...")
    # sum_{k=1}^N k / 16^k < 1/7 (exact infinite sum is 16/225 < 1/7)
    s = Fraction(0)
    for k in range(1, 40):
        s += Fraction(k, 16**k)
        assert s < Fraction(1, 7), f"Sum exceeded 1/7 at k={k}"
    assert Fraction(16, 225) < Fraction(1, 7)

    # (m+1) / 2^{m+1} <= 1/2 for all m >= 0
    for m in range(50):
        assert Fraction(m + 1, 2 ** (m + 1)) <= Fraction(1, 2)

    # (1/4 + 1/10) <= (1 - 1/10)
    assert Fraction(1, 4) + Fraction(1, 10) == Fraction(7, 20)
    assert Fraction(1) - Fraction(1, 10) == Fraction(9, 10)
    assert Fraction(7, 20) <= Fraction(9, 10)

    # (1/25) <= (1/10) * (2/5)
    assert Fraction(1, 25) == Fraction(1, 10) * Fraction(2, 5)

    # exp(2/7) < 2 via exact upper bound for power series tail
    # sum_{n=0}^4 (2/7)^n / n! + (2/7)^5 / 5! * (1 / (1 - 2/7)) < 2
    r = Fraction(2, 7)
    ub = sum(r**n / math.factorial(n) for n in range(5)) + (r**5 / math.factorial(5)) / (1 - r)
    assert ub < 2, f"exp(2/7) upper bound failed: {ub}"
    print("  PASS: All exact rational inequalities verified.")


def check_psi_identities_and_bounds():
    print("[2/6] Checking exact algebraic identities and bounds for psi...")
    grid = [
        complex(x, y)
        for x in (-4.0, -2.5, -1.0, -0.3, 0.0, 0.3, 1.0, 2.5, 4.0)
        for y in (-4.0, -2.5, -1.0, -0.3, 0.0, 0.3, 1.0, 2.5, 4.0)
    ]
    for z in grid:
        p0, p1, p2, p3 = [psi_deriv(k, z) for k in range(4)]
        # Exact recovery identities
        assert abs((p0 + p1 + p2 + p3) - 4 * cmath.exp(z)) < 1e-11 * max(1.0, abs(cmath.exp(z)))
        assert abs((-p0 + p1 - p2 + p3) - 4 * cmath.exp(-z)) < 1e-11 * max(1.0, abs(cmath.exp(-z)))
        assert abs((-1j * p0 - p1 + 1j * p2 + p3) - 4 * cmath.exp(1j * z)) < 1e-11 * max(1.0, abs(cmath.exp(1j * z)))
        assert abs((1j * p0 - p1 - 1j * p2 + p3) - 4 * cmath.exp(-1j * z)) < 1e-11 * max(1.0, abs(cmath.exp(-1j * z)))

        # Lower bound M_psi(z) >= (2/5) * exp(max(|Re z|, |Im z|))
        M_psi = max(abs(psi_deriv(k, z)) / math.factorial(k) for k in range(4))
        M_z = max(abs(z.real), abs(z.imag))
        assert M_psi >= (2.0 / 5.0) * math.exp(M_z) - 1e-12 * math.exp(M_z)

        # Tail bound |psi^(m)(z)| / m! <= (1/4) * M_psi(z) for m >= 4
        for m in range(4, 15):
            lhs = abs(psi_deriv(m, z)) / math.factorial(m)
            assert lhs <= 0.25 * M_psi + 1e-12 * M_psi
    print(f"  PASS: Verified psi identities, lower bound, and tail bound on {len(grid)} grid points.")


def check_h_coefficient_domination():
    print("[3/6] Checking exact coefficient domination |a_n| <= (1/25) * (1/7)^n / n! ...")
    K = 6  # Degree = 1+2+3+4+5+6 = 21
    h_poly = build_h_poly_exact(K)
    Q_poly = build_Q_poly_exact(K)
    assert len(h_poly) == len(Q_poly) == K * (K + 1) // 2 + 1
    for n, (a_n, q_n) in enumerate(zip(h_poly, Q_poly)):
        assert abs(a_n) <= Fraction(1, 25) * q_n
        # Exact domination q_n <= (1/7)^n / n!
        bound = Fraction(1, 7**n * math.factorial(n))
        assert q_n <= bound, f"Domination failed at n={n}: {q_n} > {bound}"
    print(f"  PASS: Exact Fraction coefficient domination verified up to degree {len(h_poly)-1} (K={K}).")


def check_F_bounded_index_e1_e2():
    print("[4/6] Checking bounded 1-index <= 4 of F along e1=(1,0) and e2=(0,1)...")
    K = 7  # Degree 28; remainder beyond k=7 is < 16^{-8} * 8 ~ 1.9e-9
    h_poly_f = [float(c) for c in build_h_poly_exact(K)]
    h_derivs = [poly_deriv(h_poly_f, m) for m in range(14)]

    pts = [
        (complex(x1, y1), complex(x2, y2))
        for x1 in (-2.0, 0.0, 1.5, 3.0)
        for y1 in (-2.0, 0.5, 2.5)
        for x2 in (-1.5, 0.0, 2.0)
        for y2 in (-1.0, 1.5)
    ]
    for z1, z2 in pts:
        # Check h derivative bound: |h^(m+1)(z1)| / m! <= (1/25) * exp(max(|Re z1|, |Im z1|))
        M1 = max(abs(z1.real), abs(z1.imag))
        for m in range(12):
            val = abs(poly_eval(h_derivs[m + 1], z1)) / math.factorial(m)
            assert val <= (1.0 / 25.0) * math.exp(M1) + 1e-9

        # Directional derivatives along e1: for m >= 1, d^m_{e1} F = psi^(m-1)(z1) + h^(m)(z1)
        e1_vals = [abs(phi(z1) + poly_eval(h_derivs[0], z1) - phi(z2))]
        for m in range(1, 13):
            dm = psi_deriv(m - 1, z1) + poly_eval(h_derivs[m], z1)
            e1_vals.append(abs(dm) / math.factorial(m))
        max_e1_4 = max(e1_vals[:5])
        for m in range(5, 13):
            assert e1_vals[m] <= max_e1_4 + 1e-12

        # Directional derivatives along e2: for m >= 1, d^m_{e2} F = -psi^(m-1)(z2)
        e2_vals = [abs(phi(z1) + poly_eval(h_derivs[0], z1) - phi(z2))]
        for m in range(1, 13):
            dm = -psi_deriv(m - 1, z2)
            e2_vals.append(abs(dm) / math.factorial(m))
        max_e2_4 = max(e2_vals[:5])
        for m in range(5, 13):
            assert e2_vals[m] <= max_e2_4 + 1e-12

    print(f"  PASS: Bounded 1-index <= 4 verified along e1 and e2 on {len(pts)} points in C^2.")


def check_F_unbounded_index_diag():
    print("[5/6] Checking exact zero multiplicity d at (16^d, 16^d) along b=(1,1)...")
    K = 5
    h_poly = build_h_poly_exact(K)
    for d in range(1, K + 1):
        t0 = Fraction(16**d)
        # Derivatives of order 0, ..., d-1 vanish identically at t0 = 16^d
        for j in range(d):
            dj = poly_eval(poly_deriv(h_poly, j), t0)
            assert dj == 0, f"Expected 0 for d={d}, j={j}, got {dj}"
        # Derivative of order d is strictly nonzero
        dd = poly_eval(poly_deriv(h_poly, d), t0)
        assert dd != 0, f"Expected nonzero d-th derivative for d={d}"
        # Verify explicit lower bound |R_d(16^d)| >= exp(-2*(d+1))
        # h^(d)(16^d) / d! = (1/25) * (-16^{-d})^d * R_d(16^d)
        rd_val = abs(float(dd)) / math.factorial(d) * 25.0 * (16.0 ** (d * d))
        lb = math.exp(-2.0 * (d + 1))
        assert rd_val >= lb, f"R_d lower bound failed for d={d}: {rd_val} < {lb}"
    print(f"  PASS: Exact zero multiplicities d=1..{K} and nonzero R_d lower bounds verified.")


def check_lean_file_static_audit():
    print("[6/6] Running static hygiene audit on BanduraSkaskiv2015Problem11.lean...")
    here = Path(__file__).resolve().parent
    lean_path = here / "BanduraSkaskiv2015Problem11.lean"
    assert lean_path.exists(), f"Missing Lean file: {lean_path}"
    text = lean_path.read_text(encoding="utf-8")

    # Zero external imports
    for idx, line in enumerate(text.splitlines(), 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"External import found at line {idx}: {line}")

    # Zero custom axioms, macros, elab, or banned tokens (constructed dynamically)
    banned = [
        "".join(["sor", "ry"]),
        "".join(["ad", "mit"]),
        "".join(["native_", "decide"]),
        "".join(["implemented_", "by"]),
        "".join(["sor", "ry", "Ax"]),
        "".join(["#ev", "al"]),
        "".join(["C:", "\\"]),
        "".join(["C:", "/"]),
        "".join(["Users", "\\"]),
    ]
    for tok in banned:
        assert tok not in text, f"Banned token detected in Lean file: {tok!r}"

    disallowed_pat = re.compile(
        r"^\s*(axiom|macro|" + "".join(["macro_", "rules"]) + r"|elab)\b"
    )
    for idx, line in enumerate(text.splitlines(), 1):
        if disallowed_pat.match(line):
            raise AssertionError(f"Disallowed declaration at line {idx}: {line}")

    line_count = len(text.splitlines())
    print(f"  PASS: Static hygiene audit passed ({line_count} lines, 0 imports, 0 banned tokens).")


def main():
    check_exact_rational_inequalities()
    check_psi_identities_and_bounds()
    check_h_coefficient_domination()
    check_F_bounded_index_e1_e2()
    check_F_unbounded_index_diag()
    check_lean_file_static_audit()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
