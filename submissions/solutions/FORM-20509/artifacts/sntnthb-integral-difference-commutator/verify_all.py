#!/usr/bin/env python3
"""
Independent exact-rational and polynomial verification suite for FORM-20509:
Non-Existence of Commuting Linear Differential Operators for Non-Constant
Integral-Difference Operators K_phi (Melnikov 2004, Section 5).

Uses only the Python standard library (fractions, math, pathlib, subprocess).
"""

from fractions import Fraction
import math
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Exact Polynomial Arithmetic over Q (lists of Fraction coefficients)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [Fraction(0)]


def poly_add(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i in range(len(p)):
        res[i] += p[i]
    for i in range(len(q)):
        res[i] += q[i]
    return poly_trim(res)


def poly_sub(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i in range(len(p)):
        res[i] += p[i]
    for i in range(len(q)):
        res[i] -= q[i]
    return poly_trim(res)


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return poly_trim(res)


def poly_deriv(p, k=1):
    cur = list(p)
    for _ in range(k):
        if len(cur) <= 1:
            return [Fraction(0)]
        cur = [cur[i] * i for i in range(1, len(cur))]
    return poly_trim(cur)


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_int_def(p, a, b):
    """Exact definite integral of polynomial p on [a, b]."""
    anti = [Fraction(0)] + [p[i] / (i + 1) for i in range(len(p))]
    return poly_eval(anti, b) - poly_eval(anti, a)


# ---------------------------------------------------------------------------
# 2. Exact Off-Diagonal Commutator Kernel C_m(a, phi)(x, s) for x > s
# ---------------------------------------------------------------------------

def left_kernel_deriv(j, phi_poly, x, s):
    """Exact value of d^j/dx^j (phi(x) / (x - s)) at (x, s), x != s."""
    d = x - s
    total = Fraction(0)
    for r in range(j + 1):
        c = math.comb(j, r)
        phi_r = poly_eval(poly_deriv(phi_poly, r), x)
        sign = -1 if (j - r) % 2 == 1 else 1
        fact = math.factorial(j - r)
        total += Fraction(c * sign * fact) * phi_r / (d ** (j - r + 1))
    return total


def right_kernel_deriv(j, aj_poly, x, s):
    """Exact value of d^j/ds^j (a_j(s) / (x - s)) at (x, s), x != s."""
    d = x - s
    total = Fraction(0)
    for r in range(j + 1):
        c = math.comb(j, r)
        aj_r = poly_eval(poly_deriv(aj_poly, r), s)
        fact = math.factorial(j - r)
        total += Fraction(c * fact) * aj_r / (d ** (j - r + 1))
    return total


def commutator_kernel(a_polys, phi_poly, x, s):
    """Exact C_m(a, phi)(x, s) = L_x(phi(x)/(x-s)) - phi(x) * L_s^dagger(1/(x-s))."""
    m = len(a_polys) - 1
    lhs = Fraction(0)
    rhs = Fraction(0)
    phi_x = poly_eval(phi_poly, x)
    for j in range(m + 1):
        aj_x = poly_eval(a_polys[j], x)
        lhs += aj_x * left_kernel_deriv(j, phi_poly, x, s)
        sign = -1 if j % 2 == 1 else 1
        rhs += Fraction(sign) * right_kernel_deriv(j, a_polys[j], x, s)
    return lhs - phi_x * rhs


def exact_scaled_limit_polynomial(a_polys, phi_poly, x):
    """
    Compute the exact Laurent-series constant term of (x - s)^m * C_m(a, phi)(x, s)
    as a polynomial in u = x - s around u = 0, and verify:
      - coefficient of u^(-1) is 0 (exact cancellation of top pole),
      - coefficient of u^0 equals (-1)^(m-1) * m! * a_m(x) * phi'(x).
    """
    m = len(a_polys) - 1
    # Represent (x - s)^m * C_m(a, phi)(x, x - u) as a polynomial in u after
    # substituting a_j(x - u) = sum_k a_j^(k)(x) * (-u)^k / k!.
    # Wait: the negative power u^(-1) comes only from j=m, r=0:
    #   a_m(x) * phi(x) * (-1)^m * m! / u  -  phi(x) * (-1)^m * a_m(x - u) * m! / u
    # Expand a_m(x - u) = a_m(x) - a_m'(x) u + ...
    # Check directly by evaluating (x - s)^m * C_m(a, phi)(x, s) at u = 1/N
    # for a sequence of rational u = 1/10^k and checking exact rational polynomial
    # interpolation! Since a_j are polynomials, (x - s)^m * C_m(a, phi)(x, x - u)
    # is a POLYNOMIAL in u!
    # Let's verify it is a polynomial in u by checking exact Lagrange value at u=0.
    deg_bound = max(len(p) for p in a_polys) + m + 2
    # Evaluate at u_k = 1 / (k + 2) for k = 0..deg_bound and extrapolate to u = 0
    us = [Fraction(1, k + 2) for k in range(deg_bound + 1)]
    vals = [(u ** m) * commutator_kernel(a_polys, phi_poly, x, x - u) for u in us]
    # Exact Lagrange interpolation at u = 0:
    val_at_0 = Fraction(0)
    for i in range(len(us)):
        basis = Fraction(1)
        for j in range(len(us)):
            if i != j:
                basis *= (Fraction(0) - us[j]) / (us[i] - us[j])
        val_at_0 += vals[i] * basis
    return val_at_0


# ---------------------------------------------------------------------------
# 3. Exact K_0 and Legendre Commutation Check on Polynomials
# ---------------------------------------------------------------------------

def K0_on_poly(p):
    """Exact action of (K_0 u)(x) = int_{-1}^1 (u(x) - u(s))/|x - s| ds on polynomials."""
    # For monomial x^k (k >= 1):
    #   K_0(x^k) = 2 * H_k * x^k - sum_{j=1}^k ((1 + (-1)^j) / j) * x^(k-j)
    res = [Fraction(0)]
    for k in range(1, len(p)):
        c = p[k]
        if c == 0:
            continue
        Hk = sum(Fraction(1, j) for j in range(1, k + 1))
        term = [Fraction(0)] * (k + 1)
        term[k] = 2 * Hk * c
        for j in range(1, k + 1):
            alpha_j = Fraction(1 + ((-1) ** j), j)
            term[k - j] -= alpha_j * c
        res = poly_add(res, term)
    return poly_trim(res)


def L_leg_on_poly(p):
    """Exact action of L_Leg = (x^2 - 1) d^2/dx^2 + 2x d/dx on polynomial p."""
    t1 = poly_mul([Fraction(-1), Fraction(0), Fraction(1)], poly_deriv(p, 2))
    t2 = poly_mul([Fraction(0), Fraction(2)], poly_deriv(p, 1))
    return poly_add(t1, t2)


def K_phi_on_poly(p, phi_poly):
    """Exact (K_phi u)(x) = phi(x) * (K_0 u)(x) - u(x) * (K_0 phi)(x)."""
    return poly_sub(poly_mul(phi_poly, K0_on_poly(p)), poly_mul(p, K0_on_poly(phi_poly)))


def main():
    print("=== FORM-20509 Independent Exact Verification ===")

    # Test 1: Exact leading limit (-1)^(m-1) * m! * a_m(x) * phi'(x) for m = 1..5
    phi_cases = [
        ("linear 1/2 + x/4", [Fraction(1, 2), Fraction(1, 4)]),
        ("quadratic 3/4*(1 - x^2)", [Fraction(3, 4), Fraction(0), Fraction(-3, 4)]),
        ("cubic 1/2 + x/5 - x^3/7", [Fraction(1, 2), Fraction(1, 5), Fraction(0), Fraction(-1, 7)]),
        ("Gaussian Taylor 1 - x^2 + x^4/2", [Fraction(1), Fraction(0), Fraction(-1), Fraction(0), Fraction(1, 2)]),
    ]
    xs = [Fraction(-2, 3), Fraction(0), Fraction(1, 3), Fraction(3, 5)]

    for m in range(1, 6):
        # Build generic non-degenerate polynomial coefficients a_0, ..., a_m
        a_polys = [
            [Fraction(j + 1, j + 2), Fraction((-1) ** j, j + 3), Fraction(1, j + 5)]
            for j in range(m + 1)
        ]
        for name, phi_p in phi_cases:
            for x in xs:
                got = exact_scaled_limit_polynomial(a_polys, phi_p, x)
                sign = -1 if (m - 1) % 2 == 1 else 1
                expected = (
                    Fraction(sign * math.factorial(m))
                    * poly_eval(a_polys[m], x)
                    * poly_eval(poly_deriv(phi_p, 1), x)
                )
                assert got == expected, (
                    f"Mismatch at m={m}, phi={name}, x={x}: got {got}, expected {expected}"
                )
    print("[PASS] Test 1: Exact leading limit (-1)^(m-1)*m!*a_m(x)*phi'(x) verified for m=1..5 across all phi and x.")

    # Test 2: Exact vanishing of C_2(L_Leg, c)(x, s) for constant phi = c
    a_leg = [
        [Fraction(0)],
        [Fraction(0), Fraction(2)],
        [Fraction(-1), Fraction(0), Fraction(1)],
    ]
    for c in [Fraction(1, 2), Fraction(1), Fraction(7, 3)]:
        phi_const = [c]
        for x, s in [
            (Fraction(1, 2), Fraction(-1, 3)),
            (Fraction(3, 4), Fraction(1, 5)),
            (Fraction(-1, 7), Fraction(-4, 5)),
            (Fraction(0), Fraction(-1, 2)),
        ]:
            val = commutator_kernel(a_leg, phi_const, x, s)
            assert val == 0, f"Expected 0 for Legendre constant phi, got {val}"
    print("[PASS] Test 2: C_2(L_Leg, const)(x, s) == 0 verified identically at exact rational pairs.")

    # Test 3: Exact operator commutation [L_Leg, K_0](x^k) == 0 for k = 0..6
    for k in range(7):
        mono = [Fraction(0)] * k + [Fraction(1)]
        comm = poly_sub(L_leg_on_poly(K0_on_poly(mono)), K0_on_poly(L_leg_on_poly(mono)))
        assert comm == [Fraction(0)], f"[L_Leg, K_0](x^{k}) != 0: {comm}"
    print("[PASS] Test 3: [L_Leg, K_0](x^k) == 0 verified exactly for k=0..6.")

    # Test 4: Non-commutation of L_Leg with K_phi for non-constant phi
    for name, phi_p in phi_cases[:2]:
        mono = [Fraction(0), Fraction(0), Fraction(1)]  # u(x) = x^2
        comm = poly_sub(L_leg_on_poly(K_phi_on_poly(mono, phi_p)), K_phi_on_poly(L_leg_on_poly(mono), phi_p))
        assert comm != [Fraction(0)], f"Expected non-zero commutator for {name}"
    print("[PASS] Test 4: [L_Leg, K_phi](x^2) != 0 confirmed for non-constant linear and quadratic phi.")

    # Test 5: Verify Lean 4 file exists and is self-contained (zero imports)
    lean_path = Path(__file__).resolve().parent / "IntegralDifferenceNoCommutingDiffOp.lean"
    assert lean_path.exists(), f"Missing Lean file: {lean_path}"
    lean_src = lean_path.read_text(encoding="utf-8")
    for line in lean_src.splitlines():
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import in Lean file: {stripped}"
    print(f"[PASS] Test 5: {lean_path.name} ({len(lean_src.splitlines())} lines) has zero external imports.")

    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
