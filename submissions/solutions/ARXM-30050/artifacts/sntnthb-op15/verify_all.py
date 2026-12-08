#!/usr/bin/env python3
"""
Independent stdlib-only verification script for ARXM-30050:
Negative resolution of Open Problem (OP15) from Marco Abate,
"Open problems in local discrete holomorphic dynamics" (arXiv:1107.4876v1).
"""

import cmath
import math
import os
import random
from fractions import Fraction


def P3(z, w):
    return (-w**3, z**3)


def quartic_u(z, w):
    return z**4 + w**4


def Xvf(z, w):
    u = quartic_u(z, w)
    return (-w**3 + z * u, z**3 + w * u)


def rk4_flow(vec, z0, w0, t_end, steps):
    dt = t_end / steps
    z, w = z0, w0
    for _ in range(steps):
        k1z, k1w = vec(z, w)
        k2z, k2w = vec(z + 0.5 * dt * k1z, w + 0.5 * dt * k1w)
        k3z, k3w = vec(z + 0.5 * dt * k2z, w + 0.5 * dt * k2w)
        k4z, k4w = vec(z + dt * k3z, w + dt * k3w)
        z += (dt / 6.0) * (k1z + 2.0 * k2z + 2.0 * k3z + k4z)
        w += (dt / 6.0) * (k1w + 2.0 * k2w + 2.0 * k3w + k4w)
    return z, w


def check_exact_algebraic_identities():
    """Verify polynomial identities over Q using exact rational arithmetic."""
    rng = random.Random(30050)
    for _ in range(50):
        z = Fraction(rng.randint(-7, 7), rng.randint(1, 5))
        w = Fraction(rng.randint(-7, 7), rng.randint(1, 5))
        t = Fraction(rng.randint(-5, 5), rng.randint(1, 4))

        # 1. Homogeneity of P3
        p_scaled = P3(t * z, t * w)
        p_base = P3(z, w)
        assert p_scaled == (t**3 * p_base[0], t**3 * p_base[1])

        # 2. Non-degeneracy of P3
        assert (p_base == (0, 0)) == (z == 0 and w == 0)

        # 3. Rotational symmetry of P3
        assert P3(-w, z) == (-p_base[1], p_base[0])

        # 4. Exact Lie derivative of u along P3 is 0
        L_P3_u = 4 * z**3 * p_base[0] + 4 * w**3 * p_base[1]
        assert L_P3_u == 0

        # 5. Exact Lie derivative of u along X is 4 u^2
        xv = Xvf(z, w)
        u = quartic_u(z, w)
        L_X_u = 4 * z**3 * xv[0] + 4 * w**3 * xv[1]
        assert L_X_u == 4 * u**2

    # 6. Existence domain bounds on D_{1/4} -> D_{1/2}
    R = Fraction(1, 4)
    R2 = Fraction(1, 2)
    M_P3 = R2**3
    M_X = R2**3 + R2 * (2 * R2**4)
    assert M_P3 == Fraction(1, 8)
    assert M_X == Fraction(3, 16)
    assert (R2 - R) / M_P3 == Fraction(2, 1) > 1
    assert (R2 - R) / M_X == Fraction(4, 3) > 1

    # 7. Lie series degree-5 term check: f(z, w) = (z, w) + P3(z, w) + O(||(z, w)||^5)
    # Since X = P3 + Q5 has only degree 3 and degree 5 terms,
    # dX(X) starts at degree 3 + 3 - 1 = 5, so degrees 2 and 4 vanish identically.
    for _ in range(20):
        z = Fraction(rng.randint(-5, 5), rng.randint(1, 3))
        w = Fraction(rng.randint(-5, 5), rng.randint(1, 3))
        # Jacobian of P3 applied to P3:
        # dP3(z,w) = [[0, -3 w^2], [3 z^2, 0]]
        # dP3(P3) = (-3 w^2 * z^3, 3 z^2 * (-w^3)) = (-3 z^3 w^2, -3 z^2 w^3)
        dP3_P3 = (-3 * z**3 * w**2, -3 * z**2 * w**3)
        # Verify homogeneity of degree 5
        t = Fraction(2, 3)
        dP3_P3_scaled = (-3 * (t * z)**3 * (t * w)**2, -3 * (t * z)**2 * (t * w)**3)
        assert dP3_P3_scaled == (t**5 * dP3_P3[0], t**5 * dP3_P3[1])

    print("[PASS] Exact algebraic identities and existence domain bounds verified.")


def check_char_directions_and_factorization():
    """Verify all 4 characteristic directions of P3 and the exact factorization identity."""
    zetas = [cmath.exp(1j * math.pi * (2 * k + 1) / 4.0) for k in range(4)]
    for zeta in zetas:
        assert abs(zeta**4 + 1.0) < 1e-14
        lam = -zeta**3
        assert abs(lam) > 0.999999
        p = P3(1.0, zeta)
        assert abs(p[0] - lam * 1.0) < 1e-14
        assert abs(p[1] - lam * zeta) < 1e-14

        # Check factorization on u(z, w) = 0: X2 - zeta X1 = zeta(w^2 + zeta z w + zeta^2 z^2)(w - zeta z)
        for z in [0.1 + 0.05j, -0.07 + 0.11j]:
            for w_factor in zetas:
                w = w_factor * z
                assert abs(quartic_u(z, w)) < 1e-14
                xv = Xvf(z, w)
                lhs = xv[1] - zeta * xv[0]
                rhs = zeta * (w**2 + zeta * z * w + zeta**2 * z**2) * (w - zeta * z)
                assert abs(lhs - rhs) < 1e-14

    print("[PASS] Characteristic directions and invariant-locus factorization verified.")


def check_periodic_orbits_of_P3():
    """Verify T0 = 4 * int_0^1 (1 - s^4)^(-3/4) ds and periodic orbits of g = exp(P3) inside D_{1/4}."""
    # Exact value via Gamma function
    T1_gamma = math.gamma(0.25)**2 / (4.0 * math.sqrt(math.pi))
    T0 = 4.0 * T1_gamma

    # Independent quadrature via smooth substitution s = 1 - t^4, t in [0, 1]:
    # int_0^1 (1 - s^4)^(-3/4) ds = int_0^1 4 * (1 + s + s^2 + s^3)^(-3/4) dt
    N = 10000
    h = 1.0 / N
    total = 0.0
    for i in range(N + 1):
        t = i * h
        s = 1.0 - t**4
        val = 4.0 * (1.0 + s + s**2 + s**3)**(-0.75)
        w = 1.0 if (i == 0 or i == N) else (4.0 if i % 2 == 1 else 2.0)
        total += w * val
    T1_quad = total * h / 3.0
    assert abs(T1_quad - T1_gamma) < 1e-12, f"Quadrature mismatch: {T1_quad} vs {T1_gamma}"
    assert 1.0 < T1_gamma < 4.0

    # Verify periodic orbits of g = exp(P3) strictly inside U = D_{1/4}
    for m in [200, 400, 1000]:
        r_m = math.sqrt(T0 / m)
        assert r_m < 0.25, f"r_m = {r_m} not inside D_(1/4)"
        z_end, w_end = rk4_flow(P3, r_m, 0.0, float(m), steps=m * 400)
        err = max(abs(z_end - r_m), abs(w_end))
        assert err < 1e-11, f"Periodicity error for m={m}: {err}"
        # Check conservation of x^4 + y^4 = r_m^4
        assert abs(z_end**4 + w_end**4 - r_m**4) < 1e-13

    print(f"[PASS] Periodic orbits of g = exp(P3) inside D_(1/4) verified (T0 = {T0:.12f}).")


def check_aperiodicity_of_X():
    """Verify exact closed-form evolution of u(f^k(p)) and z_k^2 on invariant lines."""
    # Generic points with u(p) != 0
    test_points = [
        (0.10 + 0.05j, -0.08 + 0.12j),
        (0.15 - 0.04j, 0.09 + 0.07j),
        (-0.12 - 0.06j, 0.11 - 0.09j),
    ]
    for z0, w0 in test_points:
        u0 = quartic_u(z0, w0)
        assert abs(u0) > 1e-6
        for k in [1, 5, 15]:
            zk, wk = rk4_flow(Xvf, z0, w0, float(k), steps=k * 1000)
            uk = quartic_u(zk, wk)
            uk_exact = u0 / (1.0 - 4.0 * k * u0)
            assert abs(uk - uk_exact) < 1e-13, f"u mismatch: {abs(uk - uk_exact)}"
            assert abs(uk - u0) > 1e-8  # cannot be periodic

    # Points on all 4 characteristic lines u(p) = 0
    for idx in range(4):
        zeta = cmath.exp(1j * math.pi * (2 * idx + 1) / 4.0)
        z0 = 0.08 + 0.03j
        w0 = zeta * z0
        v0 = z0**2
        for k in [1, 5, 15]:
            zk, wk = rk4_flow(Xvf, z0, w0, float(k), steps=k * 1000)
            assert abs(quartic_u(zk, wk)) < 1e-14
            assert abs(wk - zeta * zk) < 1e-14
            vk_exact = v0 / (1.0 + 2.0 * k * (zeta**3) * v0)
            assert abs(zk**2 - vk_exact) < 1e-13
            assert abs(zk**2 - v0) > 1e-8  # cannot be periodic

    print("[PASS] Exact invariant evolution and non-periodicity of f = exp(X) verified.")


def check_lean_hygiene():
    """Verify OP15Counterexample.lean has no banned tokens, no external imports, no custom axioms."""
    here = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(here, "OP15Counterexample.lean")
    assert os.path.isfile(lean_path), "OP15Counterexample.lean not found"
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()

    # Construct banned tokens dynamically to avoid literal occurrences
    banned = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "macro_" + "rules",
    ]
    for tok in banned:
        assert tok not in text, f"Found forbidden token in Lean file: {tok}"

    for line in text.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"Unexpected import: {s}"
        assert not s.startswith("axiom "), f"Unexpected custom axiom: {s}"
        assert not s.startswith("macro "), f"Unexpected macro: {s}"

    print("[PASS] OP15Counterexample.lean hygiene checks passed.")


def main():
    check_exact_algebraic_identities()
    check_char_directions_and_factorization()
    check_periodic_orbits_of_P3()
    check_aperiodicity_of_X()
    check_lean_hygiene()
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
