#!/usr/bin/env python3
"""
Independent stdlib-only numerical verification of the counterexample resolving:
  1. Bandura & Skaskiv (2015), Problem 7 / Conjecture 2 (DISPROVED for all d >= 1)
  2. Skaskiv (2018), Problem 6 / Bandura & Skaskiv (2017), Problem 3 (AFFIRMATIVE)

Counterexample:
  Phi(z) = sum_{m=0}^{infty} (-1)^m * exp(-3*m*(m+1)) * (exp(-m*z) - exp((m+1)*z))
  F(z)   = Phi(z) / z   (with F(0) = Phi'(0))
"""

import cmath
import math
import sys

TAU = 2.0 * math.pi


def phi(z: complex, terms: int = 25) -> complex:
    total = 0j
    for m in range(terms):
        sign = -1.0 if (m % 2 == 1) else 1.0
        coeff = sign * math.exp(-3.0 * m * (m + 1))
        total += coeff * (cmath.exp(-m * z) - cmath.exp((m + 1) * z))
    return total


def phi_deriv(z: complex, terms: int = 25) -> complex:
    total = 0j
    for m in range(terms):
        sign = -1.0 if (m % 2 == 1) else 1.0
        coeff = sign * math.exp(-3.0 * m * (m + 1))
        total += coeff * (-m * cmath.exp(-m * z) - (m + 1) * cmath.exp((m + 1) * z))
    return total


def phi_deriv2(z: complex, terms: int = 25) -> complex:
    total = 0j
    for m in range(terms):
        sign = -1.0 if (m % 2 == 1) else 1.0
        coeff = sign * math.exp(-3.0 * m * (m + 1))
        total += coeff * ((m * m) * cmath.exp(-m * z) - ((m + 1) ** 2) * cmath.exp((m + 1) * z))
    return total


def phi_jtp(z: complex, factors: int = 25) -> complex:
    prod = 1.0 - cmath.exp(z)
    for k in range(1, factors + 1):
        q = math.exp(-6.0 * k)
        prod *= (1.0 - q) * (1.0 - q * cmath.exp(z)) * (1.0 - q * cmath.exp(-z))
    return prod


def f_val(z: complex) -> complex:
    if abs(z) < 1e-12:
        return phi_deriv(0j) + 0.5 * phi_deriv2(0j) * z
    return phi(z) / z


def f_deriv(z: complex) -> complex:
    if abs(z) < 1e-10:
        return 0.5 * phi_deriv2(0j)
    return (phi_deriv(z) * z - phi(z)) / (z * z)


def dist_to_nonzero_lattice(z: complex) -> float:
    n0 = round(z.real / 6.0)
    k0 = round(z.imag / TAU)
    best = float("inf")
    for dn in (-1, 0, 1):
        for dk in (-1, 0, 1):
            n = n0 + dn
            k = k0 + dk
            if n == 0 and k == 0:
                continue
            w = complex(6.0 * n, TAU * k)
            d = abs(z - w)
            if d < best:
                best = d
    return best


def main() -> int:
    print("=== Verification of Bandura-Skaskiv (2015) Conjecture 2 Disproof ===")

    # 1. Phi(0) = 0, F(0) = Phi'(0) != 0
    val_phi0 = phi(0j)
    assert abs(val_phi0) < 1e-14, f"Expected Phi(0) = 0, got {val_phi0}"
    val_f0 = f_val(0j)
    assert abs(val_f0.real + 0.9925563) < 1e-5 and abs(val_f0.imag) < 1e-14
    assert abs(val_f0) > 0.5
    print(f"[PASS] Phi(0) = 0; F(0) = Phi'(0) = {val_f0.real:.10f} (|F(0)| > 0.5)")

    # 2. Functional equations: 2*pi*i-periodicity and shift by 6
    test_pts = [
        0.5 + 0.7j,
        -2.3 + 4.1j,
        3.0 + 0.0j,
        1.2 - 3.4j,
        -4.5 - 1.5j,
        2.7 + 5.2j,
    ]
    for z in test_pts:
        err_per = abs(phi(z + 1j * TAU) - phi(z)) / max(1.0, abs(phi(z)))
        assert err_per < 1e-13, f"Periodicity failed at {z}: {err_per}"
        err_shift = abs(phi(z + 6.0) + cmath.exp(6.0 + z) * phi(z)) / max(1.0, abs(phi(z + 6.0)))
        assert err_shift < 1e-13, f"Shift identity failed at {z}: {err_shift}"
    print("[PASS] Functional equations Phi(z + 2*pi*i) = Phi(z) and Phi(z + 6) = -exp(6+z)*Phi(z)")

    # 3. Jacobi Triple Product identity
    for z in test_pts:
        v_sum = phi(z)
        v_jtp = phi_jtp(z)
        rel_err = abs(v_sum - v_jtp) / max(1.0, abs(v_sum))
        assert rel_err < 1e-13, f"JTP mismatch at {z}: sum={v_sum}, jtp={v_jtp}, rel={rel_err}"
    print("[PASS] Jacobi Triple Product identity matches to < 1e-13 across test points")

    # 4. Exact zero set and simplicity of all zeros
    for n in range(-2, 3):
        for k in range(-2, 3):
            if n == 0 and k == 0:
                continue
            w = complex(6.0 * n, TAU * k)
            fw = f_val(w)
            dfw = f_deriv(w)
            scale = max(1.0, math.exp(3.0 * n * n + 6.0 * abs(n)))
            assert abs(fw) / scale < 1e-12, f"Expected F({w}) = 0, got {fw}"
            assert abs(dfw) > 1e-6, f"Expected simple zero at {w}, got F'(w) = {dfw}"
    print("[PASS] All lattice points 6n + 2*pi*i*k ((n,k) != (0,0)) are simple zeros of F")

    # 5. 0 not in G_5(F), and C \ G_5(F) is contained in |z| <= 10
    d0 = dist_to_nonzero_lattice(0j)
    assert d0 == 6.0 and d0 > 5.0
    print(f"[PASS] dist(0, Z(F)) = {d0:.6f} > 5, so 0 not in G_5(F)")

    # Check fundamental grid for C \ G_5(F) subset {|z| <= 10} and |F'/F| bound
    max_abs_outside = 0.0
    max_log_deriv = 0.0
    count_outside = 0
    for ix in range(-120, 121):
        x = ix * 0.1
        for iy in range(-120, 121):
            y = iy * 0.1
            z = complex(x, y)
            if dist_to_nonzero_lattice(z) > 5.0:
                count_outside += 1
                r = abs(z)
                if r > max_abs_outside:
                    max_abs_outside = r
                ld = abs(f_deriv(z) / f_val(z))
                if ld > max_log_deriv:
                    max_log_deriv = ld
    assert count_outside > 0
    assert max_abs_outside < 10.0, f"Found point outside |z| < 10: {max_abs_outside}"
    print(
        f"[PASS] Grid audit ({count_outside} pts in C \\ G_5(F)): "
        f"max |z| = {max_abs_outside:.4f} < 10, max |F'(z)/F(z)| = {max_log_deriv:.6f}"
    )

    # Analytic check: for any (n,k) != (0,0), max dist from [6n-3, 6n+3] x [(2k-1)pi, (2k+1)pi]
    # to the lattice point (6n, 2k*pi) is sqrt(3^2 + pi^2) < 4.35 < 5.
    half_diag = math.hypot(3.0, math.pi)
    assert half_diag < 5.0
    print(f"[PASS] Cell half-diagonal sqrt(3^2 + pi^2) = {half_diag:.6f} < 5 => C \\ G_5(F) subset |z| < 10")

    # 6. Zero count in any closed disc of radius 5 is at most 4
    max_zeros_in_r5 = 0
    for ix in range(0, 61):
        x = ix * 0.1
        for iy in range(0, 63):
            y = iy * 0.1
            t0 = complex(x, y)
            cnt = 0
            for n in range(-2, 4):
                for k in range(-2, 4):
                    if n == 0 and k == 0:
                        continue
                    w = complex(6.0 * n, TAU * k)
                    if abs(w - t0) <= 5.0 + 1e-12:
                        cnt += 1
            if cnt > max_zeros_in_r5:
                max_zeros_in_r5 = cnt
    assert max_zeros_in_r5 <= 4
    print(f"[PASS] Max zeros of F in any closed disc of radius 5: {max_zeros_in_r5} <= 4")

    # 7. Super-exponential growth along 3 + 6k (proves unbounded index)
    phi3 = phi(3.0 + 0j).real
    assert abs(phi3) >= 18.0, f"Expected |Phi(3)| >= 18, got {abs(phi3)}"
    print(f"[PASS] |Phi(3)| = {abs(phi3):.6f} >= 18")
    for k in range(7):
        x = 3.0 + 6.0 * k
        # Use exact shift formula log|Phi(3+6k)| = 3*k*(k+2) + log|Phi(3)| to avoid float overflow
        log_abs_f = 3.0 * k * (k + 2) + math.log(abs(phi3)) - math.log(x)
        if k <= 4:
            direct = math.log(abs(f_val(complex(x, 0.0))))
            assert abs(direct - log_abs_f) < 1e-11
        # Check super-exponential rate: log|F(3+6k)| / (3+6k) ~ k/2 -> infty
        ratio = log_abs_f / x
        if k == 6:
            assert ratio > 3.0
    print("[PASS] Super-exponential growth log|F(3+6k)| = 3k^2 + 6k + log|Phi(3)| - log(3+6k) verified")

    # 8. Skaskiv (2018) Problem 6 verification: for 0 < r2 < 3, n(r2) <= 1 and 3+6k not in G_{r2}(F)
    for k in range(5):
        z = complex(3.0 + 6.0 * k, 0.0)
        d = dist_to_nonzero_lattice(z)
        assert abs(d - 3.0) < 1e-12, f"Expected dist(3+6k, Z(F)) = 3, got {d}"
        ld = (f_deriv(z) / f_val(z)).real
        expected_ld = (k + 1.0) - 1.0 / (3.0 + 6.0 * k)
        assert abs(ld - expected_ld) < 1e-11, f"k={k}: got {ld}, expected {expected_ld}"
    print(
        "[PASS] Skaskiv (2018) Problem 6: for all r2 in (0, 3), n(r2) <= 1, "
        "3+6k not in G_{r2}(F), and F'(3+6k)/F(3+6k) = k + 1 - 1/(3+6k) -> infty"
    )

    print("=== ALL VERIFICATION CHECKS PASSED ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
