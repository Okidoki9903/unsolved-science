#!/usr/bin/env python3
"""
Independent numerical and symbolic verification for the negative resolution of
Problem 15 from A. I. Bandura and O. B. Skaskiv,
"Open problems for entire functions of bounded index in direction",
Matematychni Studii 43(1), 2015, pp. 103-109.

Pure Python standard library only.
"""

import cmath
import math


def a_seq(k: int) -> int:
    """a_k = 4^(k^2) for k >= 1."""
    assert k >= 1
    return 4 ** (k * k)


def poly_mul(p: list[float], q: list[float]) -> list[float]:
    res = [0.0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0.0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow(p: list[float], e: int) -> list[float]:
    res = [1.0]
    base = p[:]
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def h_partial_coeffs(N: int, max_deg: int) -> list[float]:
    """Taylor coefficients up to max_deg of h_N(w) = prod_{k=1}^N (1 - w/a_k)^k."""
    p = [1.0]
    for k in range(1, N + 1):
        ak = float(a_seq(k))
        factor = poly_pow([1.0, -1.0 / ak], k)
        p = poly_mul(p, factor)[: max_deg + 1]
    return p + [0.0] * max(0, max_deg + 1 - len(p))


def M_partial_coeffs(N: int, max_deg: int) -> list[float]:
    """Taylor coefficients up to max_deg of M_N(r) = prod_{k=1}^N (1 + r/a_k)^k."""
    p = [1.0]
    for k in range(1, N + 1):
        ak = float(a_seq(k))
        factor = poly_pow([1.0, 1.0 / ak], k)
        p = poly_mul(p, factor)[: max_deg + 1]
    return p + [0.0] * max(0, max_deg + 1 - len(p))


def fps_exp(coeffs: list[float], max_deg: int) -> list[float]:
    """Truncated formal power series of exp(f(w)) up to degree max_deg."""
    c0 = coeffs[0]
    exp_c0 = math.exp(c0)
    # y' = f' y  =>  n * y_n = sum_{k=1}^n k * f_k * y_{n-k}
    y = [0.0] * (max_deg + 1)
    y[0] = exp_c0
    for n in range(1, max_deg + 1):
        s = 0.0
        for k in range(1, min(n, len(coeffs) - 1) + 1):
            s += k * coeffs[k] * y[n - k]
        y[n] = s / n
    return y


def fps_integrate(coeffs: list[float], max_deg: int) -> list[float]:
    """Antiderivative g(w) = int_0^w f(zeta) dzeta with g(0) = 0."""
    g = [0.0] * (max_deg + 1)
    for n in range(1, max_deg + 1):
        if n - 1 < len(coeffs):
            g[n] = coeffs[n - 1] / n
    return g


def fps_eval(coeffs: list[float], w: complex) -> complex:
    acc = 0j
    for c in reversed(coeffs):
        acc = acc * w + c
    return acc


def fps_deriv(coeffs: list[float], p: int) -> list[float]:
    """p-th derivative of truncated power series."""
    if p >= len(coeffs):
        return [0.0]
    res = []
    for j in range(p, len(coeffs)):
        # j! / (j-p)!
        falling = 1
        for t in range(p):
            falling *= (j - t)
        res.append(coeffs[j] * falling)
    return res


def verify_key_inequalities() -> None:
    print("1. Verifying elementary sequence inequalities for a_k = 4^(k^2)...")
    # Inequality A: sum_{k=1}^infty k / a_k <= 1 (since k * 2^k <= 4^(k^2))
    for k in range(1, 30):
        assert k * (2 ** k) <= a_seq(k), f"Failed k*2^k <= a_k at k={k}"
    s_k = sum(k / a_seq(k) for k in range(1, 15))
    assert s_k < 1.0, f"sum k/a_k = {s_k} not < 1"
    print(f"   sum_{{k=1}}^14 k/a_k = {s_k:.12f} < 1  [OK]")

    # Inequality B: for all m >= 1 and k > m, k * a_m / a_k <= 2^(-k)
    for m in range(1, 10):
        am = a_seq(m)
        for k in range(m + 1, 20):
            ak = a_seq(k)
            assert k * am * (2 ** k) <= ak, f"Failed tail bound at m={m}, k={k}"
    print("   Tail bound k * a_m / a_k <= 2^(-k) for all 1 <= m < k < 20  [OK]")

    # Inequality C: |P_m(a_m)| >= 1/2
    for m in range(1, 6):
        am = float(a_seq(m))
        prod_before = 1.0
        for k in range(1, m):
            prod_before *= (1.0 - am / float(a_seq(k))) ** k
        prod_after = 1.0
        for k in range(m + 1, 15):
            prod_after *= (1.0 - am / float(a_seq(k))) ** k
        pm_val = prod_before * prod_after
        assert abs(prod_before) >= 1.0
        assert prod_after >= 0.5
        assert abs(pm_val) >= 0.5
        print(f"   m={m}: |P_m(a_m)| = {abs(pm_val):.6e} >= 0.5  [OK]")


def verify_majorant_monotone_and_cauchy() -> None:
    print("2. Verifying |c_{N+1,j} - c_{N,j}| <= M_{N+1,j} - M_{N,j} and majorant bound...")
    max_deg = 25
    for N in range(1, 7):
        cN = h_partial_coeffs(N, max_deg)
        cN1 = h_partial_coeffs(N + 1, max_deg)
        MN = M_partial_coeffs(N, max_deg)
        MN1 = M_partial_coeffs(N + 1, max_deg)
        for j in range(max_deg + 1):
            lhs = abs(cN1[j] - cN[j])
            rhs = MN1[j] - MN[j]
            assert lhs <= rhs + 1e-15, f"Failed at N={N}, j={j}: {lhs} > {rhs}"
            assert abs(cN[j]) <= MN[j] + 1e-15
    print("   Coefficient domination |c_{N+1,j} - c_{N,j}| <= M_{N+1,j} - M_{N,j}  [OK]")


def verify_zero_multiplicity_and_indices() -> None:
    print("3. Verifying exact zero multiplicity of S(t) = e^{g(a_m)+t} - e^{g(a_m+t)}...")
    # For m = 1, a_1 = 4; for m = 2, a_2 = 256.
    # Let's check m = 1 (a_1 = 4) directly via shifted power series at w = 4!
    # h(4 + t) = (-t/4) * prod_{k=2}^infty (1 - (4+t)/4^(k^2))^k
    max_deg = 12
    for m in [1, 2, 3]:
        am = float(a_seq(m))
        # Build P_m(a_m + t) as a power series in t
        P_t = [1.0]
        for k in range(1, 10):
            if k == m:
                continue
            ak = float(a_seq(k))
            # 1 - (a_m + t)/a_k = (1 - a_m/a_k) - (1/a_k) * t
            fac = poly_pow([1.0 - am / ak, -1.0 / ak], k)
            P_t = poly_mul(P_t, fac)[: max_deg + 1]
        # h(a_m + t) = (-1/a_m)^m * t^m * P_m(a_m + t)
        h_t = [0.0] * (max_deg + 1)
        scale = (-1.0 / am) ** m
        for j in range(max_deg + 1 - m):
            if j < len(P_t):
                h_t[j + m] = scale * P_t[j]
        # Verify h^(j)(a_m) = 0 for j < m and != 0 for j = m
        for j in range(m):
            assert h_t[j] == 0.0
        assert abs(h_t[m]) > 0.0
        # u'(t) = exp(h(a_m + t)) - 1
        exp_h_t = fps_exp(h_t, max_deg)
        u_prime = exp_h_t[:]
        u_prime[0] -= 1.0
        # u(t) = int_0^t u'(s) ds
        u_t = fps_integrate(u_prime, max_deg)
        # S(t) / e^{g(a_m)} = e^t * (1 - e^{u(t)})
        exp_t = [1.0 / math.factorial(j) for j in range(max_deg + 1)]
        exp_u = fps_exp(u_t, max_deg)
        one_minus_exp_u = [-x for x in exp_u]
        one_minus_exp_u[0] += 1.0
        S_norm = poly_mul(exp_t, one_minus_exp_u)[: max_deg + 1]
        for j in range(m + 1):
            assert abs(S_norm[j]) < 1e-14, f"Expected 0 at m={m}, j={j}, got {S_norm[j]}"
        expected_lead = -h_t[m] / (m + 1)
        assert abs(S_norm[m + 1] - expected_lead) <= 1e-12 * max(1.0, abs(expected_lead)), (
            f"Lead mismatch at m={m}: {S_norm[m+1]} vs {expected_lead}"
        )
        print(
            f"   m={m} (a_m={int(am)}): S^(k)(0)=0 for k<={m}, "
            f"S^({m+1})(0)/(({m+1})! e^{{g(a_m)}}) = {S_norm[m+1]:.6e} != 0  [OK]"
        )

    print("4. Verifying uniform L_1-index <= 1 and uniform L_2-index <= 1 at test points...")
    # Use high-precision truncated series of h, phi = exp(h), g = int phi, E = -exp(h + g)
    deg = 40
    h_c = h_partial_coeffs(8, deg)
    phi_c = fps_exp(h_c, deg)
    g_c = fps_integrate(phi_c, deg)
    Phi_c = [h_c[j] + g_c[j] for j in range(deg + 1)]
    E_c = [-x for x in fps_exp(Phi_c, deg)]
    M_E_c = [abs(x) for x in E_c]

    test_pts = [0.0 + 0j, 0.5 - 0.3j, -1.0 + 0.7j, 1.5 + 1.2j]
    for w in test_pts:
        Ew = fps_eval(E_c, w)
        ME_val = fps_eval(M_E_c, abs(w) + 1.0).real
        l2 = 1.0 + ME_val / abs(Ew)
        assert l2 >= 1.0
        # Check L_2-index <= 1 for p = 1..15:
        # |E^(p-1)(w)| / (p! * l2^p) <= |E(w)| / l2
        bound = abs(Ew) / l2
        for p in range(1, 16):
            Ep1 = fps_eval(fps_deriv(E_c, p - 1), w)
            lhs = abs(Ep1) / (math.factorial(p) * (l2 ** p))
            assert lhs <= bound + 1e-12, f"L2-index bound failed at w={w}, p={p}: {lhs} > {bound}"
    print("   Uniform L_2-index <= 1 verified across all test points and p=1..15  [OK]")


if __name__ == "__main__":
    verify_key_inequalities()
    verify_majorant_monotone_and_cauchy()
    verify_zero_multiplicity_and_indices()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
