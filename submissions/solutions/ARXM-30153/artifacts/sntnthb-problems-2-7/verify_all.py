#!/usr/bin/env python3
"""Independent verification for the negative resolution of Problems 2 and 7
in arXiv:1407.1142 (Stephan Fackler, 'Regularity Properties of Sectorial
Operators: Counterexamples and Open Problems').

Uses Python standard library only (math, fractions, cmath).
"""

from fractions import Fraction
import cmath
import math


def alpha(m: int) -> int:
    """alpha_m = 2^(2m - 1) for m >= 1."""
    return 1 << (2 * m - 1)


def beta(m: int) -> int:
    """beta_m = 2^(2m) = 2 * alpha_m for m >= 1."""
    return 1 << (2 * m)


def verify_block_algebra() -> None:
    """Verify exact 2x2 block matrix identities over Q."""
    for m in range(1, 25):
        a = Fraction(alpha(m))
        b = Fraction(beta(m))
        assert b == 2 * a

        # A_m = [[a, -a], [0, 2a]], A_m^{-1} = [[1/a, 1/(2a)], [0, 1/(2a)]]
        A = ((a, -a), (Fraction(0), b))
        Ainv = ((1 / a, 1 / b), (Fraction(0), 1 / b))
        for i in range(2):
            for j in range(2):
                prod1 = A[i][0] * Ainv[0][j] + A[i][1] * Ainv[1][j]
                prod2 = Ainv[i][0] * A[0][j] + Ainv[i][1] * A[1][j]
                expected = Fraction(1 if i == j else 0)
                assert prod1 == expected and prod2 == expected

        # Exact resolvent at q_m = -a:
        # (q_m I - A_m) = [[-2a, a], [0, -3a]]
        # q_m (q_m I - A_m)^{-1} (0, 1)^T = (1/6, 1/3)^T
        q = -a
        M = ((q - a, a), (Fraction(0), q - b))
        # Solve M * v = (0, q)
        v1 = q / (q - b)
        v0 = -a * v1 / (q - a)
        assert v0 == Fraction(1, 6), f"Got {v0}"
        assert v1 == Fraction(1, 3), f"Got {v1}"
        # Check M * (v0, v1) == (0, q)
        assert M[0][0] * v0 + M[0][1] * v1 == 0
        assert M[1][0] * v0 + M[1][1] * v1 == q

    print("[PASS] Exact 2x2 block algebra and q_m R(q_m, A_m) v_m = (1/6, 1/3)")


def verify_semigroup_law_and_telescoping() -> None:
    """Verify exact semigroup law T_m(s) T_m(t) = T_m(s+t), positivity,
    and the telescoping upper bound ||T(t)||_{X_0} <= 2."""
    # Exact algebraic semigroup law over Q for arbitrary a1, b1, a2, b2
    test_vals = [
        (Fraction(1, 2), Fraction(1, 4), Fraction(1, 3), Fraction(1, 9)),
        (Fraction(3, 5), Fraction(2, 5), Fraction(4, 7), Fraction(1, 7)),
        (Fraction(1), Fraction(1), Fraction(1, 5), Fraction(1, 25)),
    ]
    for a1, b1, a2, b2 in test_vals:
        T1 = ((a1, a1 - b1), (Fraction(0), b1))
        T2 = ((a2, a2 - b2), (Fraction(0), b2))
        T12 = (
            (
                T1[0][0] * T2[0][0] + T1[0][1] * T2[1][0],
                T1[0][0] * T2[0][1] + T1[0][1] * T2[1][1],
            ),
            (
                T1[1][0] * T2[0][0] + T1[1][1] * T2[1][0],
                T1[1][0] * T2[0][1] + T1[1][1] * T2[1][1],
            ),
        )
        assert T12 == ((a1 * a2, a1 * a2 - b1 * b2), (Fraction(0), b1 * b2))

    # Numerical verification of telescoping semigroup bound across t > 0
    for t in [1e-6, 1e-4, 1e-2, 0.1, 0.5, 1.0, 3.0, 10.0]:
        s_l1 = 0.0
        s_l4 = 0.0
        for m in range(1, 60):
            a = alpha(m)
            b = beta(m)
            d = math.exp(-t * a) - math.exp(-t * b)
            assert d >= 0.0
            s_l1 += d
            s_l4 += d ** 4
        assert s_l1 <= math.exp(-t * alpha(1)) + 1e-15 <= 1.0 + 1e-15
        assert s_l4 ** 0.25 <= s_l1 + 1e-15 <= 1.0 + 1e-15

    print("[PASS] Semigroup law, positivity, and telescoping bound ||T(t)||_{X_0} <= 2")


def verify_sectoriality_and_resolvent_telescoping() -> None:
    """Verify exact sector distance identity and telescoping resolvent bound."""
    # Exact rational telescoping identity for R > 0
    for R_num, R_den in [(1, 10), (1, 1), (7, 3), (100, 1), (10000, 1)]:
        R = Fraction(R_num, R_den)
        total = Fraction(0)
        for m in range(1, 20):
            a = Fraction(alpha(m))
            b = Fraction(beta(m))
            term = R * (b - a) / ((R + a) * (R + b))
            assert term == R * (1 / (R + a) - 1 / (R + b))
            total += term
        assert total < R / (R + alpha(1)) < 1

    # Numerical check of ||lambda R(lambda, A)|| on rays outside Sigma_eps
    for eps in [0.05, 0.2, 0.5, 1.0, math.pi / 2]:
        s = math.sin(eps / 2.0)
        bound = 1.0 / s + 1.0 / (s * s)
        for theta in [eps, (eps + math.pi) / 2.0, math.pi]:
            for R in [0.01, 0.5, 2.0, 10.0, 500.0]:
                lam = R * cmath.exp(1j * theta)
                diag_max = 0.0
                off_l4_sum = 0.0
                for m in range(1, 40):
                    a = float(alpha(m))
                    b = float(beta(m))
                    d1 = abs(lam / (lam - a))
                    d2 = abs(lam / (lam - b))
                    diag_max = max(diag_max, d1, d2)
                    c_m = abs(-lam * (b - a) / ((lam - a) * (lam - b)))
                    off_l4_sum += c_m ** 4
                op_upper = diag_max + off_l4_sum ** 0.25
                assert op_upper <= bound + 1e-12

    print("[PASS] Sectoriality omega(A) = 0 and telescoping resolvent bounds")


def x0_norm(y_vec: list[float], z_vec: list[float]) -> float:
    """Norm on X_0 = ell_2 oplus_4 ell_4."""
    y_l2_sq = sum(v * v for v in y_vec)
    z_l4_4 = sum(v ** 4 for v in z_vec)
    return (y_l2_sq ** 2 + z_l4_4) ** 0.25


def apply_T(t: float, y_vec: list[float], z_vec: list[float]) -> tuple[list[float], list[float]]:
    """Apply T(t) to a finitely supported (y, z) in X_0."""
    n = len(y_vec)
    y_out = []
    z_out = []
    for idx in range(n):
        m = idx + 1
        ea = math.exp(-t * alpha(m))
        eb = math.exp(-t * beta(m))
        y_out.append(ea * y_vec[idx] + (ea - eb) * z_vec[idx])
        z_out.append(eb * z_vec[idx])
    return y_out, z_out


def renorm_approx(y_vec: list[float], z_vec: list[float], grid: list[float]) -> float:
    """Approximate ||(y, z)||' = sup_{t >= 0} ||T(t)(|y|, |z|)||_{X_0} on a dense grid."""
    ay = [abs(v) for v in y_vec]
    az = [abs(v) for v in z_vec]
    best = 0.0
    for t in grid:
        ty, tz = apply_T(t, ay, az)
        val = x0_norm(ty, tz)
        if val > best:
            best = val
    return best


def verify_renorming_and_r_blowup() -> None:
    """Numerically check renorming contractivity and exact R-bound blow-up."""
    # Dense time grid for numerical check of contractivity
    grid = [0.0] + [10.0 ** (-5 + 7 * k / 200.0) for k in range(201)]

    test_vectors = [
        ([1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0]),
        ([0.0, 0.0, 0.0, 0.0], [1.0, 1.0, 1.0, 1.0]),
        ([0.3, -0.7, 0.2, 0.5], [-0.4, 0.8, -0.1, 0.9]),
        ([1.0, 2.0, -1.5, 0.5], [0.5, -1.0, 2.0, -0.5]),
    ]
    for y, z in test_vectors:
        n0 = x0_norm(y, z)
        np_val = renorm_approx(y, z, grid)
        assert n0 - 1e-12 <= np_val <= 2.0 * n0 + 1e-12
        for s in [0.0, 1e-3, 0.05, 0.2, 1.0]:
            sy, sz = apply_T(s, y, z)
            # Use shifted grid union original grid to avoid discretization artifact
            shifted_grid = sorted(set(grid + [s + t for t in grid]))
            np_s = renorm_approx(sy, sz, grid)
            np_orig = renorm_approx(y, z, shifted_grid)
            assert np_s <= np_orig + 1e-12

    # Exact R-bound lower bound for N = 1, 2, 4, 8, 16, 64, 256, 1024
    for N in [1, 2, 4, 8, 16, 64, 256, 1024]:
        # Input: x_m = (0, e_m), ||sum eps_m x_m||_{X_0}^4 = N
        in_4 = Fraction(N)
        # Renormed input^4 <= 16 * N
        in_renorm_4_upper = 16 * in_4
        # Output: q_m R(q_m, A) x_m = (1/6 e_m, 1/3 e_m)
        # ||sum eps_m q_m R(q_m, A) x_m||_{X_0}^4 = N^2 / 6^4 + N / 3^4
        out_4 = Fraction(N * N, 6 ** 4) + Fraction(N, 3 ** 4)
        assert out_4 > Fraction(N * N, 1296)
        ratio_4 = out_4 / in_renorm_4_upper
        assert ratio_4 > Fraction(N, 12 ** 4)

    # Exhaustive check over all 2^N sign choices for N = 1..8
    for N in range(1, 9):
        for mask in range(1 << N):
            signs = [1.0 if (mask >> k) & 1 else -1.0 for k in range(N)]
            in_norm = x0_norm([0.0] * N, signs)
            out_norm = x0_norm([s / 6.0 for s in signs], [s / 3.0 for s in signs])
            assert abs(in_norm - N ** 0.25) < 1e-12
            expected_out = ((N / 36.0) ** 2 + N / 81.0) ** 0.25
            assert abs(out_norm - expected_out) < 1e-12
            assert out_norm / (2.0 * in_norm) > (N ** 0.25) / 12.0

    print("[PASS] Lattice renorming contractivity and exact R-bound >= (1/12) N^(1/4)")


if __name__ == "__main__":
    verify_block_algebra()
    verify_semigroup_law_and_telescoping()
    verify_sectoriality_and_resolvent_telescoping()
    verify_renorming_and_r_blowup()
    print("ALL INDEPENDENT CHECKS PASSED.")
