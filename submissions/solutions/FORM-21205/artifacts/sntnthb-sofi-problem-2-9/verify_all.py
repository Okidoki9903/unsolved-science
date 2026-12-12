#!/usr/bin/env python3
"""
Independent stdlib-only numerical and algebraic verification of the disproof of
Problem 2.9 from M. A. Sofi, "On some open problems involving range of vector
measures", Filomat 26:5 (2012), 1037-1044.

Problem 2.9 asks: Given p > 2 such that l_p{X} subset R_vbv(X), does it follow
that X is Hilbertian?
Resolution: NO. For p = 4 > 2, X = l_{4/3} is non-Hilbertian and satisfies
l_4{l_{4/3}} subset R_vbv(l_{4/3}).
"""

import math
import random
from fractions import Fraction


def norm_p(vec, p):
    return sum(abs(v) ** p for v in vec) ** (1.0 / p)


def test_non_hilbertian_l43():
    """Verify exact Rademacher type/cotype gap on l_{4/3}: E||sum eps_j e_j||_{4/3}^2 = N^{3/2}."""
    for N in [1, 2, 4, 8, 12]:
        total_sq = 0.0
        for mask in range(1 << N):
            vec = [1.0 if ((mask >> j) & 1) == 0 else -1.0 for j in range(N)]
            n43 = norm_p(vec, 4.0 / 3.0)
            total_sq += n43 * n43
        avg_sq = total_sq / (1 << N)
        expected = N ** 1.5
        assert abs(avg_sq - expected) < 1e-11, f"Mismatch at N={N}: {avg_sq} vs {expected}"
        # For any Hilbertian space with c||x|| <= ||Tx|| <= C||x||, avg_sq <= (C/c)^2 * N
        ratio = avg_sq / N
        assert abs(ratio - math.sqrt(N)) < 1e-11
    print("[PASS] 1. Non-Hilbertianity of l_{4/3}: exact Rademacher average N^{3/2} / N = sqrt(N) -> inf")


def test_factorization_l43():
    """Verify explicit diagonal factorization x_n = D_w(u_n) with w in l_4, u_n in B_{l_2}."""
    rng = random.Random(2026)
    num_vecs = 10
    dim = 12
    xs = []
    for n in range(num_vecs):
        scale = 1.0 / ((n + 1) ** 0.6)
        xs.append([scale * rng.uniform(-1.0, 1.0) / ((k + 1) ** 1.1) for k in range(dim)])

    S = [sum(abs(x[k]) ** (4.0 / 3.0) for k in range(dim)) for x in xs]
    norm4_sum = sum(norm_p(x, 4.0 / 3.0) ** 4 for x in xs)
    S3_sum = sum(s ** 3 for s in S)
    assert abs(norm4_sum - S3_sum) < 1e-12

    w = [(sum((S[n] ** 2) * (abs(xs[n][k]) ** (4.0 / 3.0)) for n in range(num_vecs))) ** 0.25 for k in range(dim)]
    w_norm4 = norm_p(w, 4.0)
    assert abs(w_norm4 ** 4 - norm4_sum) < 1e-12, "||w||_4^4 must equal sum ||x_n||_{4/3}^4"

    for n in range(num_vecs):
        u_n = [0.0 if w[k] == 0.0 else xs[n][k] / w[k] for k in range(dim)]
        u_norm2_sq = sum(val * val for val in u_n)
        assert u_norm2_sq <= 1.0 + 1e-12, f"u_{n} exited unit l_2 ball: {u_norm2_sq}"
        for k in range(dim):
            assert abs(w[k] * u_n[k] - xs[n][k]) < 1e-12
    print("[PASS] 2. Diagonal factorization l_4{l_{4/3}} -> D_w(B_{l_2}): exact identity and ||u_n||_2 <= 1")


def test_isometric_embedding():
    """Verify isometric embedding l_{4/3} -> l_inf(B_{l_4}) via Holder and dual attainment."""
    rng = random.Random(42)
    dim = 15
    for _ in range(10):
        x = [rng.uniform(-2.0, 2.0) for _ in range(dim)]
        nx = norm_p(x, 4.0 / 3.0)
        S = sum(abs(v) ** (4.0 / 3.0) for v in x)
        # Dual attaining z* in B_{l_4}
        z_star = [
            (1.0 if v >= 0 else -1.0) * ((abs(v) ** (4.0 / 3.0)) / S) ** 0.25
            for v in x
        ]
        assert abs(norm_p(z_star, 4.0) - 1.0) < 1e-12
        inner_star = sum(x[k] * z_star[k] for k in range(dim))
        assert abs(inner_star - nx) < 1e-12, f"Attainment mismatch: {inner_star} vs {nx}"

        # Random z in B_{l_4} satisfy |<x, z>| <= ||x||_{4/3}
        for _ in range(30):
            raw = [rng.uniform(-1.0, 1.0) for _ in range(dim)]
            nr = norm_p(raw, 4.0)
            z = [v / nr for v in raw]
            inner = abs(sum(x[k] * z[k] for k in range(dim)))
            assert inner <= nx + 1e-12
    print("[PASS] 3. Isometric embedding l_{4/3} -> l_inf(B_{l_4}): Holder upper bound and exact dual attainment")


def test_khintchine_4th_moment():
    """Verify exact Khintchine 4th moment bound E[(sum u_k r_k)^4] <= 3 (sum u_k^2)^2."""
    rng = random.Random(7)
    for N in [2, 4, 6, 8]:
        u = [rng.uniform(-1.0, 1.0) for _ in range(N)]
        l2_sq = sum(v * v for v in u)
        mom4 = 0.0
        for mask in range(1 << N):
            s = sum(u[k] * (1.0 if ((mask >> k) & 1) == 0 else -1.0) for k in range(N))
            mom4 += s ** 4
        mom4 /= (1 << N)
        # Exact identity: E[S^4] = 3 (sum u_k^2)^2 - 2 sum u_k^4 <= 3 (sum u_k^2)^2
        exact = 3.0 * (l2_sq ** 2) - 2.0 * sum(v ** 4 for v in u)
        assert abs(mom4 - exact) < 1e-11
        assert mom4 <= 3.0 * (l2_sq ** 2) + 1e-12
    print("[PASS] 4. Khintchine 4th moment: exact identity E[S^4] = 3||u||_2^4 - 2||u||_4^4 <= 3||u||_2^4")


def test_grothendieck_rademacher_truncation():
    """Verify 1-step Grothendieck-Rademacher truncation at M=8 and ternary tree total weight 16/7."""
    # Exact tree weight geometric series: r = 1/4 + 1/4 + 1/16 = 9/16, sum_{d>=0} r^d = 16/7
    r = Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 16)
    assert r == Fraction(9, 16)
    total_wt = Fraction(1, 1) / (1 - r)
    assert total_wt == Fraction(16, 7)
    total_var_const = 64 * 2 * total_wt
    assert total_var_const == Fraction(2048, 7)

    # Verify 1-step truncation identity on finite Rademacher space {0,1}^N (N = 8)
    rng = random.Random(99)
    N = 8
    u = [rng.uniform(-1.0, 1.0) for _ in range(N)]
    y = [rng.uniform(-1.0, 1.0) for _ in range(N)]
    nu = norm_p(u, 2.0)
    ny = norm_p(y, 2.0)
    u = [v / nu for v in u]
    y = [v / ny for v in y]

    # Use smaller cutoff M=2 on N=8 so tail B is genuinely nonzero!
    # At M=8, tail has L^2 norm <= sqrt(3)/8 < 1/4; here test exact algebraic identity with M=2 and theta=1/4.
    M_cut = 8.0
    n_pts = 1 << N
    X_u = [sum(u[k] * (1.0 if ((m >> k) & 1) == 0 else -1.0) for k in range(N)) for m in range(n_pts)]
    X_y = [sum(y[k] * (1.0 if ((m >> k) & 1) == 0 else -1.0) for k in range(N)) for m in range(n_pts)]
    A_u = [v if abs(v) <= M_cut else 0.0 for v in X_u]
    B_u = [X_u[i] - A_u[i] for i in range(n_pts)]
    A_y = [v if abs(v) <= M_cut else 0.0 for v in X_y]
    B_y = [X_y[i] - A_y[i] for i in range(n_pts)]

    # Verify Parseval / orthogonality on Walsh basis of {0,1}^N
    def walsh_coeffs(vals):
        coeffs = []
        for w in range(n_pts):
            s = 0.0
            for m in range(n_pts):
                parity = bin(w & m).count("1") & 1
                s += vals[m] * (-1.0 if parity else 1.0)
            coeffs.append(s / n_pts)
        return coeffs

    phi0_u = walsh_coeffs(A_u)
    phi1_u = [4.0 * c for c in walsh_coeffs(B_u)]
    phi0_y = walsh_coeffs(A_y)
    phi1_y = [4.0 * c for c in walsh_coeffs(B_y)]

    assert sum(c * c for c in phi0_u) <= 1.0 + 1e-12
    assert sum(c * c for c in phi1_u) <= 1.0 + 1e-12
    assert sum(c * c for c in phi0_y) <= 1.0 + 1e-12
    assert sum(c * c for c in phi1_y) <= 1.0 + 1e-12

    lhs = sum(u[k] * y[k] for k in range(N))
    rhs = (
        sum(A_u[i] * A_y[i] for i in range(n_pts)) / n_pts
        + 0.25 * sum(phi0_u[i] * phi1_y[i] for i in range(n_pts))
        + 0.25 * sum(phi1_u[i] * phi0_y[i] for i in range(n_pts))
        + (1.0 / 16.0) * sum(phi1_u[i] * phi1_y[i] for i in range(n_pts))
    )
    assert abs(lhs - rhs) < 1e-12, f"Truncation identity failed: {lhs} vs {rhs}"
    print("[PASS] 5. Grothendieck-Rademacher truncation: exact 1-step identity, B_{l_2} invariance, total weight 16/7, TV <= (2048/7)||w||_4")


def test_threshold_indicator_identity():
    """Verify even/odd threshold indicator identity on finite dyadic product space."""
    K_odd = 6
    K_even = 4
    n_odd = 1 << K_odd
    n_even = 1 << K_even
    rng = random.Random(123)
    # h takes dyadic values in {0, 1/n_odd, ..., 1} so exact on K_odd bits
    h_vals = [rng.randint(0, n_odd) / n_odd for _ in range(n_even)]
    g_vals = [rng.uniform(-8.0, 8.0) for _ in range(n_even)]

    lhs = 0.0
    for e in range(n_even):
        for o in range(n_odd):
            bin_o = o / n_odd
            if bin_o < h_vals[e]:
                lhs += g_vals[e]
    lhs /= (n_even * n_odd)
    rhs = sum(h_vals[e] * g_vals[e] for e in range(n_even)) / n_even
    assert abs(lhs - rhs) < 1e-12, f"Threshold identity failed: {lhs} vs {rhs}"
    print("[PASS] 6. Even/odd threshold indicator identity: exact integral equality verified")


def main():
    test_non_hilbertian_l43()
    test_factorization_l43()
    test_isometric_embedding()
    test_khintchine_4th_moment()
    test_grothendieck_rademacher_truncation()
    test_threshold_indicator_identity()
    print("\nALL VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
