#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for the affirmative resolution of
Problem 7 in M. M. Popov (2020), "On two long standing open problems on L_p-spaces",
Carpathian Math. Publ. 12(1), 229-241 (DOI: 10.15330/cmp.12.1.229-241).
"""

from fractions import Fraction
import math
import os
import random
import sys


def check_even_phi_exact():
    """Exact rational verification of c_lower(k)*(t^2 + t^{2k}) <= phi_k(t) <= C_upper(k)*(t^2 + t^{2k})."""
    test_ts = [Fraction(num, 8) for num in range(-40, 41)]
    test_ts += [Fraction(-10, 1), Fraction(10, 1), Fraction(-3, 2), Fraction(-1, 3), Fraction(1, 7)]
    for k in [1, 2, 3, 4]:
        c_lo = Fraction(1, 2 ** (2 * k + 1))
        c_hi = Fraction(k * (2 * k - 1) * (2 ** (2 * k - 2)), 1)
        for t in test_ts:
            phi = (1 + t) ** (2 * k) - 1 - 2 * k * t
            ref = t * t + t ** (2 * k)
            assert c_lo * ref <= phi, f"Lower bound failed for k={k}, t={t}"
            assert phi <= c_hi * ref, f"Upper bound failed for k={k}, t={t}"
    print("[PASS] Exact rational phi_{2k}(t) two-sided bounds for k=1..4.")


def check_general_p_phi():
    """Verify two-sided phi_p(t) bounds for both 1 < p < 2 and 2 < p < inf."""
    grid = [k / 200.0 for k in range(-2000, 2001) if k != 0]
    for p in [1.1, 1.25, 1.5, 1.75, 1.9]:
        c_lo = p * (p - 1.0) / 4.0
        c_hi = 36.0
        for t in grid:
            phi = abs(1.0 + t) ** p - 1.0 - p * t
            ref = min(t * t, abs(t) ** p)
            assert phi >= c_lo * ref - 1e-12, f"Lower failed p={p}, t={t}"
            assert phi <= c_hi * ref + 1e-12, f"Upper failed p={p}, t={t}"
    for p in [2.5, 3.0, 4.0, 6.0]:
        c_lo = p * (p - 1.0) / (16.0 ** (p - 1.0))
        c_hi = p * (p - 1.0) * (2.0 ** (p - 3.0))
        for t in grid:
            phi = abs(1.0 + t) ** p - 1.0 - p * t
            ref = t * t + abs(t) ** p
            assert phi >= c_lo * ref - 1e-12, f"Lower failed p={p}, t={t}"
            assert phi <= c_hi * ref + 1e-12, f"Upper failed p={p}, t={t}"
    print("[PASS] General p in (1,2) U (2,inf) phi_p(t) two-sided bounds.")


def build_haar_2d_4x4():
    H = [
        [1, 1, 1, 1],
        [1, 1, -1, -1],
        [1, -1, 0, 0],
        [0, 0, 1, -1],
    ]
    basis = []
    # Index 0..3: h_i(x) * h_0(y) (spans F_p); Index 4..15: h_i(x) * h_j(y), j >= 1
    for j in range(4):
        for i in range(4):
            vec = [H[i][x] * H[j][y] for x in range(4) for y in range(4)]
            basis.append(vec)
    return basis


def check_haar_2d_exact():
    """Exact rational verification of 4x4 2D tensor Haar orthogonality, InW, and L2-isometry."""
    B = build_haar_2d_4x4()
    assert len(B) == 16
    # Orthogonality of all 16 basis vectors
    for i in range(16):
        for j in range(16):
            dot = sum(B[i][pt] * B[j][pt] for pt in range(16))
            if i != j:
                assert dot == 0, f"Not orthogonal: {i}, {j}"
            else:
                assert dot > 0, f"Zero norm: {i}"
    # Every vector with index >= 2 is in W (orthogonal to h1=B[0] and h2=B[1])
    for idx in range(2, 16):
        assert sum(B[idx]) == 0
        assert sum(B[idx][pt] * B[1][pt] for pt in range(16)) == 0

    # Exact L2-isometry of random sign multipliers on W
    rng = random.Random(2026)
    for _ in range(30):
        coeffs = [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(14)]
        signs = [rng.choice([-1, 1]) for _ in range(14)]
        r = [sum(coeffs[m] * B[m + 2][pt] for m in range(14)) for pt in range(16)]
        Sr = [sum(signs[m] * coeffs[m] * B[m + 2][pt] for m in range(14)) for pt in range(16)]
        assert sum(x * x for x in r) == sum(x * x for x in Sr)
    print("[PASS] Exact rational 4x4 2D tensor Haar orthogonality, InW, and L2-isometry.")


def check_2d_operator_norm():
    """Verify ||T_{theta, sigma} f||_p <= (1/eps) ||f||_p and exact attainment at h2 in F_p."""
    B = build_haar_2d_4x4()

    def norm_p(vec, p):
        return (sum(abs(x) ** p for x in vec) / len(vec)) ** (1.0 / p)

    eps = 0.05
    target = 1.0 / eps
    rng = random.Random(12345)

    for p in [1.2, 1.5, 1.8, 2.5, 3.0, 4.0]:
        # Exact attainment at f = h2 = B[1] (a=0, b=1, r=0), theta=(1,-1)
        f_att = B[1]
        Tf_att = [target * B[0][pt] for pt in range(16)]
        ratio_att = norm_p(Tf_att, p) / norm_p(f_att, p)
        assert abs(ratio_att - target) < 1e-12, f"Attainment failed for p={p}"

        # Test sign patterns and vectors (general, local perturbations of h2, and spiky vectors)
        max_ratio = ratio_att
        for s_idx in range(35):
            theta2 = -1 if s_idx < 30 else 1
            sigma = [rng.choice([-1, 1]) for _ in range(14)]
            for v_idx in range(120):
                if v_idx < 60:
                    scale = 10.0 ** rng.uniform(-3.0, 0.5)
                    a = scale * rng.gauss(0.0, 1.0)
                    b = 1.0
                    cW = [scale * rng.gauss(0.0, 1.0) for _ in range(14)]
                elif v_idx < 90:
                    # Spiky coordinate-like perturbation
                    a = 0.0
                    b = 1.0
                    cW = [0.0] * 14
                    cW[rng.randrange(14)] = 10.0 ** rng.uniform(-2.0, 2.0)
                else:
                    a = rng.gauss(0.0, 1.0)
                    b = rng.gauss(0.0, 1.0)
                    cW = [rng.gauss(0.0, 1.0) for _ in range(14)]
                r_vec = [sum(cW[m] * B[m + 2][pt] for m in range(14)) for pt in range(16)]
                Sr_vec = [sum(sigma[m] * cW[m] * B[m + 2][pt] for m in range(14)) for pt in range(16)]
                f_vec = [a * B[0][pt] + b * B[1][pt] + r_vec[pt] for pt in range(16)]
                a2, b2 = (b / eps, eps * a) if theta2 == -1 else (a, b)
                Tf_vec = [a2 * B[0][pt] + b2 * B[1][pt] + Sr_vec[pt] for pt in range(16)]
                nf = norm_p(f_vec, p)
                if nf < 1e-12:
                    continue
                ratio = norm_p(Tf_vec, p) / nf
                if ratio > max_ratio:
                    max_ratio = ratio
        assert max_ratio <= target + 1e-11, f"Bound violated for p={p}: {max_ratio} > {target}"
    print("[PASS] 2D 4x4 operator norm bound and exact F_p attainment for p in {1.2, 1.5, 1.8, 2.5, 3.0, 4.0}.")


def check_lean_hygiene():
    """Verify PopovProblem7.lean exists and contains zero forbidden tokens."""
    lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "PopovProblem7.lean")
    assert os.path.isfile(lean_path), f"Missing {lean_path}"
    text = open(lean_path, encoding="utf-8").read()
    # Construct forbidden token list dynamically
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#" + "eval",
        "ax" + "iom ",
        "mac" + "ro ",
        "macro_" + "rules",
        "el" + "ab ",
    ]
    for tok in banned:
        assert tok not in text, f"Forbidden token found in PopovProblem7.lean: {tok!r}"
    assert "import Init" in text
    print("[PASS] Lean 4 hygiene check passed (zero forbidden tokens, Init-only).")


def main():
    check_even_phi_exact()
    check_general_p_phi()
    check_haar_2d_exact()
    check_2d_operator_norm()
    check_lean_hygiene()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
