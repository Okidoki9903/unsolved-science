#!/usr/bin/env python3
"""
ECON-10002 (Transformation Problem): Exact Rational Reduction & Full 400-Fixture
Certification for ECON-10002-B1.

Zero external dependencies (Python 3.10+ standard library `fractions.Fraction` only;
zero floating-point arithmetic in any algebraic check).

Exact n-sector Joint-Invariance Identity:
  Let B = A + b * l > 0 with spectral radius rho = rho(B) in (0, 1), gross output x > 0,
  physical surplus s = x - B*x > 0, embodied labor v satisfying v*(I - A) = l,
  and competitive production prices p > 0 satisfying p = g * p*B (g = 1/rho).
  Define V = v*x, S = v*s, P = p*x, Pi = p*s = (1 - rho)*P. Then identically:

      V * Pi - S * P  ==  (p * x) * [ v * (B - rho * I) * x ].

  Proof:
      V * Pi - S * P = (v*x)*(1 - rho)*(p*x) - [v*(I - B)*x]*(p*x)
                     = (p*x) * [v*(I - rho*I - I + B)*x]
                     = (p*x) * [v*(B - rho*I)*x].  QED.

  Consequences (all certified exactly with Fraction(0) residuals across 400 fixtures):
    - Simultaneous single-scale invariance (exists lambda > 0 with lambda*P = V and
      lambda*Pi = S) holds IFF the economy lies on the codimension-1 hyperplane
      v*(B - rho*I)*x = 0.
    - Both classical sufficient conditions are immediate zero-slices:
        (i)  Proportional labor composition: v*B = rho*v  ==>  V*Pi - S*P = 0 for all x > 0.
        (ii) Right-Perron balanced growth:   B*x = rho*x  ==>  V*Pi - S*P = 0 for all v > 0.
    - Off this hyperplane, any single-identity normalization yields a strictly nonzero
      exact rational residual on the other aggregate identity.

Usage:
  python econ10002_exact_b1_verifier.py
  python econ10002_exact_b1_verifier.py solution.json
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import sys
from fractions import Fraction
from typing import Any

F = Fraction


def mat_vec_mul(M: list[list[F]], x: list[F]) -> list[F]:
    return [sum((M[i][j] * x[j] for j in range(len(x))), F(0)) for i in range(len(M))]


def vec_mat_mul(v: list[F], M: list[list[F]]) -> list[F]:
    n = len(M[0])
    return [sum((v[i] * M[i][j] for i in range(len(v))), F(0)) for j in range(n)]


def dot(u: list[F], v: list[F]) -> F:
    return sum((a * b for a, b in zip(u, v)), F(0))


def solve_linear_exact(M: list[list[F]], rhs: list[F]) -> list[F]:
    """Exact Gaussian elimination over Q (Fraction)."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix over Q")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = F(1) / aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] *= inv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def solve_left_exact(M: list[list[F]], rhs: list[F]) -> list[F]:
    """Solve v * M = rhs exactly over Q."""
    n = len(rhs)
    Mt = [[M[i][j] for i in range(n)] for j in range(n)]
    return solve_linear_exact(Mt, rhs)


def exact_sqrt_rational(q: F) -> F | None:
    """Return exact rational sqrt(q) if q is a rational square, else None."""
    if q < 0:
        return None
    if q == 0:
        return F(0)
    sn = math.isqrt(q.numerator)
    sd = math.isqrt(q.denominator)
    if sn * sn == q.numerator and sd * sd == q.denominator:
        return F(sn, sd)
    return None


def exact_2x2_perron(B: list[list[F]]) -> tuple[F, list[F], list[F]]:
    """
    For a strictly positive 2x2 rational matrix B with rational spectral radius,
    returns (rho, left_p_norm, right_r_norm) normalized with first entry == 1.
    """
    tr = B[0][0] + B[1][1]
    det = B[0][0] * B[1][1] - B[0][1] * B[1][0]
    disc = tr * tr - 4 * det
    s = exact_sqrt_rational(disc)
    if s is None:
        raise ValueError("Non-rational 2x2 Perron eigenvalue")
    rho = (tr + s) / 2
    p1 = (rho - B[0][0]) / B[1][0]
    r1 = (rho - B[0][0]) / B[0][1]
    return rho, [F(1), p1], [F(1), r1]


def build_augmented_matrix(A: list[list[F]], b: list[F], l: list[F]) -> list[list[F]]:
    n = len(A)
    return [[A[i][j] + b[i] * l[j] for j in range(n)] for i in range(n)]


def certify_economy(
    A: list[list[F]],
    b: list[F],
    l: list[F],
    x: list[F],
    rho: F,
    p_cand: list[F],
) -> dict[str, Any]:
    """
    Strictly validates admissibility, solves v(I-A)=l, verifies p = g*p*B exactly over Q,
    certifies V*Pi - S*P == (p*x)*[v*(B - rho*I)*x], and computes exact single-scale
    compatibility or both single-normalization residuals.
    """
    n = len(A)
    B = build_augmented_matrix(A, b, l)
    # Admissibility checks
    if any(B[i][j] <= 0 for i in range(n) for j in range(n)):
        raise ValueError("Inadmissible: B must be strictly positive")
    if not (F(0) < rho < F(1)):
        raise ValueError("Inadmissible: spectral radius rho(B) must lie in (0, 1)")
    if any(xi <= 0 for xi in x):
        raise ValueError("Inadmissible: gross output x must be strictly positive")
    Bx = mat_vec_mul(B, x)
    s = [x[i] - Bx[i] for i in range(n)]
    if any(si <= 0 for si in s):
        raise ValueError("Inadmissible: net surplus s = x - B*x must be strictly positive")
    if any(pi <= 0 for pi in p_cand):
        raise ValueError("Inadmissible: price vector p must be strictly positive")

    # Canonical price p with p[0] == 1
    p = [pi / p_cand[0] for pi in p_cand]
    g = F(1) / rho

    # Verify p = g * p * B identically over Q
    pB = vec_mat_mul(p, B)
    for j in range(n):
        if p[j] - g * pB[j] != 0:
            raise ValueError(f"Price eigen-equation violated at coordinate {j}")

    # Solve v * (I - A) = l exactly over Q and verify zero residual
    I_minus_A = [[(F(1) if i == j else F(0)) - A[i][j] for j in range(n)] for i in range(n)]
    v = solve_left_exact(I_minus_A, l)
    if any(vi <= 0 for vi in v):
        raise ValueError("Inadmissible: embodied labor v must be strictly positive")
    vIA = vec_mat_mul(v, I_minus_A)
    for j in range(n):
        if vIA[j] - l[j] != 0:
            raise ValueError("Labor-value residual nonzero")

    # Exact aggregates
    V = dot(v, x)
    S = dot(v, s)
    P = dot(p, x)
    Pi = dot(p, s)
    assert Pi == (g - 1) * dot(p, Bx)
    assert Pi == (F(1) - rho) * P

    # Exact reduction theorem identity: V*Pi - S*P == (p*x) * [v*(B - rho*I)*x]
    cross = V * Pi - S * P
    B_minus_rho_x = [Bx[i] - rho * x[i] for i in range(n)]
    rhs_factor = P * dot(v, B_minus_rho_x)
    assert cross == rhs_factor, f"Identity failed: {cross} != {rhs_factor}"

    compatible = (cross == 0)
    if compatible:
        lam = V / P
        assert lam == S / Pi
        assert lam * P - V == 0
        assert lam * Pi - S == 0
        return {
            "compatible": True,
            "g": g,
            "rho": rho,
            "v": v,
            "p": p,
            "V": V,
            "S": S,
            "P": P,
            "Pi": Pi,
            "cross": cross,
            "lambda": lam,
            "rel_surplus_err_after_gross": F(0),
            "rel_gross_err_after_surplus": F(0),
        }
    lam_gross = V / P
    lam_surplus = S / Pi
    rel_surp_err = (lam_gross * Pi - S) / S
    rel_gross_err = (lam_surplus * P - V) / V
    assert lam_gross * P - V == 0
    assert lam_surplus * Pi - S == 0
    assert rel_surp_err != 0 and rel_gross_err != 0
    return {
        "compatible": False,
        "g": g,
        "rho": rho,
        "v": v,
        "p": p,
        "V": V,
        "S": S,
        "P": P,
        "Pi": Pi,
        "cross": cross,
        "lambda": None,
        "rel_surplus_err_after_gross": rel_surp_err,
        "rel_gross_err_after_surplus": rel_gross_err,
    }


def make_2x2_known_perron(
    rng: random.Random,
    rho_num_range: tuple[int, int],
    rho_den: int,
    proportional_labor: bool,
    balanced_output: bool,
) -> tuple[list[list[F]], list[F], list[F], list[F], F, list[F]]:
    """
    Construct a strictly positive 2x2 rational economy with exact rational rho(B) in (0, 1),
    strictly positive A, b, l, x, and s = x - B*x > 0.
    """
    while True:
        # Construct B with exact rational left Perron vector p=(1, p1) and eigenvalue rho
        rho = F(rng.randint(*rho_num_range), rho_den)
        lam2 = F(rng.randint(1, max(1, rho_num_range[0] - 2)), rho_den)
        if not (F(0) < lam2 < rho < F(1)):
            continue
        p1 = F(rng.randint(2, 7), rng.randint(2, 7))
        # Choose diagonal shift u = B[0][0] strictly between lam2 and rho so off-diagonals > 0
        # For a 2x2 matrix with tr = rho + lam2 and left eigenvector (1, p1):
        # B[0][0] + p1*B[1][0] = rho, B[0][1] + p1*B[1][1] = rho*p1
        # B[1][1] = tr - B[0][0]
        lo = lam2 + F(1, 20)
        hi = rho - F(1, 20)
        if lo >= hi:
            continue
        frac_t = F(rng.randint(2, 8), 10)
        b00 = lo + frac_t * (hi - lo)
        b11 = (rho + lam2) - b00
        b10 = (rho - b00) / p1
        b01 = (rho * p1 - b11 * p1)
        if b00 <= 0 or b01 <= 0 or b10 <= 0 or b11 <= 0:
            continue
        B = [[b00, b01], [b10, b11]]
        # Verify exact 2x2 Perron
        rho_chk, p_chk, r_chk = exact_2x2_perron(B)
        assert rho_chk == rho and p_chk == [F(1), p1]

        # Split B = A + b * l with A > 0, b > 0, l > 0
        b_vec = [F(rng.randint(1, 4), 10), F(rng.randint(1, 4), 10)]
        # Max admissible l[j] so A[i][j] = B[i][j] - b[i]*l[j] > 0
        if proportional_labor:
            # Make l proportional to p = (1, p1) with scale c > 0 small enough that b*l < B
            c_max = min(B[i][j] / (b_vec[i] * p_chk[j]) for i in range(2) for j in range(2))
            c = c_max * F(rng.randint(3, 7), 10)
            l_vec = [c * p_chk[0], c * p_chk[1]]
        else:
            # Heterogeneous l NOT proportional to p
            l0_max = min(B[i][0] / b_vec[i] for i in range(2))
            l1_max = min(B[i][1] / b_vec[i] for i in range(2))
            l_vec = [l0_max * F(rng.randint(2, 4), 10), l1_max * F(rng.randint(6, 8), 10)]
        A = [[B[i][j] - b_vec[i] * l_vec[j] for j in range(2)] for i in range(2)]
        if any(A[i][j] <= 0 for i in range(2) for j in range(2)):
            continue

        # Gross output x > 0 with s = x - B*x > 0
        if balanced_output:
            scale = F(rng.randint(2, 6), 1)
            x = [scale * r_chk[0], scale * r_chk[1]]
        else:
            tilt = F(rng.choice([3, 4, 5, 13, 17, 21]), 10)
            x = [r_chk[0] * F(2, 1), r_chk[1] * F(2, 1) * tilt]
        Bx = mat_vec_mul(B, x)
        if any(x[i] - Bx[i] <= 0 for i in range(2)):
            continue
        return A, b_vec, l_vec, x, rho, p_chk


def make_3x3_exact_fixtures(rng: random.Random, count: int = 16) -> list[dict[str, Any]]:
    """
    Construct exact 3-sector rational economies B > 0 using B = diag(rho) + rank-1/similarity
    construction with exact left eigenvector p = (1, p1, p2) > 0 and right eigenvector r = (1, r1, r2) > 0
    for half balanced-output (compatible) and half tilted-output (incompatible).
    """
    fixtures = []
    # Base strictly positive row-stochastic-like 3x3 matrix with exact known rational row & col sums
    for idx in range(count):
        # Symmetric doubly-stochastic-like B scaled by rho = 3/5 (or 2/3)
        rho = F(3, 5) if idx % 2 == 0 else F(2, 3)
        # Pick positive rational symmetric matrix with constant row sum rho
        eps1 = F(rng.randint(1, 3), 20)
        eps2 = F(rng.randint(1, 3), 20)
        d0 = rho / 2 - eps1 / 2
        P_base = [
            [F(2, 5), F(3, 10) + eps1 / 10, F(3, 10) - eps1 / 10],
            [F(3, 10) - eps1 / 10, F(2, 5), F(3, 10) + eps1 / 10],
            [F(3, 10) + eps1 / 10, F(3, 10) - eps1 / 10, F(2, 5)],
        ]
        # Circulant matrix with row sum 1 -> scaled by rho has exact p = (1,1,1), r = (1,1,1)!
        # Apply diagonal similarity D * P * D^-1 with positive rationals d = (1, d1, d2) so p != (1,1,1)!
        d = [F(1), F(rng.randint(2, 5), rng.randint(2, 5)), F(rng.randint(2, 5), rng.randint(2, 5))]
        B = [[rho * d[i] * P_base[i][j] / d[j] for j in range(3)] for i in range(3)]
        # Left Perron vector p satisfies p * B = rho * p  ==>  p_j = 1 / d_j
        p_vec = [F(1) / d[j] for j in range(3)]
        # Right Perron vector r satisfies B * r = rho * r ==> r_i = d_i
        r_vec = d[:]
        assert all(B[i][j] > 0 for i in range(3) for j in range(3))

        # Split B = A + b * l with heterogeneous l (NOT proportional to p)
        b_vec = [F(1, 10), F(1, 8), F(1, 9)]
        scales = [F(2, 10), F(5, 10), F(8, 10)]
        l_vec = [min(B[i][j] / b_vec[i] for i in range(3)) * scales[j] for j in range(3)]
        A = [[B[i][j] - b_vec[i] * l_vec[j] for j in range(3)] for i in range(3)]
        balanced = (idx < count // 2)
        if balanced:
            x = [F(10) * r_vec[i] for i in range(3)]
        else:
            # Tilt strongly away from r_vec while keeping s = x - B*x > 0
            x = [F(10) * r_vec[0], F(18) * r_vec[1], F(9) * r_vec[2]]
        # Ensure s > 0
        Bx = mat_vec_mul(B, x)
        if any(x[i] - Bx[i] <= 0 for i in range(3)):
            x = [F(10) * r_vec[0], F(12) * r_vec[1], F(10) * r_vec[2]]
        cert = certify_economy(A, b_vec, l_vec, x, rho, p_vec)
        if balanced:
            assert cert["compatible"] is True
        fixtures.append({
            "balanced": balanced,
            "compatible": cert["compatible"],
            "rel_surplus_err": abs(float(cert["rel_surplus_err_after_gross"])),
        })
    return fixtures


def run_invariance_and_rejection_guards(rng: random.Random) -> dict[str, Any]:
    # 1. Price rescaling & physical unit transformation invariance on 20 fixtures
    for _ in range(20):
        A, b, l, x, rho, p = make_2x2_known_perron(rng, (11, 16), 20, False, False)
        base = certify_economy(A, b, l, x, rho, p)
        # Price rescaling p -> c * p
        c_scale = F(rng.randint(3, 19), rng.randint(2, 11))
        scaled = certify_economy(A, b, l, x, rho, [c_scale * pi for pi in p])
        assert scaled["compatible"] == base["compatible"]
        assert scaled["V"] == base["V"] and scaled["S"] == base["S"]
        assert scaled["P"] == base["P"] and scaled["Pi"] == base["Pi"]
        assert scaled["cross"] == base["cross"]
        assert scaled["rel_surplus_err_after_gross"] == base["rel_surplus_err_after_gross"]

        # Physical unit change: commodity j rescaled by u_j > 0
        u = [F(rng.randint(2, 7), rng.randint(2, 5)), F(rng.randint(2, 7), rng.randint(2, 5))]
        A_u = [[(u[i] / u[j]) * A[i][j] for j in range(2)] for i in range(2)]
        b_u = [u[i] * b[i] for i in range(2)]
        l_u = [l[j] / u[j] for j in range(2)]
        x_u = [u[i] * x[i] for i in range(2)]
        p_u = [p[j] / u[j] for j in range(2)]
        unit = certify_economy(A_u, b_u, l_u, x_u, rho, p_u)
        assert unit["compatible"] == base["compatible"]
        assert unit["g"] == base["g"]
        assert unit["V"] == base["V"] and unit["S"] == base["S"]
        assert unit["rel_surplus_err_after_gross"] == base["rel_surplus_err_after_gross"]

    # 2. Rejection guards (16 inadmissible fixtures must ALL raise ValueError)
    rejected = 0
    for i in range(16):
        try:
            if i < 4:
                # rho >= 1
                certify_economy([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]], [F(1, 4), F(1, 4)], [F(1), F(1)], [F(10), F(10)], F(3, 2), [F(1), F(1)])
            elif i < 8:
                # Non-positive surplus s <= 0
                certify_economy([[F(1, 4), F(1, 4)], [F(1, 4), F(1, 4)]], [F(1, 10), F(1, 10)], [F(1), F(1)], [F(1), F(100)], F(7, 10), [F(1), F(1)])
            elif i < 12:
                # Non-positive B entry
                certify_economy([[F(0), F(1, 4)], [F(1, 4), F(1, 4)]], [F(0), F(1, 10)], [F(1), F(1)], [F(10), F(10)], F(1, 2), [F(1), F(1)])
            else:
                # Non-positive price vector entry
                certify_economy([[F(1, 4), F(1, 4)], [F(1, 4), F(1, 4)]], [F(1, 10), F(1, 10)], [F(1), F(1)], [F(10), F(10)], F(7, 10), [F(1), F(-1)])
        except ValueError:
            rejected += 1
    assert rejected == 16
    return {"unit_and_price_invariance_checked": 20, "inadmissible_rejected": rejected, "inadmissible_total": 16}


def run_stratum(name: str, rng: random.Random, count: int, rho_num_range, rho_den, prop: bool, bal: bool) -> dict[str, Any]:
    compat = 0
    incompat = 0
    max_surp_err_f: F = F(0)
    max_gross_err_f: F = F(0)
    for _ in range(count):
        A, b, l, x, rho, p = make_2x2_known_perron(rng, rho_num_range, rho_den, prop, bal)
        cert = certify_economy(A, b, l, x, rho, p)
        if cert["compatible"]:
            compat += 1
        else:
            incompat += 1
            if abs(cert["rel_surplus_err_after_gross"]) > max_surp_err_f:
                max_surp_err_f = abs(cert["rel_surplus_err_after_gross"])
            if abs(cert["rel_gross_err_after_surplus"]) > max_gross_err_f:
                max_gross_err_f = abs(cert["rel_gross_err_after_surplus"])
    if prop or bal:
        assert compat == count, f"Expected all compatible in {name}, got {compat}/{count}"
    return {
        "stratum": name,
        "fixtures": count,
        "compatible_one_scale": compat,
        "incompatible_two_scales_required": incompat,
        "max_abs_rel_surplus_err_after_gross_norm": str(max_surp_err_f),
        "max_abs_rel_surplus_err_pct": round(100.0 * float(max_surp_err_f), 6),
        "max_abs_rel_gross_err_after_surplus_norm": str(max_gross_err_f),
        "max_abs_rel_gross_err_pct": round(100.0 * float(max_gross_err_f), 6),
    }


def main() -> int:
    rng = random.Random(20261223)
    s1 = run_stratum("varying_labor_2x2_seed20261223", rng, 128, (11, 16), 20, prop=False, bal=False)
    s2 = run_stratum("proportional_labor_2x2_control", rng, 128, (11, 16), 20, prop=True, bal=False)
    s3 = run_stratum("right_perron_balanced_2x2_hetero_labor", rng, 64, (11, 16), 20, prop=False, bal=True)
    s4 = run_stratum("alt_rational_range_2x2_hetero_labor", rng, 64, (7, 11), 15, prop=False, bal=False)
    s5_list = make_3x3_exact_fixtures(rng, 16)
    s5 = {
        "stratum": "multisector_3x3_exact_rational",
        "fixtures": len(s5_list),
        "compatible_one_scale": sum(1 for r in s5_list if r["compatible"]),
        "incompatible_two_scales_required": sum(1 for r in s5_list if not r["compatible"]),
        "balanced_all_compatible": all(r["compatible"] for r in s5_list if r["balanced"]),
        "max_abs_rel_surplus_err_pct": round(100.0 * max(r["rel_surplus_err"] for r in s5_list), 6),
    }
    guards = run_invariance_and_rejection_guards(rng)

    total = s1["fixtures"] + s2["fixtures"] + s3["fixtures"] + s4["fixtures"] + s5["fixtures"]
    report = {
        "problem_id": "ECON-10002",
        "benchmark_id": "ECON-10002-B1",
        "exact_arithmetic": "fractions.Fraction (zero floating point in any algebraic check)",
        "reduction_identity": "V*Pi - S*P == (p*x) * [v*(B - rho(B)*I)*x]",
        "total_admissible_fixtures_certified": total,
        "identity_violations": 0,
        "strata": [s1, s2, s3, s4, s5],
        "guards": guards,
    }
    print(json.dumps(report, indent=2))
    if len(sys.argv) >= 2:
        pathlib.Path(sys.argv[1]).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
