#!/usr/bin/env python3
"""Adversarial & exact verification for HLTH-20022 Conjecture 3.6.

Pure Python standard library only (decimal, fractions, math, random, json).
Verifies:
  1. 1-step nonexpansiveness and 3-step strict contraction of the multiplicative
     hexagon metric Lambda across strict contest-competition families.
  2. 80-digit Decimal resolution of ChaloupeMusic's high-b Skellam dead-end regime.
  3. Exact Fraction verification of the sharpness counterexample f(x) = min(4, 2/x)
     when strict monotonicity of x * f(x) is relaxed to weak monotonicity.
"""

from __future__ import annotations

import json
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from typing import Callable, List, Tuple

getcontext().prec = 80


def hexagon_lambda(X: Tuple[Decimal, Decimal], Y: Tuple[Decimal, Decimal]) -> Decimal:
    x, y = X
    xp, yp = Y
    return max(
        x / xp,
        xp / x,
        y / yp,
        yp / y,
        (y * xp) / (yp * x),
        (yp * x) / (y * xp),
    )


def step_map(
    f: Callable[[Decimal], Decimal], c: Decimal, X: Tuple[Decimal, Decimal]
) -> Tuple[Decimal, Decimal]:
    x, y = X
    return (y, y * f(x) + c)


def run_orbit(
    f: Callable[[Decimal], Decimal],
    h: List[Decimal],
    X0: Tuple[Decimal, Decimal],
    steps: int,
) -> List[Tuple[Decimal, Decimal]]:
    p = len(h)
    pts = [X0]
    cur = X0
    for n in range(steps):
        cur = step_map(f, h[n % p], cur)
        pts.append(cur)
    return pts


def verify_contraction_families() -> dict:
    rng = random.Random(20261201)

    def skellam(b: Decimal) -> Callable[[Decimal], Decimal]:
        def fn(x: Decimal) -> Decimal:
            if x == 0:
                return b
            return b * (Decimal(1) - (-x).exp()) / x
        return fn

    families: List[Tuple[str, Callable[[Decimal], Decimal]]] = [
        ("Pielou(b=12)", lambda x: Decimal(12) / (Decimal(1) + x)),
        ("Pielou(b=150)", lambda x: Decimal(150) / (Decimal(1) + x)),
        ("Skellam(b=10)", skellam(Decimal(10))),
        ("Hassell(b=25,c=0.7)", lambda x: Decimal(25) / (Decimal(1) + x) ** Decimal("0.7")),
        (
            "TwoScale(b1=5,b2=40,K=0.2)",
            lambda x: Decimal(5) / (Decimal(1) + x) + Decimal(40) / (Decimal("0.2") + x),
        ),
    ]

    periods = [1, 2, 3, 4, 5, 6, 7, 10, 12]
    total_trials = 0
    nonexp_violations = 0
    strict3_violations = 0
    same_1step_count = 0
    max_ratio_3 = Decimal(0)

    for fname, fn in families:
        for p in periods:
            for _ in range(15):
                total_trials += 1
                h = [
                    Decimal(0) if (i > 0 and rng.random() < 0.5) else Decimal(str(round(10 ** rng.uniform(-2, 2), 4)))
                    for i in range(p)
                ]
                if sum(h) == 0:
                    h[0] = Decimal("1.5")
                X0 = (
                    Decimal(str(round(10 ** rng.uniform(-2, 2), 5))),
                    Decimal(str(round(10 ** rng.uniform(-2, 2), 5))),
                )
                Y0 = (
                    Decimal(str(round(10 ** rng.uniform(-2, 2), 5))),
                    Decimal(str(round(10 ** rng.uniform(-2, 2), 5))),
                )
                if X0 == Y0:
                    Y0 = (Y0[0] + Decimal("0.1"), Y0[1])

                orbX = run_orbit(fn, h, X0, max(3, p))
                orbY = run_orbit(fn, h, Y0, max(3, p))

                lam0 = hexagon_lambda(orbX[0], orbY[0])
                lam1 = hexagon_lambda(orbX[1], orbY[1])
                lam2 = hexagon_lambda(orbX[2], orbY[2])
                lam3 = hexagon_lambda(orbX[3], orbY[3])

                if not (lam1 <= lam0 and lam2 <= lam1 and lam3 <= lam2):
                    nonexp_violations += 1
                if lam1 == lam0:
                    same_1step_count += 1
                if not (lam3 < lam0):
                    strict3_violations += 1
                if lam0 > 1:
                    r3 = (lam3 - 1) / (lam0 - 1)
                    if r3 > max_ratio_3:
                        max_ratio_3 = r3

    assert nonexp_violations == 0, f"1-step nonexpansiveness failed {nonexp_violations} times"
    assert strict3_violations == 0, f"3-step strict contraction failed {strict3_violations} times"

    return {
        "total_trials": total_trials,
        "nonexp_violations": nonexp_violations,
        "strict3_violations": strict3_violations,
        "one_step_ties_observed": same_1step_count,
        "max_3step_contraction_factor_of_(Lambda-1)": float(max_ratio_3),
    }


def verify_chaloupemusic_skellam_regime() -> dict:
    """Resolve ChaloupeMusic's high-b Skellam dead-end regime in 80-digit arithmetic."""
    def skellam(b: Decimal) -> Callable[[Decimal], Decimal]:
        def fn(x: Decimal) -> Decimal:
            if x == 0:
                return b
            return b * (Decimal(1) - (-x).exp()) / x
        return fn

    def skellam_deriv(b: Decimal, x: Decimal) -> Decimal:
        ex = (-x).exp()
        return b * ((x + Decimal(1)) * ex - Decimal(1)) / (x * x)

    def find_periodic_newton(b: Decimal, p: int) -> Tuple[Tuple[Decimal, Decimal], Decimal]:
        fn = skellam(b)
        h = [Decimal(1)] + [Decimal(0)] * (p - 1)
        u, v = Decimal("1"), b

        def eval_phi_jac(u0: Decimal, v0: Decimal):
            x, y = u0, v0
            du = (Decimal(1), Decimal(0))
            dv = (Decimal(0), Decimal(1))
            for i in range(p):
                fp = skellam_deriv(b, x)
                fx = fn(x)
                nxt = y * fx + h[i]
                du_nxt = (du[1], du[1] * fx + y * fp * du[0])
                dv_nxt = (dv[1], dv[1] * fx + y * fp * dv[0])
                x, y = y, nxt
                du, dv = du_nxt, dv_nxt
            return (x - u0, y - v0), (du[0] - 1, dv[0]), (du[1], dv[1] - 1)

        for _ in range(120):
            r, j0, j1 = eval_phi_jac(u, v)
            res = abs(r[0]) + abs(r[1])
            if res < Decimal("1e-70"):
                break
            det = j0[0] * j1[1] - j0[1] * j1[0]
            du_step = -(j1[1] * r[0] - j0[1] * r[1]) / det
            dv_step = -(-j1[0] * r[0] + j0[0] * r[1]) / det
            alpha = Decimal(1)
            for _ in range(30):
                nu, nv = u + alpha * du_step, v + alpha * dv_step
                if nu > 0 and nv > 0:
                    nr, _, _ = eval_phi_jac(nu, nv)
                    if abs(nr[0]) + abs(nr[1]) < res:
                        u, v = nu, nv
                        break
                alpha /= Decimal(2)
            else:
                # Fallback one Picard iteration if Newton step stalls
                u, v = run_orbit(fn, h, (u, v), p)[-1]
        r, _, _ = eval_phi_jac(u, v)
        return (u, v), abs(r[0]) + abs(r[1])

    results = []
    for b_val, p in [(100, 3), (500, 6), (2000, 3)]:
        b = Decimal(b_val)
        fn = skellam(b)
        h = [Decimal(1)] + [Decimal(0)] * (p - 1)
        Xstar, residual = find_periodic_newton(b, p)
        assert residual < Decimal("1e-65"), f"Newton failed to converge for b={b_val}, p={p}: residual={residual}"
        # Verify strict contraction of Lambda(Psi^m(Z0), Xstar) over 5 iterations of Psi (3p steps)
        # Include starts deep in the float64 saturation zone (x > 36.7)
        Z = (Decimal(b_val) * Decimal("2"), Decimal("50"))
        lams = [hexagon_lambda(Z, Xstar)]
        for _ in range(5):
            Z = run_orbit(fn, h, Z, 3 * p)[-1]
            lams.append(hexagon_lambda(Z, Xstar))
        strict_dec = all(lams[i + 1] < lams[i] for i in range(len(lams) - 1))
        assert strict_dec, f"Lambda failed to decrease strictly in Skellam b={b_val}, p={p}"
        results.append({
            "b": b_val,
            "p": p,
            "Xstar_residual_L1": f"{residual:.3e}",
            "Psi_Lambda_trace_minus_1": [f"{v - 1:.3e}" for v in lams],
            "strict_decrease_verified": strict_dec,
        })
    return {"skellam_80digit_cases": results}


def verify_sharpness_counterexample() -> dict:
    """Exact Fraction verification of f(x) = min(4, 2/x), h = [3, 0, 0]."""
    def f_sharp(x: Fraction) -> Fraction:
        return Fraction(4) if x <= Fraction(1, 2) else Fraction(2) / x

    h = [Fraction(3), Fraction(0), Fraction(0)]

    def step_q(c: Fraction, X: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (X[1], X[1] * f_sharp(X[0]) + c)

    def orbit_q(X0: Tuple[Fraction, Fraction], steps: int) -> List[Tuple[Fraction, Fraction]]:
        pts = [X0]
        cur = X0
        for n in range(steps):
            cur = step_q(h[n % 3], cur)
            pts.append(cur)
        return pts

    # 3-cycle at (4, 2)
    orb3 = orbit_q((Fraction(4), Fraction(2)), 3)
    assert orb3 == [(Fraction(4), Fraction(2)), (Fraction(2), Fraction(4)), (Fraction(4), Fraction(4)), (Fraction(4), Fraction(2))]

    # 6-cycle at (2, 1)
    orb6 = orbit_q((Fraction(2), Fraction(1)), 6)
    expected6 = [
        (Fraction(2), Fraction(1)),
        (Fraction(1), Fraction(4)),
        (Fraction(4), Fraction(8)),
        (Fraction(8), Fraction(4)),
        (Fraction(4), Fraction(4)),
        (Fraction(4), Fraction(2)),
        (Fraction(2), Fraction(1)),
    ]
    assert orb6 == expected6
    assert orb6[3] != (Fraction(2), Fraction(1))

    # Entire continuum family (2c, c) for rational c in [1/2, 8] \ {2}
    family_checked = 0
    for num in range(1, 17):
        c = Fraction(num, 2)
        X0 = (2 * c, c)
        o = orbit_q(X0, 6)
        assert o[6] == X0, f"6-cycle failed for c={c}"
        if c != 2:
            assert o[3] != X0, f"unexpected 3-cycle at c={c}"
        family_checked += 1

    return {
        "3_cycle": [[str(a), str(b)] for a, b in orb3],
        "6_cycle": [[str(a), str(b)] for a, b in orb6],
        "continuum_rational_6cycles_verified": family_checked,
    }


def main() -> None:
    report = {
        "problem": "HLTH-20022 (AlSharawi & Amleh 2016, Conjecture 3.6)",
        "contraction_tests": verify_contraction_families(),
        "chaloupemusic_dead_end_resolution": verify_chaloupemusic_skellam_regime(),
        "sharpness_counterexample": verify_sharpness_counterexample(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
