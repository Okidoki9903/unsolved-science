"""Certified pulse peaks, whole-line quadrature and an independent boundary-value check."""

from fractions import Fraction
import json
from pathlib import Path
import sys
import numpy as np
from scipy.integrate import cumulative_simpson, quad, solve_bvp
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq
from scipy.special import hyp1f1
from flint import arb, ctx


def ball(q):
    q = Fraction(q)
    return arb(q.numerator) / q.denominator


def bracket_peak(lam):
    ctx.prec = 160

    def sign(s):
        x = ball(s)
        v = 2 * ball(lam) * (x.exp() - 1 - x) - x * x
        if v > 0:
            return 1
        if v < 0:
            return -1
        raise ArithmeticError("Peak sign enclosure is unresolved")

    lo = Fraction(0)
    hi = Fraction(1)
    while sign(hi) < 0:
        hi *= 2
    for _ in range(84):
        mid = (lo + hi) / 2
        if sign(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert sign(lo) < 0 < sign(hi)
    return lo, hi


def one(lam):
    lo, hi = bracket_peak(lam)
    sstar = float((lo + hi) / 2)
    a = float(lam)
    kappa = np.sqrt(1 - a)
    # z²=log(s*/s) removes the peak singularity. y=kappa*x/R.
    z = np.linspace(0, 4.2, 16801)
    sv = sstar * np.exp(-z * z)
    denom = np.maximum(0, 1 - a * hyp1f1(1, 3, sv))
    jac = np.empty_like(z)
    jac[1:] = 2 * z[1:] * kappa / np.sqrt(denom[1:])
    jac[0] = 2 * kappa / np.sqrt(a * sstar * hyp1f1(2, 4, sstar) / 3)
    grid = cumulative_simpson(jac, x=z, initial=0)
    quadrature = PchipInterpolator(grid, sv)
    mesh = np.linspace(0, 14, 281)
    s0 = quadrature(mesh)
    slope = -s0 / kappa * np.sqrt(np.maximum(0, 1 - a * hyp1f1(1, 3, s0)))

    def ode(_, v):
        return np.vstack([v[1], (v[0] - a * np.expm1(v[0])) / (1 - a)])

    def ends(left, right):
        return np.array([left[1], right[1] + right[0]])

    sol = solve_bvp(ode, ends, mesh, np.vstack([s0, slope]), tol=1e-9, max_nodes=8000)
    if not sol.success:
        raise RuntimeError(sol.message)
    nodes = np.linspace(0, 8, 257)
    discrepancy = float(np.max(abs(sol.sol(nodes)[0] - quadrature(nodes))))
    assert discrepancy < 2e-7
    halflevel = np.log1p(np.expm1(sstar) / 2)
    halfquad = brentq(lambda y: float(quadrature(y)) - halflevel, 0, 8) / kappa
    halfbvp = brentq(lambda y: sol.sol(y)[0] - halflevel, 0, 8) / kappa
    assert abs(halfquad - halfbvp) < 1e-7
    # Integrate the original Laplace convolution in space using the BVP profile.
    errors = []
    for y in [0, 0.5, 1, 2, 4]:

        def integrand(t):
            return (
                np.exp(-abs(y - t) / kappa) * np.expm1(sol.sol(abs(t))[0]) / (2 * kappa)
            )

        conv = quad(
            integrand,
            -14,
            14,
            points=sorted({0, y}),
            epsabs=2e-11,
            epsrel=2e-11,
            limit=160,
        )[0]
        errors.append(abs(sol.sol(y)[0] - a * conv))
    assert max(errors) < 2e-7
    return {
        "lambda": a,
        "peak_log_rational_lower": str(lo),
        "peak_log_rational_upper": str(hi),
        "peak_density_over_background": float(np.exp(sstar)),
        "excess_full_width_at_half_max_over_R": 2 * halfquad,
        "tail_efolding_over_R": float(1 / kappa),
        "max_bvp_vs_whole_line_log_density_error": discrepancy,
        "max_original_convolution_residual": float(max(errors)),
    }, (nodes / kappa, np.exp(quadrature(nodes)))


def main(dest):
    dest.mkdir(parents=True, exist_ok=True)
    rows = []
    curves = {}
    for lam in [
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(3, 4),
        Fraction(9, 10),
        Fraction(99, 100),
    ]:
        r, (x, y) = one(lam)
        rows.append(r)
        curves[str(float(lam))] = np.column_stack([x, y]).round(12).tolist()
    (dest / "pulses.json").write_text(json.dumps(rows, indent=2) + "\n")
    (dest / "profiles.json").write_text(
        json.dumps(curves, separators=(",", ":")) + "\n"
    )
    print(
        [
            (
                r["lambda"],
                r["peak_density_over_background"],
                r["excess_full_width_at_half_max_over_R"],
            )
            for r in rows
        ]
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
