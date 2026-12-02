"""Solve the full stationary convolution equation on even grids and check it in space."""

import json
from pathlib import Path
import sys
import numpy as np
from scipy.fft import dct, idct
from scipy.integrate import quad
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
from scipy.sparse.linalg import LinearOperator, gmres


def symbol(kernel, t):
    if kernel == "exponential":
        return 1 / (1 + t**2)
    if kernel == "gaussian":
        return np.exp(-(t**2))
    return np.sinc(np.sqrt(6) * t / np.pi)


def nonlinear(h, delta):
    z = delta * h
    # Taylor expansion prevents subtraction of near-equal arguments in the tails.
    small = np.abs(z) < 0.002
    result = np.empty_like(h)
    result[small] = h[small] ** 2 * sum((-z[small]) ** k / (k + 2) for k in range(7))
    result[~small] = (z[~small] - np.log1p(z[~small])) / delta**2
    return result


def solve(kernel, delta, radius, n):
    y = np.linspace(0, radius, n)
    k = np.pi * np.arange(n) / radius
    mu = symbol(kernel, np.sqrt(delta) * k)
    inv = delta / (delta + (1 - delta) * (1 - mu))

    def apply(h):
        return idct(inv * dct(h, type=1), type=1)

    q = 3 / np.cosh(y / 2) ** 2
    h = q.copy()
    for _ in range(14):
        residual = h - apply(nonlinear(h, delta))
        if np.max(abs(residual)) < 3e-13:
            break
        derivative = h / (1 + delta * h)
        lin = LinearOperator(
            (n, n), matvec=lambda v: v - apply(derivative * v), dtype=float
        )
        step, info = gmres(lin, -residual, rtol=2e-12, atol=1e-16)
        if info:
            raise ArithmeticError(info)
        h += step
    assert np.max(abs(h - apply(nonlinear(h, delta)))) < 5e-12
    spline = CubicSpline(y, h, bc_type=((1, 0.0), (1, 0.0)))
    half = brentq(lambda t: spline(t) - h[0] / 2, 0, 8)

    # Direct real-space convolution. Each kernel below has variance two in units of ell.
    def convolve(anchor):
        def v(z):
            # Even continuation with the same period as the cosine solve.
            x = (anchor - np.sqrt(delta) * z + radius) % (2 * radius) - radius
            return float(spline(abs(x)))

        if kernel == "top-hat":
            m = np.sqrt(6)
            return quad(v, -m, m, epsabs=2e-10)[0] / (2 * m)
        if kernel == "exponential":
            density = lambda z: 0.5 * np.exp(-abs(z))
            limit = 38.0
        else:
            density = lambda z: np.exp(-z * z / 4) / (2 * np.sqrt(np.pi))
            limit = 15.0
        return quad(
            lambda z: v(z) * density(z),
            -limit,
            limit,
            points=[0],
            epsabs=5e-10,
            epsrel=5e-10,
        )[0]

    space_res = max(
        abs(np.log1p(delta * spline(t)) / delta - (1 - delta) * convolve(t))
        for t in [0, 0.75, 2.0, 5.0, 9.0]
    )
    assert space_res < 2e-7
    q4 = {"top-hat": 0.3, "gaussian": 0.5, "exponential": 1.0}[kernel]
    derivative_q = -q * np.tanh(y / 2)
    corr = (
        (1 - q4) * y * derivative_q / 2
        + (3 - 7 * q4 / 2) * q
        + (-0.5 + 5 * q4 / 4) * q**2
    )
    return dict(
        kernel=kernel,
        scaled_peak_first_correction_theory=4.5 + 0.75 * q4,
        scaled_peak_first_correction_observed=float((h[0] - 3) / delta),
        max_abs_error_after_first_correction=float(np.max(abs(h - q - delta * corr))),
        one_minus_lambda=delta,
        scaled_peak=float(h[0]),
        scaled_width=float(2 * half),
        max_abs_error_from_limit=float(np.max(abs(h - q))),
        original_space_residual_per_delta=float(space_res),
        scaled_excess_at_truncation=float(h[-1]),
    )


def main(dest):
    dest.mkdir(exist_ok=True, parents=True)
    rows = []
    for kernel in ["top-hat", "gaussian", "exponential"]:
        group = []
        for delta in [0.09, 0.04, 0.01, 0.0025]:
            coarse = solve(kernel, delta, 24, 513)
            fine = solve(kernel, delta, 32, 1025)
            fine["peak_change_on_domain_and_mesh_refinement"] = abs(
                coarse["scaled_peak"] - fine["scaled_peak"]
            )
            assert fine["peak_change_on_domain_and_mesh_refinement"] < 2e-7
            group.append(fine)
        errs = [r["max_abs_error_from_limit"] / r["one_minus_lambda"] for r in group]
        assert 0.5 < min(errs) <= max(errs) < 8
        assert abs(group[-1]["scaled_width"] - 4 * np.arccosh(np.sqrt(2))) < 0.025
        assert (
            max(
                r["max_abs_error_after_first_correction"] / r["one_minus_lambda"] ** 2
                for r in group
            )
            < 12
        )
        last = group[-1]
        assert (
            abs(
                last["scaled_peak_first_correction_theory"]
                - last["scaled_peak_first_correction_observed"]
            )
            < 0.025
        )
        rows += group
    (dest / "near_threshold.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(
        [
            (r["kernel"], r["one_minus_lambda"], r["scaled_peak"], r["scaled_width"])
            for r in rows
        ]
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
