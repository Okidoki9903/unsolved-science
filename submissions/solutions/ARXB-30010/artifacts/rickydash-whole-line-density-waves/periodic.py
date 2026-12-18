"""Compute and check the weakly nonlinear periodic branch for a repulsive top-hat."""

import json
from pathlib import Path
import sys
import numpy as np
from scipy.integrate import quad
from scipy.optimize import root


def branch(epsilon, modes=24):
    k = np.arange(1, modes + 1)
    alpha = 1.5 * np.pi
    mu = np.sinc(k * alpha / np.pi)
    x = 2 * np.pi * np.arange(16 * modes) / (16 * modes)
    basis = np.cos(np.outer(x, k))
    dual = 2 * basis.T / len(x)

    def terms(z):
        lam = z[0]
        b = np.r_[epsilon, z[1:]]
        return lam, b, basis @ b

    def fun(z):
        lam, b, h = terms(z)
        return dual @ np.log1p(h) - lam * mu * b

    def jac(z):
        lam, b, h = terms(z)
        j = dual @ (basis / (1 + h[:, None])) - np.diag(lam * mu)
        return np.column_stack([-mu * b, j[:, 1:]])

    initial = np.zeros(modes)
    initial[0] = 1 / mu[0] * (1 + epsilon**2 / 8)
    initial[1] = epsilon**2 / 4
    res = root(fun, initial, jac=jac, tol=1e-11)
    if np.max(abs(fun(res.x))) > 1e-12:
        raise ValueError(res.message)
    lam, b, _ = terms(res.x)
    dense = np.cos(np.outer(2 * np.pi * np.arange(4096) / 4096, k))
    h = dense @ b
    potential = np.log1p(h) - lam * (dense @ (mu * b))
    residual = float(np.ptp(potential))
    assert np.min(1 + h) > 0 and residual < 1e-10
    # Directly average the density over the actual top-hat window.
    anchors = np.linspace(0, np.pi, 19)
    scalar = []
    for theta in anchors:
        avg = quad(
            lambda y: float(np.cos(y * k) @ b),
            theta - alpha,
            theta + alpha,
            epsabs=1e-13,
        )[0] / (2 * alpha)
        scalar.append(np.log1p(float(np.cos(theta * k) @ b)) - lam * avg)
    assert np.ptp(scalar) < 1e-10
    return {
        "fundamental_amplitude": epsilon,
        "lambda": float(lam),
        "lambda_quadratic_coefficient": float((lam - 1 / mu[0]) / epsilon**2),
        "second_harmonic_scaled_by_amplitude_squared": float(b[1] / epsilon**2),
        "potential_oscillation": residual,
        "real_space_quadrature_oscillation": float(np.ptp(scalar)),
        "cosine_coefficients": b.tolist(),
    }


def main(dest):
    dest.mkdir(parents=True, exist_ok=True)
    rows = [branch(e) for e in [0.2, 0.1, 0.05, 0.025, -0.05]]
    assert abs(rows[-1]["lambda"] - rows[2]["lambda"]) < 1e-12
    assert abs(rows[3]["lambda_quadratic_coefficient"] + 3 * np.pi / 16) < 0.001
    (dest / "periodic.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(
        [
            (r["fundamental_amplitude"], r["lambda"], r["lambda_quadratic_coefficient"])
            for r in rows
        ]
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
