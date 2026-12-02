"""Finite-window check of the front identity using nonmonotone input profiles."""

import json
from pathlib import Path
import sys
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr


def profile(x, a, b):
    if x <= -1:
        return a
    if x >= 1:
        return b
    t = (x + 1) / 2
    return (
        a
        + (b - a) * t**3 * (10 - 15 * t + 6 * t * t)
        + 25 * t**3 * (1 - t) ** 3 * np.sin(3 * np.pi * t)
    )


def derivative(x, a, b):
    t = (x + 1) / 2
    shape = t**3 * (1 - t) ** 3
    ds = 3 * t * t * (1 - t) ** 2 * (1 - 2 * t)
    return (
        (b - a) * 30 * t * t * (1 - t) ** 2
        + 25 * (ds * np.sin(3 * np.pi * t) + 3 * np.pi * shape * np.cos(3 * np.pi * t))
    ) / 2


def check(kernel, a, b, r, L):
    if kernel == "top-hat":
        cdf = lambda z: np.clip((z / r + 1) / 2, 0, 1)
        density = lambda z: float(abs(z) < r) / (2 * r)
    elif kernel == "gaussian":
        cdf = lambda z: ndtr(z / r)
        density = lambda z: np.exp(-0.5 * (z / r) ** 2) / (np.sqrt(2 * np.pi) * r)
    else:
        cdf = lambda z: 0.5 * np.exp(z / r) if z <= 0 else 1 - 0.5 * np.exp(-z / r)
        density = lambda z: np.exp(-abs(z) / r) / (2 * r)

    def integrand(t):
        # w' is supported on [-1,1]. Integrate the outer window against the
        # two constants exactly and the smooth transition by quadrature.
        tails = a * (cdf(-1 - t) - cdf(-L - t)) + b * (cdf(L - t) - cdf(1 - t))
        switches = [v for v in [t - r, t, t + r] if -1 < v < 1]
        inside = quad(
            lambda x: profile(x, a, b) * density(x - t),
            -1,
            1,
            points=switches,
            epsabs=2e-12,
        )[0]
        return derivative(t, a, b) * (tails + inside)

    extra = [v for v in [-1 + r, 1 - r] if -1 < v < 1]
    integral = quad(integrand, -1, 1, points=extra, epsabs=2e-11)[0]
    return dict(
        kernel=kernel,
        left=a,
        right=b,
        R=r,
        window_half_length=L,
        integral=integral,
        limit=(b * b - a * a) / 2,
        absolute_difference=abs(integral - (b * b - a * a) / 2),
    )


def main(dest):
    dest.mkdir(exist_ok=True, parents=True)
    rows = [
        check(k, a, b, 0.8, L)
        for k in ["top-hat", "gaussian", "exponential"]
        for a, b in [(1.0, 2.0), (2.0, 1.0), (1.0, 1.0)]
        for L in [2.0, 5.0, 32.0]
    ]
    assert (
        max(r["absolute_difference"] for r in rows if r["window_half_length"] == 32)
        < 2e-11
    )
    (dest / "boundary.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(max(r["absolute_difference"] for r in rows if r["window_half_length"] == 32))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
