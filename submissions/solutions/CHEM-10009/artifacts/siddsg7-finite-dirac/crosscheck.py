#!/usr/bin/env python3
"""Recompute each threshold with an IVP, integral quadrature and bracketing."""
import json
import math
from pathlib import Path

from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

SHAPES = {
    "shell": (1,),
    "uniform_ball": (1.5, -0.5),
    "linear_density": (1.875, -1.25, 0.375),
    "quadratic_density": (2.1875, -2.1875, 1.3125, -0.3125),
}


def determinant(z, outer, shape):
    q, radius = z/137.035999177, outer/386.15926744

    def rhs(t, s):
        g, f = s
        potential = q * sum(c*t**(2*k) for k,c in enumerate(shape))
        return (t*potential*f, ((2*radius-potential)*g - 3*f)/t)

    t0 = 1e-5
    initial_f = (2*radius - q*shape[0])/3
    initial_g = 1 + (q*shape[0])*initial_f*t0*t0/2
    solution = solve_ivp(rhs, (t0, 1), (initial_g, initial_f),
                         method="DOP853", rtol=3e-13, atol=2e-14)
    assert solution.success
    g, f = solution.y[:,-1]

    x, sigma = math.sqrt(8*q*radius), 2*math.sqrt(q*q-1)

    def integrand(s):
        return math.exp(-x*math.cosh(s))*math.cos(sigma*s)

    top = quad(integrand, 0, 14, epsabs=2e-13, epsrel=2e-13)[0]
    derivative = -quad(lambda s: math.cosh(s)*integrand(s), 0, 14,
                       epsabs=2e-13, epsrel=2e-13)[0]
    return (g+q*f)*top - g*x*derivative/2


def main():
    path = Path(__file__).with_name("results.json")
    data = json.loads(path.read_text())["critical_1s_thresholds"]
    differences = []
    for cases in data.values():
        for profiles in cases.values():
            for name, row in profiles.items():
                z, outer = row["critical_Z"], row["outer_radius_fm"]
                second = brentq(determinant, z-0.5, z+0.5, args=(outer, SHAPES[name]),
                                xtol=5e-12)
                differences.append(abs(z-second))
    assert max(differences) < 1e-7
    print(f"{len(differences)} independent roots agreed. Maximum difference {max(differences):.3g}.")


if __name__ == "__main__":
    main()
