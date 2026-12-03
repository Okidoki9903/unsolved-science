"""Reproduce the fixed-sphere wall calculation. Run with Python 3.10+.

Dependencies: mpmath, NumPy, SciPy. All results are for E_minus / (v**2 * R).
This script runs locally and writes JSON to stdout. It needs no network.
"""

import argparse
import json
import math
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from importlib.metadata import version

import mpmath as mp
import numpy as np
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import spsolve


def sharp_coefficient(aspect):
    """Integrate after t = 1-u**2 to soften the polar endpoint."""
    with mp.workdps(50):
        ratio = mp.mpf(aspect.numerator) / aspect.denominator
        delta = (ratio - 1) * (ratio + 1)

        def integrand(u):
            if not u:
                return mp.mpf(0)
            return u / (2 * mp.log1p(delta / (u**2 * (2 - u**2))))

        return +mp.quad(integrand, [0, mp.mpf("0.125"), mp.mpf("0.5"), 1])


def monotone_enclosure(aspect, cells):
    """Outward-rounded left and right sums of the original decreasing integrand."""
    down = Context(prec=32, rounding=ROUND_FLOOR)
    up = Context(prec=32, rounding=ROUND_CEILING)
    a, b = aspect.numerator, aspect.denominator
    a2n2, b2n2 = (a * cells) ** 2, (b * cells) ** 2
    one, four = Decimal(1), Decimal(4)
    lower_sum = upper_sum = Decimal(0)
    for i in range(cells):
        # The argument of log is a ratio of exact integers.
        b2i2 = (b * i) ** 2
        numerator, denominator = Decimal(a2n2 - b2i2), Decimal(b2n2 - b2i2)
        q_lo = down.divide(numerator, denominator)
        q_hi = up.divide(numerator, denominator)
        # Decimal.ln is correctly rounded to nearest. Move one ulp outwards.
        log_lo = down.next_minus(down.ln(q_lo))
        log_hi = up.next_plus(up.ln(q_hi))
        value_lo = down.divide(one, up.multiply(four, log_hi))
        value_hi = up.divide(one, down.multiply(four, log_lo))
        if i:
            lower_sum = down.add(lower_sum, value_lo)
        upper_sum = up.add(upper_sum, value_hi)
    # i=cells contributes zero to the right-endpoint sum.
    return down.divide(lower_sum, Decimal(cells)), up.divide(upper_sum, Decimal(cells))


def cartesian_minimum(resolution):
    """Minimize the discrete transverse energy on a Cartesian ball pair R=1, S=2.

    The y,z mesh has spacing h; x is integrated on midpoint planes. Only the
    Dirichlet data on the balls are imposed. No circular or logarithmic profile
    is supplied to the sparse solver. Boundary staircasing causes grid error.
    """
    h = 1.0 / resolution
    coordinates = np.arange(-2 * resolution, 2 * resolution + 1) * h
    plane_radius2 = coordinates[:, None] ** 2 + coordinates[None, :] ** 2
    size = len(coordinates)
    line = diags([-1.0, 2.0, -1.0], [-1, 0, 1], shape=(size, size), format="csr")
    identity = eye(size, format="csr")
    laplacian = kron(line, identity, format="csr") + kron(identity, line, format="csr")
    plane_energies = []
    max_residual = 0.0
    for j in range(resolution):
        x = (j + 0.5) * h
        radius2 = (x**2 + plane_radius2).ravel()
        interior = radius2 <= 1
        free = (radius2 > 1) & (radius2 < 4)
        values = interior.astype(float)
        matrix = laplacian[free][:, free]
        rhs = -(laplacian @ values)[free]
        values[free] = spsolve(matrix, rhs)
        max_residual = max(max_residual, float(np.max(np.abs(matrix @ values[free] - rhs))))
        if values.min() < -1e-10 or values.max() > 1 + 1e-10:
            raise ArithmeticError("Discrete maximum principle violated")
        field = values.reshape(size, size)
        plane_energies.append(sum(float(np.sum(np.diff(field, axis=k) ** 2)) for k in (0, 1)))
    # Reflection across x=0 supplies a factor 2. Empty polar slices cost zero.
    energy = 2 * h * math.fsum(plane_energies) / (32 * math.pi)
    return {"cells_per_core_radius": resolution, "energy": energy, "max_linear_residual": max_residual}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=65536, help="Darboux intervals per aspect ratio")
    parser.add_argument("--grids", type=int, nargs="+", default=[8, 16, 32], help="Cartesian resolutions")
    args = parser.parse_args()
    if args.cells < 2 or any(size < 2 for size in args.grids):
        parser.error("All grid sizes must be at least 2.")

    rows = []
    for ratio in [Fraction(11, 10), Fraction(2), Fraction(10)]:
        value = sharp_coefficient(ratio)
        lo, hi = monotone_enclosure(ratio, args.cells)
        radial = ratio / (12 * (ratio - 1))
        with mp.workdps(50):
            baseline = mp.mpf(radial.numerator) / radial.denominator
            if not mp.mpf(str(lo)) < value < mp.mpf(str(hi)):
                raise ArithmeticError("Quadrature falls outside Darboux enclosure")
            if not value < baseline:
                raise ArithmeticError("Radial comparison failed")
            if args.cells >= 65536 and not mp.mpf(str(hi)) < baseline:
                raise ArithmeticError("Darboux enclosure does not establish radial improvement")
            rows.append({
                "S_over_R": str(ratio),
                "radial_exact": str(radial),
                "sharp_quadrature": mp.nstr(value, 22),
                "rigorous_enclosure": [str(lo), str(hi)],
                "improvement_percent": mp.nstr(100 * (1 - value / baseline), 16),
            })
    grids = [cartesian_minimum(n) for n in args.grids]
    reference = float(rows[1]["sharp_quadrature"])
    for grid in grids:
        grid["relative_error"] = abs(grid["energy"] / reference - 1)
        if grid["max_linear_residual"] > 1e-10:
            raise ArithmeticError("Discrete equation residual is too large")
    default_grids = [g for g in grids if g["cells_per_core_radius"] in {8, 16, 32}]
    if sorted(g["cells_per_core_radius"] for g in default_grids) == [8, 16, 32]:
        errors = [g["relative_error"] for g in sorted(default_grids, key=lambda g: g["cells_per_core_radius"])]
        if not errors[0] > errors[1] > errors[2] or errors[2] >= 0.06:
            raise ArithmeticError("Cartesian grid convergence regression")
    print(json.dumps({
        "problem": "PHYS-0005",
        "quantity": "negative Eulerian volume integral divided by v^2 R",
        "darboux_cells": args.cells,
        "aspect_ratios": rows,
        "cartesian_check_S_over_R_2": grids,
        "versions": {p: version(p) for p in ("mpmath", "numpy", "scipy")},
    }, indent=2))


if __name__ == "__main__":
    main()
