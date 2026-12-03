"""Poisson coverage tails and the resulting full first-missing-size forecast."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json

from check import harmonic, split
from finite_forecast import poisson_product, zeta_two
from finite_probability import atom_bounds, decimal_band
from unordered import mass_classes


@cache
def ordered_masses(j):
    if j == 1:
        return {Q(1): 1}
    masses = Counter()
    for left in range(1, j//2+1):
        right = j-left
        orientations = 2 if left < right else 1
        root = split(j, left)
        for a,count_a in ordered_masses(left).items():
            for b,count_b in ordered_masses(right).items():
                masses[root*a*b] += orientations*count_a*count_b
    assert sum(p*c for p,c in masses.items()) == 1
    return dict(masses)


def shape_masses(convention, j):
    if convention == "ordered":
        return ordered_masses(j)
    if convention == "unordered":
        return mass_classes(j)
    raise ValueError("order must be ordered or unordered")


def tail(convention, n, j):
    if n < 2:
        raise ValueError("the forecast is defined for hosts with at least two leaves")
    if j <= 2:
        return Q(1), Q(1)
    lo, hi = zeta_two()
    t = n*harmonic(j-1)/(j*(j-1))
    return poisson_product(shape_masses(convention,j), (t/hi, t/lo))


def distribution(convention, n, through):
    if through < 3:
        raise ValueError("choose a last size of at least three")
    previous = tail(convention, n, 2)
    atoms = {}
    for j in range(3, through+1):
        current = tail(convention, n, j)
        atoms[j] = decimal_band(atom_bounds(previous, current))
        previous = current
    return {"child_order":convention, "host_leaves":n, "forecast_atoms":atoms,
            "forecast_mass_above_last_size":decimal_band(previous)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", choices=("ordered","unordered"))
    parser.add_argument("leaves", type=int)
    parser.add_argument("through", type=int, help="last missing size to print")
    args = parser.parse_args()
    print(json.dumps(distribution(args.order, args.leaves, args.through), indent=2))
