"""Exact coefficient check for the radial flux and normalization."""
from fractions import Fraction


def radial_coefficient_at_one(monomials):
    # e^(−r²) times the derivative polynomial P'(r) − 2rP(r).
    return sum(coefficient * (power - 2) for power, coefficient in monomials)


base = radial_coefficient_at_one([(0, 1), (4, 1)])
odd = radial_coefficient_at_one([(1, Fraction(1, 2))])
assert base == 0
assert odd == -Fraction(1, 2)
assert (base + odd) + (base - odd) == 0
assert (base + odd) * (base - odd) < 0

# Gaussian Cartesian second and fourth normalized moments are 1/2 and 3/4.
coordinate_second_moment = Fraction(1, 2)
coordinate_fourth_moment = 3 * coordinate_second_moment**2
radial_fourth_moment = 3 * coordinate_fourth_moment + 6 * coordinate_second_moment**2
assert 1 + radial_fourth_moment == Fraction(19, 4)
print("PASS: odd sphere flux, nonzero pole fluxes, exact normalization ratio.")
