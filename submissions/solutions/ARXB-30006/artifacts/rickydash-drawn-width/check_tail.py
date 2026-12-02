"""Rational checks for the high-level drawn width. Run with Python 3.9+."""

import json
from fractions import Fraction
from math import comb

from check_width import harmonic, split


SERIES_TERMS = 100_000
SCALE = 10**19
MAX_LEAVES = 36
ROOT_ENDPOINTS = ("2.41003339", "2.41003341")
ALPHA_ENDPOINTS = ("1.01247627", "1.01247628")


def special_function_bounds(theta):
    """Enclose kappa(theta) and its derivative without floating-point operations."""
    a, b = theta.as_integer_ratio()
    kappa_floor = 0
    derivative_floor = 0
    for j in range(SERIES_TERMS):
        mass = b * j + a
        kappa_floor += SCALE * (a - b) // ((j + 1) * mass)
        derivative_floor += SCALE * b**2 // mass**2

    # For a decreasing positive summand, its remaining sum is between the
    # integral starting at M and that integral plus the summand at M.
    m = SERIES_TERMS
    x = (theta - 1) / (m + 1)
    # The integral for kappa is log(1+x), between x/(1+x) and x.
    kappa_first = (theta - 1) / ((m + 1) * (m + theta))
    kappa = (
        Fraction(kappa_floor, SCALE) + x / (1 + x),
        Fraction(kappa_floor + m, SCALE) + x + kappa_first,
    )
    derivative_integral = 1 / (m + theta)
    derivative = (
        Fraction(derivative_floor, SCALE) + derivative_integral,
        Fraction(derivative_floor + m, SCALE) + derivative_integral
        + derivative_integral**2,
    )
    return kappa, derivative


def certify_constants():
    left, right = map(Fraction, ROOT_ENDPOINTS)
    k_left, d_left = special_function_bounds(left)
    k_right, d_right = special_function_bounds(right)
    # F(theta) = theta*kappa'(theta)-kappa(theta) is strictly decreasing:
    # F' = theta*kappa'' < 0, term by term in the convergent derivative series.
    assert left * d_left[0] - k_left[1] > 0
    assert right * d_right[1] - k_right[0] < 0
    # kappa' is decreasing. Compare squares to avoid numerical square roots.
    alpha_low, alpha_high = map(Fraction, ALPHA_ENDPOINTS)
    assert 0 < alpha_low**2 < 2 * d_right[0] < 2 * d_left[1] < alpha_high**2
    return {
        "series_terms_per_endpoint": SERIES_TERMS,
        "integer_rounding_scale": SCALE,
        "theta_star_strict_bounds": list(ROOT_ENDPOINTS),
        "width_rate_strict_bounds": list(ALPHA_ENDPOINTS),
    }


def verify_fragment_generator():
    """Check the infinitesimal loss of intact groups of r labelled leaves."""
    count = 0
    for size in range(2, MAX_LEAVES + 1):
        rates = [harmonic(size - 1) * split(size, i) for i in range(1, size)]
        for marks in range(2, size + 1):
            total = comb(size, marks)
            loss = sum(
                rate * (total - comb(i, marks) - comb(size - i, marks))
                for i, rate in enumerate(rates, start=1)
            )
            # An r-subset remains together up to its first split, of rate
            # H_(r-1) by sampling consistency. This is kappa(r) at integer r.
            assert loss == total * harmonic(marks - 1)
            count += 1
    return {"maximum_leaves": MAX_LEAVES, "exact_generator_identities": count}


if __name__ == "__main__":
    result = {
        "constants": certify_constants(),
        "finite_fragmentation": verify_fragment_generator(),
    }
    print(json.dumps(result, indent=2))
