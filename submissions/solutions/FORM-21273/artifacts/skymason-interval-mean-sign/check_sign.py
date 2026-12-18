"""Check Sun's equation (1.4) with integer and rational arithmetic."""

from fractions import Fraction
from math import isqrt


def half_power_mean(endpoint):
    # The lower endpoint is 1. Both chosen upper endpoints are squares.
    root = isqrt(endpoint)
    assert root * root == endpoint and endpoint > 1
    mean_sqrt = Fraction(2 * (root**3 - 1), 3 * (endpoint - 1))
    return mean_sqrt**2


def main():
    short, long = 4, 16
    first = half_power_mean(short) / half_power_mean(long)
    # For endpoint h = 2**k the geometric mean is exp(-1) * 2**(kh/(h-1)).
    log2_ratio = Fraction(2 * short, short - 1) - Fraction(4 * long, long - 1)
    assert log2_ratio == Fraction(-8, 5)
    middle_fifth = Fraction(1, 2 ** (-5 * log2_ratio).numerator)
    last = Fraction(short, long)
    assert first == Fraction(25, 81)
    assert first**5 < middle_fifth and middle_fifth > last**5
    print(f"First term = {first}, middle term to the fifth power = {middle_fifth}.")
    print(f"Cross products for the first sign: {256 * 25**5} < {81**5}.")


if __name__ == "__main__":
    main()
