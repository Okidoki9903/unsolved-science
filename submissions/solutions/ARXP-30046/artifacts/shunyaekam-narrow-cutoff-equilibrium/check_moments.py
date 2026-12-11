"""Exact centered fixed-point moments for the paired-cutoff exchange."""
from fractions import Fraction
from math import factorial


def multiply(first, second):
    coefficients = [Fraction(0)] * (len(first) + len(second) - 1)
    for i, left in enumerate(first):
        for j, right in enumerate(second):
            coefficients[i + j] += left * right
    return coefficients


def integrate_product(affine_coefficients, powers):
    polynomial = [Fraction(1)]
    for coefficients, power in zip(affine_coefficients, powers):
        for _ in range(power):
            polynomial = multiply(polynomial, coefficients)
    # The symmetric uniform variable Z has range [-1/2, 1/2].
    return sum(Fraction(coefficient, (power + 1) * 2**power)
               for power, coefficient in enumerate(polynomial) if power % 2 == 0)


def moments(midpoint, width):
    affine = ((1 - midpoint, -width), (midpoint, -width), (0, -2))
    known = [Fraction(1), Fraction(0)]
    for degree in range(2, 5):
        leading = (integrate_product(affine, (degree, 0, 0))
                   + integrate_product(affine, (0, degree, 0)))
        mixed = Fraction(0)
        for i in range(degree):
            for j in range(min(degree - i, degree - 1) + 1):
                k = degree - i - j
                multinomial = factorial(degree) // (factorial(i) * factorial(j) * factorial(k))
                mixed += multinomial * integrate_product(affine, (i, j, k)) * known[i] * known[j]
        known.append(mixed / (1 - leading))
    return known


def main():
    for midpoint in (Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)):
        _, _, variance, skew, fourth = moments(midpoint, 0)
        q = 1 - midpoint
        assert variance == 1 / (6 * q * midpoint)
        assert skew == 0
        fourth_contraction = q**4 + 6 * (q * midpoint)**2 + midpoint**4
        assert fourth_contraction == 1 - 4 * q * midpoint * (q**2 + midpoint**2)
        assert fourth_contraction < 1
        fourth_cumulant = fourth - 3 * variance**2
        assert fourth_cumulant == -Fraction(2, 15) / (1 - q**4 - midpoint**4)
        excess = fourth_cumulant / variance**2
        assert excess < 0
        print(f"midpoint={midpoint}, limiting variance={variance}, excess kurtosis={excess}")
        for width in (Fraction(1, 4), Fraction(1, 16), Fraction(1, 64)):
            _, _, exact_variance, _, exact_fourth = moments(midpoint, width)
            shape = 6 * midpoint * q / width**2 - Fraction(1, 2)
            assert exact_variance == 1 / (shape * width**2)
            if width == Fraction(1, 64):
                assert exact_fourth / exact_variance**2 - 3 < 0
    assert moments(Fraction(1, 2), 0) == [1, 0, Fraction(2, 3), 0, Fraction(124, 105)]
    print("Exact centered moments and two-cutoff variance checks passed.")


if __name__ == "__main__":
    main()
