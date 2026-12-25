#!/usr/bin/env python3
"""Check the exact coefficient-space obstruction and boundary controls."""

from fractions import Fraction as F


def basis_combinations(a, b, c):
    return 2 * a - c, 2 * a + c, b


def angle_coefficient(a, b, c, cos_sum, cos_difference):
    # cos(2 theta_1) + cos(2 theta_2) = 2 cos(sum) cos(difference).
    return (
        2 * c * cos_sum * cos_difference
        + 4 * a * cos_sum**2
        + 4 * b * (1 - cos_sum**2)
    )


def global_minimum(a, b, c):
    # Choose cos(difference) to make the linear term nonpositive.
    c = abs(c)
    candidates = [F(0), F(1)]
    if a > b:
        vertex = c / (4 * (a - b))
        if 0 <= vertex <= 1:
            candidates.append(vertex)
    return min((angle_coefficient(a, b, c, x, F(-1)), x) for x in candidates)


def main():
    witness = F(1), F(1, 16), F(1)
    basis = basis_combinations(*witness)
    assert basis == (F(1), F(3), F(1, 16))
    assert all(value > 0 for value in basis)
    assert angle_coefficient(*witness, F(1, 4), F(-1)) == F(-1, 64)
    minimum, x = global_minimum(*witness)
    assert (minimum, x) == (F(-1, 60), F(4, 15))
    assert angle_coefficient(*witness, x, F(-1)) == minimum
    negative_c = (*witness[:2], -witness[2])
    assert global_minimum(*negative_c) == (minimum, x)
    assert angle_coefficient(*negative_c, x, F(1)) == minimum
    assert global_minimum(F(1), F(1), F(1)) == (F(2), F(1))

    # Fix a and c, then move b below, onto, and above the exact threshold.
    a, c = F(5, 4), F(2)
    threshold = F(1, 4)
    assert 16 * threshold * (a - threshold) == c * c
    assert min(basis_combinations(a, threshold, c)) > 0
    assert global_minimum(a, threshold, c) == (F(0), F(1, 2))
    assert global_minimum(a, threshold - F(1, 32), c)[0] < 0
    assert global_minimum(a, threshold + F(1, 32), c)[0] > 0

    print("Basis combinations:", ", ".join(map(str, basis)))
    print(f"Minimum over all real polarization angles: {minimum} at |cos(sum)| = {x}")
    print("Positive, zero-boundary, and negative controls passed.")


if __name__ == "__main__":
    main()
