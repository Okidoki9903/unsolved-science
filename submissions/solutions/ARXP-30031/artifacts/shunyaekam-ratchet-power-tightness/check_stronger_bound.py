#!/usr/bin/env python3
"""Replay the improved rational power certificate."""

from fractions import Fraction as F
from math import factorial


def bound_ratio(r, quadratic_coefficient, information_factor, old_coefficient):
    bias_squared = min(F(1, 16), r / information_factor)
    return quadratic_coefficient * bias_squared / (r * old_coefficient)


def main():
    amplitude = F(1, 256)
    bias_cap = F(1, 4)
    load_cap = amplitude / 16
    assert F(4, 5) + amplitude + load_cap < F(9, 10)
    assert F(1) / (1 - amplitude) < 2

    # Upper bound on the remainder of the binary divergence.
    assert F(4, 3) / (1 - 4 * bias_cap**2) < 2
    information_factor = F(9, 8)
    assert (1 + bias_cap**2) * (1 + 5 * (amplitude + load_cap)) == F(71077, 65536)
    assert F(71077, 65536) < information_factor

    # Maximize f times the affine lower bound on velocity.
    velocity_per_drive = F(5, 16) - 8 * amplitude
    load_penalty = 1 + 11 * amplitude
    load_per_drive = velocity_per_drive / (2 * load_penalty)
    assert load_per_drive == F(12, 89)
    assert load_per_drive * amplitude * bias_cap <= load_cap
    assert velocity_per_drive - load_penalty * load_per_drive == velocity_per_drive / 2
    quadratic_coefficient = amplitude**2 * velocity_per_drive**2 / (4 * load_penalty)
    assert quadratic_coefficient == F(27, 93323264)

    # The ratio is constant up to the crossover, then decreases like 1/R.
    old_coefficient = amplitude**2 / 512
    crossover = information_factor * bias_cap**2
    assert crossover == F(9, 128)
    assert quadratic_coefficient / information_factor == F(3, 11665408)
    assert bound_ratio(crossover, quadratic_coefficient, information_factor, old_coefficient) == F(768, 89)
    assert bound_ratio(F(1, 4), quadratic_coefficient, information_factor, old_coefficient) == F(216, 89)

    # Alternating Taylor series bounds exp(-1) between odd and even truncations.
    lower_exp = sum(F((-1)**k, factorial(k)) for k in range(12))
    upper_exp = lower_exp + F(1, factorial(12))
    lower_coefficient = (1 - upper_exp)**2 / 16
    upper_coefficient = (1 - lower_exp)**2 / 16
    assert F(249735, 10**7) < lower_coefficient < upper_coefficient < F(249736, 10**7)
    print("Small-budget gain over the original guarantee: 768/89")
    print("Minimum gain over the full original budget range: 216/89")
    print("Weak-force limit enclosed between 0.0249735 and 0.0249736")


if __name__ == "__main__":
    main()
