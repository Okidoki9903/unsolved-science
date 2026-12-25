#!/usr/bin/env python3
"""Reproduce finite-ratio and asymptotic controls for Welch's two-sided test."""

import math

from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import beta, digamma, ndtr, stdtr, stdtrit
from scipy.stats import chi


EULER_GAMMA = 0.5772156649015328606


def sign_function(theta):
    adjustment = quad(
        lambda x: math.log(math.sin(x) / x), 0, theta, epsabs=2e-14
    )[0]
    return theta * (math.log(2 * theta) - 1) + adjustment + 3 * math.sin(2 * theta) / 8


def leading_coefficient(alpha):
    theta = math.pi * alpha / 2
    return -2 * sign_function(theta) / (math.pi * math.sin(theta) ** 2)


def welch_df(first, second, d):
    return (first + second) ** 2 / (first**2 + second**2 / d)


def beta_excess(alpha, p, d):
    """Integrate over the angle whose squared sine is Beta(1/2,d/2)."""
    endpoint = 1 / math.tan(math.pi * alpha / 2)
    normalizer = 2 / beta(0.5, d / 2)

    def integrand(angle):
        sine, cosine = math.sin(angle), math.cos(angle)
        first = (1 - p) * sine**2
        second = p * cosine**2 / d
        cutoff = -stdtrit(welch_df(first, second, d), alpha / 2)
        limit = stdtr(d + 1, -math.sqrt(d + 1) * sine * endpoint)
        tail = stdtr(d + 1, -math.sqrt((d + 1) * (first + second)) * cutoff)
        return 2 * normalizer * cosine ** (d - 1) * (tail - limit)

    transition = math.atan(math.sqrt(p / (d * (1 - p))))
    points = sorted({transition / 10, transition, min(10 * transition, 1.5),
                     min(100 * transition, 1.55)})
    return quad(integrand, 0, math.pi / 2, points=points,
                epsabs=5e-15, epsrel=1e-9, limit=250)[0]


def direct_probability(alpha, p, d):
    """Independently integrate over the square roots of the two chi-squares."""
    def average_over_first(y_root):
        second = p * y_root**2 / d

        def integrand(x_root):
            first = (1 - p) * x_root**2
            cutoff = -stdtrit(welch_df(first, second, d), alpha / 2)
            probability = 2 * ndtr(-math.sqrt(first + second) * cutoff)
            density = math.sqrt(2 / math.pi) * math.exp(-x_root**2 / 2)
            return density * probability

        conditional = quad(integrand, 0, math.inf, epsabs=2e-10)[0]
        return chi.pdf(y_root, d) * conditional

    return quad(average_over_first, 0, math.inf, epsabs=2e-10)[0]


def second_coefficient(alpha, d):
    c = 1 / math.tan(math.pi * alpha / 2)
    lam = (1 + c * c) / 2
    leading = leading_coefficient(alpha)
    slope = -math.pi * leading

    def critical(df):
        return brentq(lambda x: stdtr(df, -x) - alpha / 2, 0, 1.01 * c,
                      xtol=2e-14)

    def near_integrand(a):
        h = math.sqrt(1 + a) * critical(welch_df(1, a, d))
        return (h - c - slope * a) / a**2

    def far_integrand(v):
        # v = 1/sqrt(a) makes the integral over a >= 1 regular at infinity.
        return 2 * (math.sqrt(1 + v * v) * critical(welch_df(v * v, 1, d)) - v * c)

    cut = 1e-4
    near_values = [quad(near_integrand, cut / divisor, 1, epsabs=2e-8)[0]
                   for divisor in (1, 2, 4)]
    # Extrapolate to cut = 0 using the smoothness of near_integrand there.
    near = (near_values[0] - 6 * near_values[1] + 8 * near_values[2]) / 3
    far = quad(far_integrand, 0, 1, epsabs=2e-10)[0]
    log_moment = digamma(d / 2 + 1) - math.log(d / 2)
    return (leading * (-EULER_GAMMA - math.log(lam) - log_moment)
            - (near + far) / math.pi + c / (2 * math.pi * lam))


def main():
    root = 2 * brentq(sign_function, 0.52, 1.55, xtol=5e-15) / math.pi
    assert abs(root - 0.728373439202051) < 1e-12
    assert abs(leading_coefficient(0.05) - 17.0929482692492) < 2e-11
    assert leading_coefficient(0.5) > 0 > leading_coefficient(0.8)
    print(f"Nominal sign transition: {root:.15f}")

    for alpha, p, d in [(0.05, 0.1, 1), (0.05, 0.01, 4),
                        (0.05, 0.1, 19), (0.8, 0.01, 4)]:
        beta_probability = alpha + beta_excess(alpha, p, d)
        direct = direct_probability(alpha, p, d)
        assert abs(beta_probability - direct) < 2e-8, (alpha, p, d, beta_probability, direct)
        print(f"alpha={alpha} p={p} m={d + 1}: independent P={direct:.12f}")

    for alpha in (0.05, 0.5, root, 0.8):
        leading = leading_coefficient(alpha)
        for d in (1, 4, 19):
            second = second_coefficient(alpha, d)
            errors = [abs(beta_excess(alpha, p, d) / p - leading * math.log(1 / p) - second)
                      for p in (1e-5, 1e-8)]
            assert errors[1] < errors[0] and errors[1] < 0.006, (alpha, d, errors)
            print(f"alpha={alpha:.12f} m={d + 1}: K={leading:.9f}, D={second:.9f}, "
                  f"scaled errors={errors[0]:.4g}, {errors[1]:.4g}")

    for d in (1, 4, 19):
        probabilities = [0.05 + beta_excess(0.05, p, d) for p in (0.1, 0.01)]
        print(f"m={d + 1}: 5% test rejects with probabilities "
              f"{probabilities[0]:.9f} and {probabilities[1]:.9f}")


if __name__ == "__main__":
    main()
