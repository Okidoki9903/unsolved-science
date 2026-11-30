"""Exact, independent moment computations for the exponential and simplex examples."""

from fractions import Fraction as Q
from math import comb, factorial


def inclusion_exclusion(n, expected_intersection):
    return sum(
        (-1) ** (k + 1) * comb(n, k) * expected_intersection(k)
        for k in range(1, n + 1)
    )


def exponential_pair_max_second(n):
    # 2 ∫ t e^(-kt)(1+t)^k dt for one k-fold survival intersection.
    return 2 * inclusion_exclusion(
        n,
        lambda k: sum(
            Q(comb(k, j) * factorial(j + 1), k ** (j + 2))
            for j in range(k + 1)
        ),
    )


def simplex_pair_max_second(n):
    # Integrate the k-fold translated simplex directly.
    # The shifted product has j coordinate factors among the k shifts.
    def one_intersection(k):
        return sum(
            Q(
                comb(k, j) * factorial(2 * n) * factorial(k - j + 1),
                factorial(2 * n + 2) * k ** (k - j + 2),
            )
            for j in range(k + 1)
        )

    return 2 * inclusion_exclusion(n, one_intersection)


def exponential_individual_max_second(m):
    return 2 * inclusion_exclusion(m, lambda k: Q(1, k * k))


def harmonic(m):
    return sum(Q(1, k) for k in range(1, m + 1))


def main():
    for n in range(1, 33):
        m = 2 * n
        scale = (m + 1) * (m + 2)
        exponential = exponential_pair_max_second(n)
        simplex = simplex_pair_max_second(n)
        individual = exponential_individual_max_second(m)
        h = harmonic(m)
        assert simplex * scale == exponential
        assert individual == h * h + sum(Q(1, k * k) for k in range(1, m + 1))
        assert exponential >= individual >= h * h

        # Pair projection has conditional second moment t²/6, and global
        # simplex covariance has largest eigenvalue 1/scale.
        simplex_ratio = simplex / 6 * scale
        assert simplex_ratio == exponential / 6
        if n in {1, 2, 4, 8, 16, 32}:
            print(f"{m:2d} dimensions: certified ratio ≥ {float(simplex_ratio):.5f}")

    # Integer harmonic certificates for arbitrary requested bounds are described
    # in the manuscript: each doubling of m adds at least 1/2 to H_m.
    for k in range(10):
        assert harmonic(2 ** (k + 1)) - harmonic(2**k) >= Q(1, 2)
    print("32 exact distribution comparisons and 10 dyadic checks passed.")


if __name__ == "__main__":
    main()
