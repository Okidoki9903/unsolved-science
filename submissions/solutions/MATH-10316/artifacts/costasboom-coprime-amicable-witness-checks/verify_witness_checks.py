"""Reproduce the exact witness checks proposed in the MATH-10316 audit."""

from math import gcd, isqrt


def aliquot_sum(n):
    """Sum the positive proper divisors of a positive integer."""
    total = 0
    for divisor in range(1, isqrt(n) + 1):
        quotient, remainder = divmod(n, divisor)
        if remainder:
            continue
        if divisor < n:
            total += divisor
        if divisor < quotient < n:
            total += quotient
    return total


def is_witness(m, n):
    return (
        1 <= m < n
        and gcd(m, n) == 1
        and aliquot_sum(m) == n
        and aliquot_sum(n) == m
    )


def main():
    cases = {
        (220, 284): (284, 220, 4),  # Mutual divisor sums, shared factor.
        (7, 8): (1, 7, 1),        # Coprime, one equality holds.
        (14, 15): (10, 9, 1),     # Coprime, equal total divisor sums.
        (6, 6): (6, 6, 6),        # A fixed point of the aliquot map.
    }
    for (m, n), expected in cases.items():
        actual = (aliquot_sum(m), aliquot_sum(n), gcd(m, n))
        if actual != expected or is_witness(m, n):
            raise SystemExit(f"Unexpected result for {(m, n)}: {actual}")
        print(f"{m}, {n}: s(m), s(n), gcd(m, n) = {actual}")

    bound = 10_000
    sums = [0] * (bound + 1)
    for divisor in range(1, bound // 2 + 1):
        for multiple in range(2 * divisor, bound + 1, divisor):
            sums[multiple] += divisor
    pairs = []
    for m in range(1, bound + 1):
        if sums[m] != aliquot_sum(m):
            raise SystemExit(f"Divisor sums disagree at {m}")
        n = sums[m]
        if m < n <= bound and sums[n] == m:
            pairs.append((m, n))
    expected_pairs = [(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)]
    if pairs != expected_pairs or any(is_witness(m, n) for m, n in pairs):
        raise SystemExit(f"Unexpected bounded search result: {pairs}")
    print(f"1 <= m < n <= {bound}: {len(pairs)} amicable pairs, 0 coprime pairs.")


if __name__ == "__main__":
    main()
