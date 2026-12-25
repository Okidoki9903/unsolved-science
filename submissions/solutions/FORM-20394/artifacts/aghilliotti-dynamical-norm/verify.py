"""Exact certificate for Akiyama's Dynamical Norm Conjecture counterexample."""
from fractions import Fraction


PREFIX = (473, 224, 472)
PERIOD = (0, 0, 472, 472, 0, 0, 470, 0, 0, 472, 472, 467, 329, 0, 0)
# Polynomials use increasing-degree order.
FACTOR = (2, -2, 2, -1, 1)
COFACTOR = (236, 348, 184, -280, -644, -682, -270, 230,
            246, 222, 226, -224, -698, -472, 1)


def product(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return coefficients


def subtract(left, right):
    result = list(left) + [0] * max(0, len(right) - len(left))
    for i, value in enumerate(right):
        result[i] -= value
    return result


def evaluate(coefficients, point):
    result = 0
    for coefficient in reversed(coefficients):
        result = point * result + coefficient
    return result


def trim_mod(coefficients, prime):
    values = [value % prime for value in coefficients]
    while values and values[-1] == 0:
        values.pop()
    return values


def remainder_mod(dividend, divisor, prime):
    dividend = trim_mod(dividend, prime)
    divisor = trim_mod(divisor, prime)
    inverse_leading = pow(divisor[-1], -1, prime)
    while len(dividend) >= len(divisor):
        shift = len(dividend) - len(divisor)
        leading_multiple = inverse_leading * dividend[-1] % prime
        for index, coefficient in enumerate(divisor):
            dividend[index + shift] = (
                dividend[index + shift] - leading_multiple * coefficient
            ) % prime
        dividend = trim_mod(dividend, prime)
    return dividend


def gcd_mod(left, right, prime):
    right = trim_mod(right, prime)
    while right:
        left, right = right, remainder_mod(left, right, prime)
    return trim_mod(left, prime)


def assert_irreducible_cofactor():
    # Rabin's criterion for degree 14 over F_5. The prime divisors of 14 are 2 and 7.
    prime = 5
    variable = [0, 1]
    image = variable
    for degree in range(1, 15):
        fifth = [1]
        for _ in range(prime):
            fifth = remainder_mod(product(fifth, image), COFACTOR, prime)
        image = fifth
        if degree in (2, 7):
            assert len(gcd_mod(COFACTOR, subtract(image, variable), prime)) == 1
    assert image == variable
    assert COFACTOR[-1] == 1


def verify():
    m, length = len(PREFIX), len(PERIOD)
    word = PREFIX + PERIOD
    full_remainder = [-value for value in reversed(word)] + [1]
    prefix_remainder = [-value for value in reversed(PREFIX)] + [1]
    parry_polynomial = subtract(full_remainder, prefix_remainder)
    assert parry_polynomial == product(FACTOR, COFACTOR)
    # FACTOR(x) = x^3 (x-1) + 2 x (x-1) + 2 > 0 for x > 1.
    assert FACTOR == (2, -2, 2, -1, 1)
    assert_irreducible_cofactor()

    lo, hi = Fraction(PREFIX[0]), Fraction(PREFIX[0] + 1)
    assert 1 < lo and evaluate(parry_polynomial, lo) < 0 < evaluate(parry_polynomial, hi)
    # Every step preserves a strict sign-changing bracket, hence a real root in (lo, hi).
    for _ in range(200):
        midpoint = (lo + hi) / 2
        value = evaluate(parry_polynomial, midpoint)
        assert value
        if value < 0:
            lo = midpoint
        else:
            hi = midpoint

    # Exact enclosures for every greedy remainder. Each floor is forced by 0 < r < 1.
    remainder_lo = remainder_hi = Fraction(1)
    for digit in word:
        assert digit >= 0
        remainder_lo = lo * remainder_lo - digit
        remainder_hi = hi * remainder_hi - digit
        assert 0 < remainder_lo <= remainder_hi < 1

    # r_{m+length}-r_m = P(beta) = 0, so the certified state recurs exactly.
    for shift in range(1, length):
        assert any(PERIOD[i] != PERIOD[(i + shift) % length] for i in range(length))
    assert PREFIX[-1] != PERIOD[-1]
    dynamical_norm = abs(PREFIX[-1] - PERIOD[-1])
    algebraic_norm = abs(COFACTOR[0])
    assert parry_polynomial[0] == PREFIX[-1] - PERIOD[-1]
    assert dynamical_norm == 472 and algebraic_norm == 236
    print(f"Certified greedy preperiod {m}, period {length}.")
    print(f"Dynamical norm {dynamical_norm} differs from algebraic norm {algebraic_norm}.")


if __name__ == "__main__":
    verify()
