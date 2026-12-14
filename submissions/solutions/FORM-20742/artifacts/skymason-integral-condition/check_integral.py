"""Exact regression checks for Theorem 2.1, case 2, with alpha = beta = 1."""

from fractions import Fraction


def integral(coefficients):
    """Integral on [0, 1] of a polynomial in increasing order of degree."""
    return sum(Fraction(c, degree + 1) for degree, c in enumerate(coefficients))


def constant_case(c, exponent):
    # For c >= 1 the pointwise inequality t <= c proves the entire tail test.
    if c < 1:
        raise ValueError("This certificate uses c >= 1")
    lhs = integral([c * c])
    moment = integral([0, c])
    return lhs, moment**exponent


def main():
    assert integral([0, 0, 1]) == Fraction(1, 3) <= 1
    assert constant_case(4, 4) == (16, 16)
    lhs, rhs = constant_case(10, 4)
    assert (lhs, rhs) == (100, 625) and lhs < rhs
    print(f"At c=10 and lambda=4: LHS={lhs}, RHS={rhs}, shortfall={rhs-lhs}.")
    print("At c=4 and lambda=4 there is equality. See the proof for all real exponents.")


if __name__ == "__main__":
    main()
