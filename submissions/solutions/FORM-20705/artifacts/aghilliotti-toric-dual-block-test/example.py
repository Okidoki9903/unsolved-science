"""Replay a rational Hankel matrix rejected by the seven-coordinate toric core."""
from fractions import Fraction
from itertools import product


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def moments(exponent):
    if any(x % 2 for x in exponent):
        return Fraction(0)
    a, b, c = (x // 2 for x in exponent)
    # Symmetric under interchange of the first and last variables.
    return {
        (3, 0, 0): Fraction(2000),
        (2, 1, 0): Fraction(40),
        (2, 0, 1): Fraction(1, 2),
        (1, 2, 0): Fraction(3),
        (1, 1, 1): Fraction(1),
        (0, 3, 0): Fraction(1, 2),
    }[max((a, b, c), (c, b, a))]


def positive_pivots(matrix):
    """Exact successive Schur complements, with no pivoting needed for a PD matrix."""
    remainder = [row[:] for row in matrix]
    pivots = []
    while remainder:
        pivot = remainder[0][0]
        assert pivot > 0
        pivots.append(pivot)
        remainder = [
            [row[j] - row[0] * remainder[0][j] / pivot for j in range(1, len(remainder))]
            for row in remainder[1:]
        ]
    return pivots


def main():
    monomials = sorted((a for a in product(range(4), repeat=3) if sum(a) == 3), reverse=True)
    matrix = [[moments(add(a, b)) for b in monomials] for a in monomials]
    pivots = positive_pivots(matrix)
    i, j, k, l = 2, 5, 6, 4
    # u_i*u_j*u_k = u_l^3 on the toric core, by equality of monomial exponents.
    assert max(i, j, k, l) < 7
    assert add(add(monomials[i], monomials[j]), monomials[k]) == tuple(3 * a for a in monomials[l])
    # AM–GM forces the tested expression to be nonnegative in every atom, hence every sum.
    value = matrix[i][i] + matrix[j][j] + matrix[k][k] - 3 * matrix[l][l]
    assert value == Fraction(-3, 2)
    print("Positive exact pivots:", ", ".join(map(str, pivots)))
    print("Core atom obstruction:", value)


if __name__ == "__main__":
    main()
