#!/usr/bin/env python3
"""Reproduce the orbit, Jacobians and spectral radii using rational arithmetic."""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Dual:
    """A value and a directional derivative, with infinitesimal square zero."""

    value: Q
    slope: Q = Q(0)

    def __add__(self, other):
        if not isinstance(other, Dual):
            other = Dual(Q(other))
        return Dual(self.value + other.value, self.slope + other.slope)

    def __sub__(self, other):
        return self + (-1 * other)

    def __mul__(self, other):
        if not isinstance(other, Dual):
            other = Dual(Q(other))
        return Dual(
            self.value * other.value,
            self.value * other.slope + self.slope * other.value,
        )

    def __pow__(self, power):
        result = Dual(Q(1))
        for _ in range(power):
            result *= self
        return result

    __rmul__ = __mul__


def f(x, y):
    return (
        Q(1, 2) * x - Q(7, 2) * x**3 + 2 * x**5 + (x + 1) * y,
        Q(1, 4) * x**2 * (x + 1) * (x - 1)**2,
    )


def iterate(point, k):
    for _ in range(k):
        point = f(*point)
    return point


def jacobian_of_iterate(point, k):
    x, y = map(Q, point)
    x_column = iterate((Dual(x, Q(1)), Dual(y)), k)
    y_column = iterate((Dual(x), Dual(y, Q(1))), k)
    return tuple((x_entry.slope, y_entry.slope) for x_entry, y_entry in zip(x_column, y_column))


def triangular_radius(matrix):
    (a, b), (c, d) = matrix
    assert b == 0 or c == 0
    return max(abs(a), abs(d))


def main():
    p, u, v = (0, 0), (-1, 0), (1, 0)
    assert f(*p) == p and f(*u) == v and f(*v) == u
    assert jacobian_of_iterate(p, 1) == ((Q(1, 2), 1), (0, 0))
    assert jacobian_of_iterate(u, 1) == ((0, 0), (1, 0))
    assert jacobian_of_iterate(v, 1) == ((0, 2), (0, 0))
    for n in range(16):
        odd = jacobian_of_iterate(u, 2 * n + 1)
        even = jacobian_of_iterate(u, 2 * n + 2)
        assert odd == ((0, 0), (2**n, 0))
        assert even == ((2**(n + 1), 0), (0, 0))
        assert triangular_radius(odd) == 0 < 1 <= triangular_radius(even)
        at_fixed = jacobian_of_iterate(p, n + 1)
        scaled = Q(1, 2)**(n + 1)
        assert at_fixed == ((scaled, 2 * scaled), (0, 0))
        assert triangular_radius(at_fixed) == scaled
    print("PASS: exact fixed point, two-cycle, all three Jacobians, and 16 odd-even failures")


if __name__ == "__main__":
    main()
