"""Exact common-resource balance for instantaneous Monod growth curves."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import prod


@dataclass(frozen=True)
class Curve:
    name: str
    k: F
    mu: F

    def growth(self, resource):
        return self.mu * resource / (self.k + resource)


def weighted_moments(curves, losses):
    """Moments of dP(x)/product(x+K_i), from the pole residues."""
    poles = [c.k for c in curves]
    if len(set(poles)) != len(poles):
        raise ValueError("Combine coincident half-saturations before forming moments")
    residues = [
        (1 - loss / c.mu) / c.k / prod(k - c.k for k in poles if k != c.k)
        for c, loss in zip(curves, losses, strict=True)
    ]
    n = len(curves)
    return [
        F(j == n) + sum(a * (-k) ** j for a, k in zip(residues, poles))
        for j in range(n + 1)
    ]


def localizing(moments, coefficients, size):
    return [
        [
            sum(c * moments[i + j + d] for d, c in enumerate(coefficients))
            for j in range(size)
        ]
        for i in range(size)
    ]


def constraints(moments, lower, upper):
    n = len(moments) - 1
    h = n // 2
    if n % 2:
        return [
            ("x-L", localizing(moments, [-lower, 1], h + 1)),
            ("U-x", localizing(moments, [upper, -1], h + 1)),
        ]
    return [
        ("one", localizing(moments, [1], h + 1)),
        ("(x-L)(U-x)", localizing(moments, [-lower * upper, lower + upper, -1], h)),
    ]


def determinant(matrix):
    """Exact Gaussian elimination with row swaps."""
    a = [row.copy() for row in matrix]
    value = F(1)
    for j in range(len(a)):
        r = next((i for i in range(j, len(a)) if a[i][j]), None)
        if r is None:
            return F(0)
        if r != j:
            a[j], a[r] = a[r], a[j]
            value = -value
        pivot = a[j][j]
        value *= pivot
        for i in range(j + 1, len(a)):
            factor = a[i][j] / pivot
            for k in range(j + 1, len(a)):
                a[i][k] -= factor * a[j][k]
    return value


def first_negative(matrices):
    for factor, matrix in matrices:
        for size in range(1, len(matrix) + 1):
            for indices in combinations(range(len(matrix)), size):
                minor = determinant([[matrix[i][j] for j in indices] for i in indices])
                if minor < 0:
                    return factor, indices, minor
    return None


def test_balance(curves, losses, lower, upper):
    """Return a feasibility verdict and, on failure, an exact contradiction."""
    if lower < 0 or lower > upper or not curves or len(losses) != len(curves):
        raise ValueError("Invalid support or curve count")
    by_k = {}
    for c, d in zip(curves, losses):
        if c.k <= 0 or c.mu <= 0:
            raise ValueError("Positive Monod parameters required")
        if c.k in by_k and by_k[c.k][1] / by_k[c.k][0].mu != d / c.mu:
            return False, ("equal poles with different normalized losses", (), F(-1))
        by_k[c.k] = (c, d)
    distinct, d = zip(*by_k.values())
    m = weighted_moments(distinct, d)
    if lower == upper:
        for c, loss in zip(distinct, d):
            if c.growth(lower) != loss:
                return False, (
                    "single resource level",
                    (),
                    -abs(c.growth(lower) - loss),
                )
        return True, None
    failure = first_negative(constraints(m, lower, upper))
    return failure is None, failure
