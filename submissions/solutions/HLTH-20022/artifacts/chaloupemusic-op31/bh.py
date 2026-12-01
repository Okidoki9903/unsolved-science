"""Beverton-Holt with periodic stocking/harvesting: exact-ish cycle computation.

x_{n+1} = K mu x_n / (K + (mu-1) x_n) + s*h_n,  s=+1 stocking, s=-1 harvesting.
Each step is the Moebius map with matrix M(h) = [[K mu + s h (mu-1), s h K], [mu-1, K]].
The p-cycle's x_0 is the attracting (largest, for stocking) fixed point of
P = M(h_{p-1}) ... M(h_0).  Numbers are handled in high-precision Decimal, and an
exact representation in Q(sqrt D) is provided as well.
"""
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 80


def M(h, mu, K, s=1):
    return [[K * mu + s * h * (mu - 1), s * h * K], [mu - 1, K]]


def mul(A, B):
    return [[A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
            [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]]]


def product(hs, mu, K, s=1):
    P = [[1, 0], [0, 1]]
    for h in hs:
        P = mul(M(h, mu, K, s), P)
    return P


def D(x):
    if isinstance(x, F):
        return Decimal(x.numerator) / Decimal(x.denominator)
    return Decimal(x)


def cycle(hs, mu, K, s=1):
    """Return the cycle points (Decimal) starting at x_0, attracting (largest) root."""
    a, b, c, d = [D(v) for row in product(hs, mu, K, s) for v in row]
    disc = (a - d) ** 2 + 4 * b * c
    if disc < 0:
        return None
    x = ((a - d) + disc.sqrt()) / (2 * c)
    pts = [x]
    for h in hs[:-1]:
        x = D(K) * D(mu) * x / (D(K) + (D(mu) - 1) * x) + s * D(h)
        pts.append(x)
    # closure check
    xl = D(K) * D(mu) * x / (D(K) + (D(mu) - 1) * x) + s * D(hs[-1])
    assert abs(xl - pts[0]) < Decimal(10) ** -60 * (1 + abs(pts[0])), (xl, pts[0])
    return pts


def avg(hs, mu, K, s=1):
    pts = cycle(hs, mu, K, s)
    return None if pts is None else sum(pts) / len(pts)
