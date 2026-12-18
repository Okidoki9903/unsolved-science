"""Exact arithmetic for the finite large-loop counterexample.

Binkowski's Theorem 8 supplies a uniform K9,9 loss on the stated tree
superlevel set. This independent replay checks the high-girth anchor,
a strict tree lower bound, and the rational mixing inequality.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import factorial


GRID = 10**60


def lower(value):
    return Q((value * GRID).__floor__(), GRID)


def upper(value):
    return Q((value * GRID).__ceil__(), GRID)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    @staticmethod
    def exact(x):
        if isinstance(x, Interval):
            return x
        return Interval(Q(x), Q(x))

    def __add__(self, other):
        other = Interval.exact(other)
        return Interval(lower(self.lo + other.lo), upper(self.hi + other.hi))

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-Interval.exact(other))

    def __rsub__(self, other):
        return Interval.exact(other) - self

    def __mul__(self, other):
        other = Interval.exact(other)
        candidates = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(lower(min(candidates)), upper(max(candidates)))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        value = Interval.exact(1)
        for _ in range(exponent):
            value = value * self
        return value


def dyadic(hexadecimal):
    negative = hexadecimal.startswith("-")
    mantissa, exp = hexadecimal.lstrip("-").split("p")
    whole, fractional = mantissa.removeprefix("0x").split(".")
    significand = int(whole + fractional, 16)
    return (-1 if negative else 1) * significand * Q(2) ** (int(exp) - 4 * len(fractional))


def trig(x, sine):
    odd = int(sine)
    center = sum(
        (-1) ** j * x ** (2*j+odd) / factorial(2*j+odd)
        for j in range(40)
    )
    # Use the degree-80 Taylor polynomial for sine (highest nonzero degree 79)
    # and the degree-79 polynomial for cosine. The next nonzero remainder
    # bound is exact since each derivative of sine or cosine has |·|≤1.
    order = 81 if sine else 80
    error = abs(x) ** order / factorial(order)
    return Interval(lower(center - error), upper(center + error))


def multiply_complex(a, b):
    real, imag = a
    c, d = b
    return real*c-imag*d, real*d+imag*c


def tree_interval(angles):
    b1, g1, b2, g2 = angles
    r, t = trig(2*b1, False), trig(2*b1, True)
    c, s = trig(2*b2, False), trig(2*b2, True)
    y, z = trig(g1, False), trig(g1, True)
    m, n = trig(g2, False), trig(g2, True)

    v = y**8*z
    A = (m*y-n*r*z)**8
    B = (m*y+n*r*z)**8
    P = (Interval.exact(1), Interval.exact(0))
    for _ in range(8):
        P = multiply_complex(P, (m,n*t*v))
    real, imag = P

    kappa = 2*real*((1+r)*A-(1-r)*B)
    alpha = (1+r)*(-m*r*z-n*y)*A + (1-r)*(m*r*z-n*y)*B
    alpha = alpha + 2*t*(m*t*v*real-n*imag)
    return Q(1,2)+c*c*r*t*v-Q(1,2)*c*s*alpha-Q(1,4)*s*s*t*z*kappa


def anchor_check():
    # Point (x,y) and line (a,b), with y=ax+b in F_11. Nine allowed shifts.
    points = [(x,y) for x in range(11) for y in range(11)]
    lines = [(a,b) for a in range(11) for b in range(11)]
    near = {
        (x,y): {(a,b) for a,b in lines if (y-a*x-b) % 11 == 0 and (a-x) % 11 < 9}
        for x,y in points
    }
    assert all(len(z) == 9 for z in near.values())
    assert all(sum(l in neighbors for neighbors in near.values()) == 9 for l in lines)
    assert all(len(near[p] & near[q]) <= 1 for p,q in combinations(points,2))
    return sum(map(len, near.values()))


def main():
    b = dyadic("0x1.473bb99c3c5eap-1")
    paper_decimal = Q("0.6391275408952286")
    threshold = Q("0.6391275408952287")
    assert threshold > max(b, paper_decimal)
    angles = [dyadic(x) for x in (
        "-0x1.04f3d4e04111ap-1", "-0x1.0b184cde2ef9ap-2",
        "-0x1.6f1f7f7dd666ep+1", "0x1.56f3f40791132p+1",
    )]
    f = tree_interval(angles)
    assert f.lo > Q("0.63912754089522875")
    edges = anchor_check()
    assert edges == 1089
    copies = 10**15
    epsilon = Q(81, 81+edges*copies)
    assert threshold+epsilon*(1-threshold) < f.lo
    print("Exact lower bound:", f.lo)
    print("Anchor graph edges:", edges, "and no cycle shorter than 6.")
    print("Verified outside-superlevel and explicit rational mixture bounds.")


if __name__ == "__main__":
    main()
