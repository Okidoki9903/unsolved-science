"""Exact Schur-Cohn test: do all zeros of an integer polynomial p lie in the open disc |q| < R (R rational)?"""
import math
from fractions import Fraction as Fr


def _primitive(f):
    """Divide by the positive content (gcd of numerators over lcm of denominators). Zeros are unchanged."""
    num = 0; den = 1
    for c in f:
        num = math.gcd(num, c.numerator); den = den * c.denominator // math.gcd(den, c.denominator)
    if num == 0:
        return f
    return [c * den / num for c in f]


def schur_stable(coeffs):
    """coeffs low-degree first, real (Fraction/int). True iff all zeros in |z| < 1 (Cohn's recursion, exact).
    f Schur-stable  <=>  |a_0| < |a_d|  and  h Schur-stable, where a_d f - a_0 f* = z h, f*(z) = z^d f(1/z)."""
    f = [Fr(c) for c in coeffs]
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    while len(f) > 1:
        d = len(f) - 1
        a0, ad = f[0], f[-1]
        if not abs(a0) < abs(ad):
            return False
        g = [ad * f[k] - a0 * f[d - k] for k in range(d + 1)]   # g[0] = 0, g[d] = ad^2 - a0^2 > 0
        f = _primitive(g[1:])                                     # positive rescaling: same zeros, same tests
    return True


def roots_in_disc(coeffs, R):
    R = Fr(R)
    return schur_stable([Fr(c) * R ** k for k, c in enumerate(coeffs)])
