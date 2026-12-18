"""Exact verification of the p=3 orientation formula.

Claim (stocking, s=+1; harvesting s=-1 replaces h by -h):
  avg[h0,h1,h2] - avg[h0,h2,h1]
     = s * K^4 mu^2 (mu-1)^2 (h0-h1)(h1-h2)(h2-h0)
       / ( 3 * prod_{i<j} (g_i g_j - mu K^2) ),   g_i = K(mu+1) + s (mu-1) h_i.

Cycle points are computed EXACTLY in Q(sqrt(disc)): x_i = (lambda - D_i)/C_i,
lambda = (T + sqrt(disc))/2 the dominant eigenvalue of the monodromy, (C_i, D_i)
the lower row of the i-th rotated monodromy. Each x_i is also checked to be an
exact fixed point and the orbit to close exactly.
"""
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bh import product, avg


class Q:
    """a + b*sqrt(d) with Fraction a, b and fixed d."""
    def __init__(s, a, b, d):
        s.a, s.b, s.d = F(a), F(b), d

    def __add__(s, o):
        if not isinstance(o, Q):
            o = Q(o, 0, s.d)
        return Q(s.a + o.a, s.b + o.b, s.d)
    __radd__ = __add__

    def __sub__(s, o):
        if not isinstance(o, Q):
            o = Q(o, 0, s.d)
        return Q(s.a - o.a, s.b - o.b, s.d)

    def __mul__(s, o):
        if not isinstance(o, Q):
            o = Q(o, 0, s.d)
        return Q(s.a * o.a + s.b * o.b * s.d, s.a * o.b + s.b * o.a, s.d)
    __rmul__ = __mul__

    def inv(s):
        n = s.a * s.a - s.b * s.b * s.d
        return Q(s.a / n, -s.b / n, s.d)

    def __truediv__(s, o):
        if not isinstance(o, Q):
            return Q(s.a / F(o), s.b / F(o), s.d)
        return s * o.inv()

    def iszero(s):
        return s.a == 0 and s.b == 0


def exact_cycle(hs, mu, K, sgn):
    p = len(hs)
    P = product(hs, mu, K, sgn)
    T = P[0][0] + P[1][1]
    det = P[0][0] * P[1][1] - P[0][1] * P[1][0]
    disc = T * T - 4 * det
    lam = Q(T / F(2), F(1, 2), disc)
    pts = []
    for i in range(p):
        rot = hs[i:] + hs[:i]
        Pi = product(rot, mu, K, sgn)
        C, Dd = Pi[1][0], Pi[1][1]
        x = (lam - Dd) / C
        # exact fixed-point check: C x^2 + (D - A) x - B = 0
        assert (C * x * x + (Dd - Pi[0][0]) * x - Pi[0][1]).iszero()
        pts.append(x)
    # orbit closes: x_{i+1} = K mu x_i/(K+(mu-1)x_i) + s h_i
    for i in range(p):
        nxt = (K * mu * pts[i]) / (pts[i] * (mu - 1) + K) + sgn * hs[i]
        assert (nxt - pts[(i + 1) % p]).iszero()
    return pts, disc, T


def formula(hs, mu, K, sgn):
    h0, h1, h2 = hs
    g = [K * (mu + 1) + sgn * (mu - 1) * h for h in hs]
    den = 3
    for i, j in [(0, 1), (1, 2), (0, 2)]:
        den *= g[i] * g[j] - mu * K * K
    return sgn * F(K) ** 4 * mu ** 2 * (mu - 1) ** 2 * (h0 - h1) * (h1 - h2) * (h2 - h0) / den


def rnd(rng, lo, hi):
    return F(rng.randint(lo, hi), rng.randint(1, 12))


def main():
    rng = random.Random(20261130)
    n_ok = {1: 0, -1: 0}
    skipped = 0
    for trial in range(3000):
        sgn = 1 if trial % 2 == 0 else -1
        mu = 1 + F(rng.randint(1, 60), rng.randint(1, 10))
        K = F(rng.randint(1, 50), rng.randint(1, 5))
        hs = [rnd(rng, 0, 40) for _ in range(3)]
        if sgn < 0:
            hs = [h * K / 20 for h in hs]   # keep harvests moderate so a positive cycle often exists
        A = exact_cycle(hs, mu, K, sgn)
        B = exact_cycle([hs[0], hs[2], hs[1]], mu, K, sgn)
        if A[1] <= 0 or A[2] <= 0:
            skipped += 1            # no real attracting cycle with lambda = dominant root
            continue
        ptsA, ptsB = A[0], B[0]
        dA = sum(ptsA, Q(0, 0, A[1])) / 3
        dB = sum(ptsB, Q(0, 0, B[1])) / 3
        assert A[1] == B[1] and A[2] == B[2], "trace/disc differ between orientations"
        diff = dA - dB
        assert diff.b == 0, "irrational part did not cancel"
        assert diff.a == formula(hs, mu, K, sgn), (hs, mu, K, sgn, diff.a)
        # cross-check against the independent 80-digit computation in bh.py
        fa = avg(hs, mu, K, sgn) - avg([hs[0], hs[2], hs[1]], mu, K, sgn)
        fl = float(diff.a)
        assert abs(float(fa) - fl) <= 1e-30 + 1e-20 * abs(fl)
        n_ok[sgn] += 1
    # the paper's example, exactly
    for h in [F(1, 3), F(1), F(7, 2), F(10)]:
        f = formula([F(1), F(2), 2 + h], F(2), F(3), 1)
        assert f == F(27) * h * (h + 1) / (46 * (11 * h + 103) * (5 * h + 46))
    print("exact checks passed: stocking", n_ok[1], "harvesting", n_ok[-1], "skipped(no real cycle)", skipped)


if __name__ == "__main__":
    main()
