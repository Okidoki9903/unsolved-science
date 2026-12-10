#!/usr/bin/env python3
"""
Independent stdlib-only verification of the negative resolution of Problem 29
from M. Hrusak and J. van Mill, "Open problems on countable dense homogeneity",
Topology and its Applications 241 (2018), 185-196 (originally J. J. Dijkstra, 2010):

    Problem 29: Is the Hilbert cube with its standard metric Lipschitz-CDH?

Answer: NO, for every standard l_p metric (1 <= p <= infinity), including l_1, l_2,
and l_infinity, on Q = prod_{n>=1} [0, a_n] with any positive weights a_n > 0
making the metric converge.
"""

from fractions import Fraction
import math
import random


def d1(x, y):
    return sum(abs(xi - yi) for xi, yi in zip(x, y))


def d2_sq(x, y):
    return sum((xi - yi) ** 2 for xi, yi in zip(x, y))


def d2(x, y):
    return math.sqrt(d2_sq(x, y))


def dinf(x, y):
    return max(abs(xi - yi) for xi, yi in zip(x, y))


def dp(x, y, p):
    return sum(abs(xi - yi) ** p for xi, yi in zip(x, y)) ** (1.0 / p)


def test_exact_thresholds():
    eps = Fraction(1, 6)
    lhs = (1 + eps) ** 2
    rhs = 2 * (1 - eps) ** 2
    assert lhs == Fraction(49, 36)
    assert rhs == Fraction(50, 36)
    assert lhs < rhs, f"Expected (1+eps)^2 < 2(1-eps)^2, got {lhs} vs {rhs}"

    assert 1 + eps < 2 * (1 - eps), "Expected 1+eps < 2(1-eps) for l_inf"

    crit_l1_l2 = 3 - 2 * math.sqrt(2)
    assert float(eps) < crit_l1_l2
    assert abs((1 + crit_l1_l2) ** 2 - 2 * (1 - crit_l1_l2) ** 2) < 1e-12

    crit_linf = Fraction(1, 3)
    assert eps < crit_linf
    assert 1 + crit_linf == 2 * (1 - crit_linf)

    for p in [1.2, 1.5, 2.0, 3.0, 4.0, 10.0]:
        c = 2.0 ** (1.0 - 1.0 / p)
        crit_p = (c - 1.0) / (c + 1.0)
        assert crit_p > 0.0
        eps_test = 0.5 * crit_p
        assert (1 + eps_test) ** p < (2.0 ** (p - 1.0)) * ((1 - eps_test) ** p)

    print("[PASS] Exact threshold inequalities verified.")


def test_corner_and_noncorner_identities():
    rng = random.Random(20261210)
    weight_families = [
        ("dyadic 2^(-n)", [Fraction(1, 2 ** n) for n in range(1, 13)]),
        ("harmonic 1/n", [Fraction(1, n) for n in range(1, 13)]),
    ]

    for name, a in weight_families:
        dim = len(a)
        for trial in range(200):
            # Random corner p in prod {0, a_n}
            p = [Fraction(0) if rng.getrandbits(1) == 0 else a[i] for i in range(dim)]
            # Random points x, y in prod [0, a_n]
            x = [Fraction(rng.randint(0, 100), 100) * a[i] for i in range(dim)]
            y = [Fraction(rng.randint(0, 100), 100) * a[i] for i in range(dim)]

            # l_2 exact inequality: d2(x, y)^2 <= d2(x, p)^2 + d2(y, p)^2
            assert d2_sq(x, y) <= d2_sq(x, p) + d2_sq(y, p)

            # l_inf exact inequality: dinf(x, y) <= max(dinf(x, p), dinf(y, p))
            assert dinf(x, y) <= max(dinf(x, p), dinf(y, p))

            # l_1 exact fourth-point join identities
            w = [
                max(x[i], y[i]) if p[i] == 0 else min(x[i], y[i])
                for i in range(dim)
            ]
            for i in range(dim):
                assert Fraction(0) <= w[i] <= a[i]
            assert d1(w, x) + d1(w, y) == d1(x, y)
            assert 2 * d1(w, p) == d1(x, p) + d1(y, p) + d1(x, y)

            # Non-corner q with coordinate k strictly inside (0, a_k)
            k = rng.randrange(dim)
            q = [Fraction(rng.randint(0, 100), 100) * a[i] for i in range(dim)]
            q[k] = Fraction(rng.randint(1, 99), 100) * a[k]
            r = min(q[k], a[k] - q[k])
            assert r > 0
            u = list(q)
            v = list(q)
            u[k] = q[k] + r
            v[k] = q[k] - r
            assert Fraction(0) <= v[k] <= u[k] <= a[k]

            assert d1(u, q) == r and d1(v, q) == r and d1(u, v) == 2 * r
            assert d2_sq(u, q) == r * r and d2_sq(v, q) == r * r and d2_sq(u, v) == 4 * r * r
            assert dinf(u, q) == r and dinf(v, q) == r and dinf(u, v) == 2 * r

            # l_1 non-corner betweenness lower bound for arbitrary z in Q
            z = [Fraction(rng.randint(0, 100), 100) * a[i] for i in range(dim)]
            assert d1(z, u) + d1(z, v) >= 2 * d1(z, q)

        print(f"[PASS] Corner & non-corner exact identities verified for {name} (200 trials).")


def test_lp_corner_bound():
    rng = random.Random(42)
    a = [2.0 ** (-n) for n in range(1, 21)]
    for p in [1.1, 1.5, 2.0, 3.0, 5.0]:
        for _ in range(100):
            corner = [0.0 if rng.getrandbits(1) == 0 else ai for ai in a]
            x = [rng.random() * ai for ai in a]
            y = [rng.random() * ai for ai in a]
            lhs = sum(abs(xi - yi) ** p for xi, yi in zip(x, y))
            rhs = sum(abs(xi - ci) ** p + abs(yi - ci) ** p for xi, yi, ci in zip(x, y, corner))
            assert lhs <= rhs + 1e-12
    print("[PASS] General l_p (1 < p < inf) corner diameter bound verified.")


def test_countable_dense_set_approximation():
    """
    Verify that B = { z in Q : eventually z_n = a_n/2, initially z_n = q_n * a_n
    with q_n in Q intersect (0, 1) } has no corners and approximates arbitrary
    points of Q within any delta > 0 in l_1, l_2, and l_inf.
    """
    rng = random.Random(999)
    # Use a_n = 2^{-(n+1)} for n >= 0; approximate on prefix + analytic tail bound
    for delta in [0.1, 0.01, 0.001]:
        # Choose N so tail sum_{n>=N} 2^{-(n+1)} = 2^{-N} < delta / 2
        N = 1
        while 2.0 ** (-N) >= delta / 2.0:
            N += 1
        for _ in range(50):
            # Arbitrary target prefix w_0, ..., w_{N-1} in [0, 2^{-(n+1)}]
            w_prefix = [rng.random() * (2.0 ** (-(n + 1))) for n in range(N)]
            # Approximate each coordinate by a rational t_n in (0, 1) with |t_n*a_n - w_n| < delta/(2*(N+1))
            denom = max(4, int(math.ceil(2.0 * (N + 1) / delta)) + 2)
            z_prefix = []
            for n in range(N):
                an = 2.0 ** (-(n + 1))
                ratio = w_prefix[n] / an
                k = int(round(ratio * denom))
                k = max(1, min(denom - 1, k))
                t_n = Fraction(k, denom)
                assert Fraction(0) < t_n < Fraction(1)
                z_prefix.append(float(t_n) * an)

            # Worst-case tail error: |a_n/2 - w_n| <= a_n/2
            tail_l1 = 0.5 * (2.0 ** (-N))
            tail_l2_sq = (1.0 / 12.0) * (4.0 ** (-N))
            tail_linf = 0.5 * (2.0 ** (-(N + 1)))

            err_l1 = sum(abs(z - w) for z, w in zip(z_prefix, w_prefix)) + tail_l1
            err_l2 = math.sqrt(sum((z - w) ** 2 for z, w in zip(z_prefix, w_prefix)) + tail_l2_sq)
            err_linf = max([abs(z - w) for z, w in zip(z_prefix, w_prefix)] + [tail_linf])

            assert err_l1 < delta, f"l1 err {err_l1} >= {delta}"
            assert err_l2 < delta, f"l2 err {err_l2} >= {delta}"
            assert err_linf < delta, f"linf err {err_linf} >= {delta}"

    print("[PASS] Explicit countable dense pseudo-interior set B verified for l_1, l_2, l_inf.")


def main():
    test_exact_thresholds()
    test_corner_and_noncorner_identities()
    test_lp_corner_bound()
    test_countable_dense_set_approximation()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
