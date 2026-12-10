#!/usr/bin/env python3
"""
Independent stdlib-only exact rational verification of the disproof of
Conjecture 3.1 (and resolution of Question 13) in Bao-Hanany-He-Hirst,
"Some Open Questions in Quiver Gauge Theory" (arXiv:2108.05167).
"""

from fractions import Fraction
import math
import random


def det2(u, v):
    return u[0] * v[1] - u[1] * v[0]


def dot2(u, v):
    return u[0] * v[0] + u[1] * v[1]


U16 = [
    (1, 0), (2, 1), (1, 1), (1, 2),
    (0, 1), (-1, 2), (-1, 1), (-2, 1),
    (-1, 0), (-2, -1), (-1, -1), (-1, -2),
    (0, -1), (1, -2), (1, -1), (2, -1),
]

V16_BASE = [
    (-9, 1), (-9, -1), (-7, -5), (-5, -7),
    (-1, -9), (1, -9), (5, -7), (7, -5),
    (9, -1), (9, 1), (7, 5), (5, 7),
    (1, 9), (-1, 9), (-5, 7), (-7, 5),
]

H16_BASE = [9, 19, 12, 19] * 4
A16 = [-4, -1, -3, -1] * 4


def msy_volume_16(s, xi):
    """Exact Martelli-Sparks-Yau volume function V(xi) for s * Delta_16."""
    total = Fraction(0)
    r = 16
    for k in range(r):
        k2 = (k + 1) % r
        d1 = Fraction(H16_BASE[k] * s) + U16[k][0] * xi[0] + U16[k][1] * xi[1]
        d2 = Fraction(H16_BASE[k2] * s) + U16[k2][0] * xi[0] + U16[k2][1] * xi[1]
        assert d1 > 0 and d2 > 0, "Point not in strict interior"
        total += Fraction(det2(U16[k], U16[k2])) / (d1 * d2)
    return total / 27


def verify_delta16_family():
    r = 16
    # 1. Smoothness of inner normal fan
    for k in range(r):
        assert det2(U16[k], U16[(k + 1) % r]) == 1

    # 2. Self-intersection relations u_{k-1} + u_{k+1} + a_k * u_k = 0
    for k in range(r):
        um, uk, up = U16[(k - 1) % r], U16[k], U16[(k + 1) % r]
        ak = A16[k]
        assert um[0] + up[0] + ak * uk[0] == 0
        assert um[1] + up[1] + ak * uk[1] == 0

    chi = r
    c1_sq = sum(A16) + 2 * r
    assert chi == 16 and c1_sq == -4 and c1_sq + chi == 12

    # 3. Verify scaled family s * Delta_16
    rng = random.Random(21806)
    for s in (1, 2, 3, 5, 10):
        verts = [(x * s, y * s) for (x, y) in V16_BASE]
        hs = [h * s for h in H16_BASE]
        # Inner normal fan property
        for k in range(r):
            assert hs[k] > 0
            assert dot2(U16[k], verts[k]) == -hs[k]
            assert dot2(U16[k], verts[(k + 1) % r]) == -hs[k]
            for j in range(r):
                if j != k and j != (k + 1) % r:
                    assert dot2(U16[k], verts[j]) > -hs[k]

        # Normalized area A = 2 * vol(s * Delta_16)
        area2 = sum(det2(verts[k], verts[(k + 1) % r]) for k in range(r))
        assert area2 == 472 * s * s

        # Polar dual volume & exact V_{3,min}
        w = [(Fraction(-U16[k][0], hs[k]), Fraction(-U16[k][1], hs[k])) for k in range(r)]
        dual_area = sum(det2(w[k], w[(k + 1) % r]) for k in range(r)) / 2
        assert dual_area == Fraction(7, 171 * s * s)
        vmin = Fraction(2, 27) * dual_area
        assert vmin == Fraction(14, 4617 * s * s)
        assert msy_volume_16(s, (Fraction(0), Fraction(0))) == vmin

        # Sample interior points and verify V(xi) > V(0) for xi != 0
        for _ in range(40):
            x = Fraction(rng.randint(-4 * s, 4 * s), 10)
            y = Fraction(rng.randint(-4 * s, 4 * s), 10)
            if x == 0 and y == 0:
                continue
            val = msy_volume_16(s, (x, y))
            assert val > vmin

        # Disproof of Conjecture 3.1 upper bound (for any m3 > 0) and lower bound
        assert vmin > 0 and c1_sq < 0
        assert Fraction(1, chi) > vmin

        # Verification of Gulotta's universal bounds (3.2)
        gulotta_lo = Fraction(1, area2)
        gulotta_hi = 4 * (math.pi ** 2) / (27 * area2)
        assert gulotta_lo < vmin
        assert float(vmin) < gulotta_hi

    print("[PASS] Smooth 16-gon family s * Delta_16 verified (s in {1,2,3,5,10}).")


def verify_reflexive_saturation_and_comparison():
    # P^2: chi = 3, C1 = 9, V_{3,min} = 1/3 = 3^{-3} * 9
    assert Fraction(1, 3) == Fraction(1, 27) * 9

    # dP_3: chi = 6, C1 = 6, V_{3,min} = 2/9 = 3^{-3} * 6
    assert Fraction(2, 9) == Fraction(1, 27) * 6

    # Comparison of (3.1) and (3.2) upper bounds for all reflexive areas 3 <= A <= 9
    pi_lo = Fraction(314, 100)
    assert pi_lo > 3
    for A in range(3, 10):
        u_3_1 = Fraction(12 - A, 27)
        mid = Fraction(4, 3 * A)
        u_3_2_lo = Fraction(4, 27 * A) * (pi_lo ** 2)
        assert u_3_1 <= mid < u_3_2_lo
        if A == 6:
            assert u_3_1 == mid
        else:
            assert u_3_1 < mid

    print("[PASS] Reflexive saturation (P^2, dP_3) and (3.1) vs (3.2) comparison verified.")


def main():
    verify_delta16_family()
    verify_reflexive_saturation_and_comparison()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
