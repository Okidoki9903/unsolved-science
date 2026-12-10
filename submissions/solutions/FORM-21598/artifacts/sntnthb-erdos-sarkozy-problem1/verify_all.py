#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the resolution of Problem 1
from P. Erdos and A. Sarkozy, "Some solved and unsolved problems in
combinatorial number theory, II", Colloquium Mathematicum 65 (1993), 201-211.
"""

from fractions import Fraction
import random
import sys


def floor_frac(q: Fraction) -> int:
    return q.numerator // q.denominator


def dist_to_int(q: Fraction) -> Fraction:
    f = floor_frac(q)
    return min(q - f, (f + 1) - q)


def triangle_area(p1, p2, p3) -> Fraction:
    (x1, y1), (x2, y2), (x3, y3) = p1, p2, p3
    return abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) / 2


def verify_hyperbola_sequence() -> None:
    print("[1/4] Verifying infinite hyperbola sequence P_k = (M^k, M^{-(k+1)}) ...")
    for M in [3, 5, 7, 9, 11]:
        assert M >= 3 and M % 2 == 1
        n_pts = 18
        pts = [(Fraction(M**k), Fraction(1, M ** (k + 1))) for k in range(n_pts)]
        bound = Fraction(1, 2) - Fraction(2 * M - 1, 2 * M**3)
        min_dist = Fraction(1)
        count = 0
        for i in range(n_pts):
            for j in range(i + 1, n_pts):
                for k in range(j + 1, n_pts):
                    u = j - i
                    v = k - j
                    K = M ** (u + v - 1) - M ** (u - 1) - M ** (v - 1)
                    E = Fraction(M**u + M**v - 1, M ** (u + v + 1))
                    assert K >= 1 and K % 2 == 1
                    area = triangle_area(pts[i], pts[j], pts[k])
                    assert 2 * area == K + E, f"Identity mismatch for M={M}, ({i},{j},{k})"
                    d = dist_to_int(area)
                    assert d >= bound, f"Lower bound failed for M={M}, ({i},{j},{k}): {d} < {bound}"
                    assert d <= Fraction(1, 2), f"Sharpness failed: {d} > 1/2"
                    if d < min_dist:
                        min_dist = d
                    count += 1
        assert min_dist == bound, f"Expected exact attainment {bound}, got {min_dist}"
        print(f"  M={M:2d}: checked {count} triples; exact min ||A|| = {min_dist} = {float(min_dist):.6f}")


def verify_finite_disk_construction() -> None:
    print("[2/4] Verifying finite disk construction (2r + 1 points in radius M^r) ...")
    for M in [3, 5, 7]:
        bound = Fraction(1, 2) - Fraction(2 * M - 1, 2 * M**3)
        for r in range(1, 6):
            pts = [(Fraction(0), Fraction(0))]
            for k in range(2 * r):
                pts.append((Fraction(M**k, M**r), Fraction(M**r, M ** (k + 1))))
            assert len(pts) == 2 * r + 1
            radius_sq = Fraction(M ** (2 * r))
            for x, y in pts:
                assert x * x + y * y <= radius_sq, f"Point ({x}, {y}) outside disk of radius {M**r}"
            min_dist = Fraction(1)
            for i in range(len(pts)):
                for j in range(i + 1, len(pts)):
                    for k in range(j + 1, len(pts)):
                        d = dist_to_int(triangle_area(pts[i], pts[j], pts[k]))
                        assert d >= bound, f"Disk lower bound failed for M={M}, r={r}"
                        if d < min_dist:
                            min_dist = d
            if r >= 2:
                assert min_dist == bound
        print(f"  M={M}: verified r = 1..5 (up to 11 points in radius {M**5}); all ||A|| >= {bound}")


def verify_arbitrary_eps_selector() -> None:
    print("[3/4] Verifying explicit M(eps) = 2*q + 3 selector for eps = p/q < 1/2 ...")
    test_eps = [
        Fraction(1, 3),
        Fraction(2, 5),
        Fraction(49, 100),
        Fraction(499, 1000),
        Fraction(999, 2000),
    ]
    for eps in test_eps:
        assert eps < Fraction(1, 2)
        M = 2 * eps.denominator + 3
        bound = Fraction(1, 2) - Fraction(2 * M - 1, 2 * M**3)
        assert bound > eps, f"Selector failed for eps={eps}: bound={bound}"
        # Check first 6 points explicitly
        pts = [(Fraction(M**k), Fraction(1, M ** (k + 1))) for k in range(6)]
        for i in range(6):
            for j in range(i + 1, 6):
                for k in range(j + 1, 6):
                    assert dist_to_int(triangle_area(pts[i], pts[j], pts[k])) > eps
    print(f"  Verified {len(test_eps)} target thresholds up to eps = 999/2000.")


def verify_upper_bound_inequality() -> None:
    print("[4/4] Verifying upper bound (t - 2) * min ||A|| <= 4 * N^2 on sample disk point sets ...")
    rng = random.Random(20261210)
    for N in [1, 5, 10]:
        for t in [5, 10, 15]:
            pts = []
            while len(pts) < t:
                x = Fraction(rng.randint(-10 * N, 10 * N), 10)
                y = Fraction(rng.randint(-10 * N, 10 * N), 10)
                if x * x + y * y <= N * N:
                    pts.append((x, y))
            min_area = min(
                triangle_area(pts[i], pts[j], pts[k])
                for i in range(t)
                for j in range(i + 1, t)
                for k in range(j + 1, t)
            )
            min_dist = min(
                dist_to_int(triangle_area(pts[i], pts[j], pts[k]))
                for i in range(t)
                for j in range(i + 1, t)
                for k in range(j + 1, t)
            )
            assert min_dist <= min_area
            assert (t - 2) * min_area <= 4 * N * N
            assert (t - 2) * min_dist <= 4 * N * N
    print("  All sample disk configurations satisfy (t - 2) * min ||A|| <= (t - 2) * min A <= 4 * N^2.")


def main() -> int:
    verify_hyperbola_sequence()
    verify_finite_disk_construction()
    verify_arbitrary_eps_selector()
    verify_upper_bound_inequality()
    print("ALL VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
