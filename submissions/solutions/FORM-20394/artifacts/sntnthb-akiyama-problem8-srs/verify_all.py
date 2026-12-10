#!/usr/bin/env python3
"""
Independent exact-arithmetic verifier for Akiyama (2009) Problem 8:
  {(x, y) in R^2 | 0 < 2x < y < x + 1} is a Shift Radix System (SRS) region.

Verifies:
1. Termination to (0, 0) for every tested (x, y) in R = {0 < 2x < y < x + 1}.
2. Every step of the proof's master induction invariant (boundB + parityDelta)
   and strict peak decay (M_trough < M_peak) across random parameters,
   near-(1, 2) parameters, and near-boundary (y -> 2x+) parameters.
3. Boundary sharpness: explicit non-zero cycles just outside y = 2x and on y = x + 1.

Uses Python standard library only (zero external dependencies).
"""

import random
import sys


def verify_orbit_and_proof(p: int, r: int, q: int, a0: int, a1: int, max_steps: int = 10000) -> int:
    """
    Verify an SRS orbit for x = p/q, y = r/q with 0 < 2p < r < p + q.
    Returns the number of zero-crossings whose proof invariants were verified.
    """
    assert 0 < 2 * p < r < p + q, f"Parameter ({p}/{q}, {r}/{q}) not in region R"
    u, v = a0, a1
    seq = [u, v]
    for _ in range(max_steps):
        if u == 0 and v == 0:
            break
        nxt = -((p * u + r * v) // q)
        rem = p * u + r * v + q * nxt
        assert 0 <= rem < q, f"SRS remainder out of bounds: {rem}/{q}"
        u, v = v, nxt
        seq.append(v)
    assert u == 0 and v == 0, f"Orbit failed to terminate at (0,0) for x={p}/{q}, y={r}/{q}, start={(a0, a1)}"

    bn = [((-1) ** i) * val for i, val in enumerate(seq)]
    wn = [bn[i] - bn[i + 1] for i in range(len(bn) - 1)]

    # Verify turning-point sign alternation and strict magnitude decay
    bc = [bn[0]]
    for val in bn[1:]:
        if val != bc[-1]:
            bc.append(val)
    tps = []
    for i in range(1, len(bc) - 1):
        if (bc[i] > bc[i - 1] and bc[i] > bc[i + 1]) or (bc[i] < bc[i - 1] and bc[i] < bc[i + 1]):
            tps.append(bc[i])
    for j in range(len(tps) - 1):
        assert tps[j] * tps[j + 1] < 0, f"Same-sign turning points: {tps[j]}, {tps[j+1]}"
        assert abs(tps[j + 1]) < abs(tps[j]), f"Non-decaying peaks: {tps[j]} -> {tps[j+1]}"

    # Verify the exact master induction invariant (boundB + parityDelta) at every descent zero-crossing
    crossings_checked = 0
    for m in range(2, len(bn) - 2):
        if bn[m] >= 0 and bn[m + 1] < 0 and wn[m] > 0:
            i0 = m
            while i0 > 0 and wn[i0 - 1] >= 0:
                i0 -= 1
            if i0 == 0:
                continue
            i1 = m + 1
            while i1 < len(wn) and wn[i1] >= 0:
                i1 += 1
            if i1 >= len(wn):
                continue

            M_peak = bn[i0]
            M_trough = -bn[i1]
            K = i1 - m - 1

            def P(j: int) -> int:
                return bn[m - j]

            def Q(j: int) -> int:
                return wn[m - 1 - j]

            def U(k: int) -> int:
                return -bn[m + 1 + k]

            def V(k: int) -> int:
                return wn[m + 1 + k] if k >= 0 else wn[m]

            def boundB(k: int) -> int:
                return V(k - 1) if (m + k) % 2 == 0 else V(k - 1) + 1

            def parityDelta(j: int, k: int) -> int:
                return 1 if ((m - 1 - j) % 2 == 1 and (m + k + 1) % 2 == 1) else 0

            # Base case k = 0, j = 1
            j = 1
            assert Q(0) >= 1
            assert P(1) >= U(0)
            assert Q(0) >= boundB(0) + parityDelta(1, 0)

            for k in range(K):
                if P(j) > U(k + 1):
                    assert Q(j - 1) >= boundB(k + 1) + parityDelta(j, k + 1)
                else:
                    assert Q(j) >= 1
                    j += 1
                    assert P(j) > U(k + 1)
                    assert Q(j - 1) >= boundB(k + 1) + parityDelta(j, k + 1)

            if K >= 1:
                assert P(j) > M_trough and m - j >= i0
            else:
                if P(1) == M_trough:
                    assert P(0) == 0 and m % 2 == 0 and Q(1) >= 1 and P(2) > M_trough
                    assert m - 2 >= i0
                else:
                    assert P(1) > M_trough and m - 1 >= i0

            assert M_peak > M_trough
            crossings_checked += 1

    return crossings_checked


def verify_boundary_sharpness() -> None:
    """Verify explicit non-zero cycles just outside y = 2x and on y = x + 1."""
    # 1. Just below y = 2x: x = 9/10, y = 179/100 < 180/100 = 2x
    p, r, q = 90, 179, 100
    cycle = [1, 1, -2, 3, -3, 3, -2]
    L = len(cycle)
    for i in range(L):
        rem = p * cycle[i] + r * cycle[(i + 1) % L] + q * cycle[(i + 2) % L]
        assert 0 <= rem < q, f"Cycle check failed at i={i}: rem={rem}"

    # 2. On y = x + 1: period-2 cycle (1, -1) for any x in (0, 1)
    p, r, q = 9, 19, 10
    cycle2 = [1, -1]
    for i in range(2):
        rem = p * cycle2[i] + r * cycle2[(i + 1) % 2] + q * cycle2[i]
        assert 0 <= rem < q, f"Boundary y=x+1 cycle check failed at i={i}: rem={rem}"


def main() -> int:
    random.seed(20261210)
    total_orbits = 0
    total_crossings = 0

    # 1. Random points across the entire triangle R = {0 < 2x < y < x + 1}
    for _ in range(250):
        q = random.randint(5, 500)
        p = random.randint(1, q - 1)
        lo, hi = 2 * p + 1, p + q - 1
        if lo > hi:
            continue
        r = random.randint(lo, hi)
        for _ in range(12):
            a0 = random.randint(-50, 50)
            a1 = random.randint(-50, 50)
            total_crossings += verify_orbit_and_proof(p, r, q, a0, a1)
            total_orbits += 1

    # 2. Extreme near-(1, 2) and near-(y = 2x) stress tests
    extreme_cases = [
        (990, 1981, 1000, [(500, -500), (-10, -10), (1000, -1000)]),
        (990, 1989, 1000, [(500, -500), (-10, -10), (1000, -1000)]),
        (9990, 19981, 10000, [(-10, -10), (1500, -1500), (2000, -2000)]),
        (9990, 19989, 10000, [(-10, -10), (500, -500)]),
        (990000, 1980001, 1000000, [(50, -50), (150, -150), (200, -200)]),
    ]
    for p, r, q, starts in extreme_cases:
        for a0, a1 in starts:
            total_crossings += verify_orbit_and_proof(p, r, q, a0, a1, max_steps=20000)
            total_orbits += 1

    # 3. Boundary sharpness checks
    verify_boundary_sharpness()

    print(f"PASS: Verified {total_orbits} SRS orbits and {total_crossings} descent zero-crossings")
    print("PASS: All master induction invariants (boundB + parityDelta) and strict peak decay verified.")
    print("PASS: Boundary sharpness verified (7-cycle below y=2x; 2-cycle on y=x+1).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
