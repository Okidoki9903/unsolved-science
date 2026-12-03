"""Directed-rounding certificates for the first absent clade leaf count."""

from fractions import Fraction
import json
from math import prod

import numpy as np


HOSTS = (8, 16, 32, 64, 128)
MAX_SIZE = 17
SCALE = 10**9


def down(value):
    return np.nextafter(value, -np.inf)


def up(value):
    return np.nextafter(value, np.inf)


def outward(lo, hi, ceiling=1):
    lo = max(Fraction(0), lo)
    hi = min(Fraction(ceiling), hi)
    assert lo <= hi
    return [int(lo * SCALE // 1), int(-((-hi * SCALE) // 1))]


def tail_intervals(n, lower, upper):
    # Size 2 occurs in every tree with at least two leaves. At k=n+1
    # the first absent count is defined even for a tree containing every size.
    tails = {"2": [SCALE, SCALE]}
    for k in range(3, min(n, MAX_SIZE) + 1):
        lo = hi = Fraction(0)
        for mask in range(1 << (k - 2)):
            l = Fraction.from_float(float(lower[mask]))
            u = Fraction.from_float(float(upper[mask]))
            if mask.bit_count() % 2:
                lo -= u
                hi -= l
            else:
                lo += l
                hi += u
        tails[str(k)] = outward(n * lo, n * hi)
    if n <= MAX_SIZE:
        tails[str(n + 1)] = [0, 0]
    return tails


def quantiles(tails):
    result = {}
    for percent in (25, 50, 75):
        target = (100 - percent) * (SCALE // 100)
        for k in range(3, max(map(int, tails)) + 1):
            if tails[str(k)][1] <= target < tails[str(k - 1)][0]:
                result[str(percent)] = k
                break
        assert str(percent) in result
    return result


def local_patterns(n, start, lower, upper):
    width = 5
    full = (1 << width) - 1
    avoid = []
    for small_mask in range(full + 1):
        mask = small_mask << (start - 3)
        avoid.append((
            max(Fraction(0), n * Fraction.from_float(float(lower[mask]))),
            min(Fraction(1), n * Fraction.from_float(float(upper[mask]))),
        ))
    # For an exact pattern, exclude its absent bits and require all its
    # present bits. Inclusion-exclusion enforces the latter constraints.
    patterns = []
    for present in range(full + 1):
        lo = hi = Fraction(0)
        for subset in range(full + 1):
            if subset & ~present:
                continue
            l, u = avoid[(full ^ present) | subset]
            if subset.bit_count() % 2:
                lo -= u
                hi -= l
            else:
                lo += l
                hi += u
        patterns.append((max(Fraction(0), lo), min(Fraction(1), hi)))
    assert sum(l for l, _ in patterns) <= 1 <= sum(u for _, u in patterns)
    tv_lo = tv_hi = Fraction(0)
    run_sums = {0: [Fraction(0), Fraction(0)], 1: [Fraction(0), Fraction(0)]}
    for mask, (l, u) in enumerate(patterns):
        independent = []
        bits = [(mask >> i) & 1 for i in range(width)]
        for i, bit in enumerate(bits):
            al, au = avoid[1 << i]
            independent.append((1 - au, 1 - al) if bit else (al, au))
        delta_lo = l - prod(b for _, b in independent)
        delta_hi = u - prod(a for a, _ in independent)
        tv_lo += max(0, delta_lo, -delta_hi)
        tv_hi += max(abs(delta_lo), abs(delta_hi))
        for label in (0, 1):
            longest = streak = 0
            for bit in bits:
                streak = streak + 1 if bit == label else 0
                longest = max(longest, streak)
            run_sums[label][0] += longest * l
            run_sums[label][1] += longest * u
    return {
        "first_size": start,
        "width": width,
        "pattern_probability_numerators": [outward(l, u) for l, u in patterns],
        "tv_to_independent_true_presence_marginals": outward(tv_lo / 2, tv_hi / 2),
        "mean_longest_absent_run": outward(*run_sums[0], ceiling=width),
        "mean_longest_present_run": outward(*run_sums[1], ceiling=width),
    }


def calculate():
    masks = np.arange(1 << (MAX_SIZE - 2), dtype=np.uint32)
    lower = np.zeros((max(HOSTS) + 1, len(masks)))
    upper = np.zeros_like(lower)
    lower[1] = upper[1] = 1
    harmonic = Fraction(0)
    hosts = {}
    for n in range(2, max(HOSTS) + 1):
        harmonic += Fraction(1, n - 1)
        factor = float(1 / (2 * harmonic))
        lo = np.zeros(len(masks))
        hi = np.zeros(len(masks))
        for i in range(1, n // 2 + 1):
            j = n - i
            orientations = 1 if i == j else 2
            lo = down(lo + orientations * down(lower[i] * lower[j]))
            hi = up(hi + orientations * up(upper[i] * upper[j]))
        lower[n] = np.maximum(0, down(np.maximum(0, lo) * down(factor)))
        upper[n] = up(hi * up(factor))
        if 3 <= n <= MAX_SIZE:
            forbidden = (masks & (1 << (n - 3))) != 0
            lower[n, forbidden] = upper[n, forbidden] = 0
        # Nonnegative bounds and the exact root case make later products valid.
        assert np.all(lower[n] <= upper[n])
        if n in HOSTS:
            tails = tail_intervals(n, lower[n], upper[n])
            hosts[str(n)] = {"survival_numerators": tails, "quantiles_percent": quantiles(tails)}
            starts = {32: 5, 64: 8, 128: 13}
            if n in starts:
                hosts[str(n)]["local_window"] = local_patterns(n, starts[n], lower[n], upper[n])
    return {"denominator": SCALE, "largest_tested_threshold": MAX_SIZE, "hosts": hosts}


if __name__ == "__main__":
    print(json.dumps(calculate(), indent=2))
