"""Integer bounds for size-mask probabilities and exact small-tree checks."""

import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import prod
from pathlib import Path

import numpy as np


BITS = 30
LOW = (1 << BITS) - 1
DEN = 1 << (2 * BITS)


def product_floor(x, y):
    """floor(x*y/2^60) on [0,2^60], using only nonsaturating uint64 operations."""
    a, b = x >> BITS, x & LOW
    c, d = y >> BITS, y & LOW
    return a * c + ((a * d + b * c + ((b * d) >> BITS)) >> BITS)


def probability_masks(contains_lower, contains_upper):
    """Invert P(present sizes lie in M) on subsets M, with interval differences."""
    lo = contains_lower.astype(np.int64)
    hi = contains_upper.astype(np.int64)
    step = 1
    while step < len(lo):
        l = lo.reshape(-1, 2 * step)
        u = hi.reshape(-1, 2 * step)
        # At every stage the differences are probabilities of specified
        # presences and exclusions. The zero and one bounds apply throughout.
        l[:, step:] = np.maximum(0, l[:, step:] - u[:, :step])
        u[:, step:] = np.minimum(DEN, u[:, step:] - l[:, :step])
        step *= 2
    assert np.all(lo <= hi) and sum(map(int, lo)) <= DEN <= sum(map(int, hi))
    return lo, hi


def check_host(n, masks, lower, upper, claimed, scale, maximum):
    assert claimed["survival_numerators"]["2"] == [scale, scale]
    worst = 0
    medians = {}
    prev_lo = DEN
    for k in range(3, min(n + 1, maximum) + 1):
        used = (1 << (k - 2)) - 1
        # Permit all sizes above k. Invert the conditional CDF of the
        # remaining bits. The final cell then has every required size.
        subset = masks[:used + 1] | (int(masks[-1]) ^ used)
        lo, hi = probability_masks(lower[subset], upper[subset])
        l, u = int(lo[-1]), int(hi[-1])
        a, b = claimed["survival_numerators"][str(k)]
        assert a * DEN <= u * scale and l * scale <= b * DEN
        assert u - l < DEN // 10**7
        for percent in (25, 50, 75):
            target = Fraction(100 - percent, 100) * DEN
            if u <= target < prev_lo:
                medians[str(percent)] = k
        prev_lo = l
        worst = max(worst, u - l)
    assert medians == claimed["quantiles_percent"]
    return worst


def exact_or(maximum):
    # Direct OR of the two children's actual presence masks. No subset
    # inversion or losing cancellation is involved in this calculation.
    laws = {1: {0: Fraction(1)}}
    h = Fraction(0)
    for n in range(2, maximum + 1):
        h += Fraction(1, n - 1)
        out = defaultdict(Fraction)
        bit = 0 if n == 2 else 1 << (n - 3)
        for i in range(1, n):
            j = n - i
            weight = Fraction(n, 2 * i * j) / h
            for left, p in laws[i].items():
                for right, q in laws[j].items():
                    out[left | right | bit] += weight * p * q
        assert sum(out.values()) == 1
        laws[n] = dict(out)
    return laws


def check_local_window(masks, lower, upper, claimed, scale):
    width = claimed["width"]
    shift = claimed["first_size"] - 3
    local = np.arange(1 << width, dtype=np.uint32)
    outside = int(masks[-1]) ^ (int(local[-1]) << shift)
    indices = outside | (local << shift)
    l, u = probability_masks(lower[indices], upper[indices])
    bounds = [(Fraction(int(x), DEN), Fraction(int(y), DEN)) for x, y in zip(l, u)]

    def compare(actual, proposed):
        lo, hi = actual
        assert proposed[0] <= hi * scale and lo * scale <= proposed[1]
        assert hi - lo < Fraction(1, 10**7)

    for pair, printed in zip(bounds, claimed["pattern_probability_numerators"], strict=True):
        compare(pair, printed)
    # Obtain each marginal by summing complete pattern cells.
    p = []
    for bit in range(width):
        selected = [v for m, v in enumerate(bounds) if m & (1 << bit)]
        p.append((sum(x for x, _ in selected), min(1, sum(y for _, y in selected))))
    runs = {key: [Fraction(0), Fraction(0)] for key in "01"}
    tv_l = tv_u = Fraction(0)
    for mask, (x, y) in enumerate(bounds):
        bits = format(mask, f"0{width}b")[::-1]
        factors = [q if b == "1" else (1-q[1], 1-q[0]) for b, q in zip(bits, p)]
        low = x - prod(q[1] for q in factors)
        high = y - prod(q[0] for q in factors)
        # Total variation is the sum of positive probability excesses.
        tv_l += max(0, low)
        tv_u += max(0, high)
        for bit, other in (("0","1"),("1","0")):
            length = max(map(len, bits.split(other)))
            runs[bit][0] += length * x
            runs[bit][1] += length * y
    compare((tv_l, tv_u), claimed["tv_to_independent_true_presence_marginals"])
    compare(runs["0"], claimed["mean_longest_absent_run"])
    compare(runs["1"], claimed["mean_longest_present_run"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path)
    report = json.loads(parser.parse_args().primary.read_text())
    maximum = report["largest_tested_threshold"]
    scale = report["denominator"]
    hosts = sorted(map(int, report["hosts"]))
    assert maximum == 17 and hosts == [8, 16, 32, 64, 128]
    masks = np.arange(1 << (maximum - 2), dtype=np.uint32)
    lower = np.zeros((max(hosts) + 1, len(masks)), dtype=np.uint64)
    upper = np.zeros_like(lower)
    lower[1] = upper[1] = DEN
    h = Fraction(0)
    widths = {}
    for n in range(2, max(hosts) + 1):
        h += Fraction(1, n - 1)
        total_weight = Fraction(0)
        for i in range(1, n // 2 + 1):
            j = n - i
            weight = Fraction(n * (1 if i == j else 2), 2 * i * j) / h
            total_weight += weight
            lower_weight = np.uint64((weight * DEN).__floor__())
            upper_weight = np.uint64((weight * DEN).__ceil__())
            low_pair = product_floor(lower[i], lower[j])
            high_pair = np.minimum(DEN, product_floor(upper[i], upper[j]) + 1)
            lower[n] += product_floor(low_pair, lower_weight)
            upper[n] += product_floor(high_pair, upper_weight) + 1
        assert total_weight == 1
        upper[n] = np.minimum(DEN, upper[n])
        if 3 <= n <= maximum:
            disallowed = (masks & (1 << (n - 3))) == 0
            lower[n, disallowed] = upper[n, disallowed] = 0
        if n in hosts:
            widths[str(n)] = check_host(
                n, masks, lower[n], upper[n], report["hosts"][str(n)], scale, maximum
            )
            if n in (32, 64, 128):
                check_local_window(masks, lower[n], upper[n], report["hosts"][str(n)]["local_window"], scale)
    direct = exact_or(16)
    exact_cells = 0
    for n in (8, 16):
        for text_k, interval in report["hosts"][str(n)]["survival_numerators"].items():
            k = int(text_k)
            wanted = (1 << (k - 2)) - 1
            chance = sum(p for m, p in direct[n].items() if m & wanted == wanted)
            assert interval[0] <= chance * scale <= interval[1]
            exact_cells += 1
    print(json.dumps({
        "integer_denominator": DEN,
        "largest_independent_interval_width_in_units_by_host": widths,
        "direct_exact_OR_cells": exact_cells,
        "certified_quantiles": 3 * len(hosts),
        "independently_enclosed_local_patterns": 3 * (1 << 5),
        "distinct_positive_small_host_masks": {str(n): len(direct[n]) for n in (8, 16)},
    }, indent=2))


if __name__ == "__main__":
    main()
