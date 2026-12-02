"""Exact rational certificates for two periodic lottery environments."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod


SURVIVAL = Fraction(3, 10)
RECRUITMENT = 1 - SURVIVAL
WEIGHTS = {
    "A": (Fraction(32), Fraction(1), Fraction(4)),
    "B": (Fraction(3), Fraction(22), Fraction(1423, 100)),
}
WORDS = ("AABBABABBBBB", "AABABBBABBBB")
GRID = 10**26
DISPLAY_GRID = 10**12


def pair_counts(word, lag):
    return Counter((state, word[(i + lag) % len(word)]) for i, state in enumerate(word))


def check_histories():
    first, second = WORDS
    result = []
    for lag in range(len(first)):
        counts = pair_counts(first, lag)
        assert counts == pair_counts(second, lag)
        result.append({"lag": lag, **{
            a + b: counts[a, b] for a in "AB" for b in "AB"
        }})
    assert all(
        second != word[i:] + word[:i]
        for word in (first, first[::-1])
        for i in range(len(first))
    )
    counts_by_width = {}
    for width in (3, 4):
        counts_by_width[width] = [
            Counter((word + word[:width-1])[i:i+width] for i in range(len(word)))
            for word in WORDS
        ]
    assert counts_by_width[3][0] == counts_by_width[3][1]
    assert counts_by_width[4][0] != counts_by_width[4][1]
    return result, {
        width: [dict(sorted(counts.items())) for counts in cases]
        for width, cases in counts_by_width.items()
    }


def rare_factor(resource_weight, resident_weight):
    return SURVIVAL + RECRUITMENT * resource_weight / resident_weight


def vertex_invasion(word, resident, invader):
    return prod(rare_factor(WEIGHTS[s][invader], WEIGHTS[s][resident]) for s in word)


def floor_on_grid(value, grid):
    return (value.numerator * grid) // value.denominator


def ceil_on_grid(value, grid):
    return -floor_on_grid(-value, grid)


def update_edge(x, a, b):
    d = a * x + b * (1 - x)
    return x * rare_factor(a, d)


def run_edge(word, i, j, low, high, invader=None):
    lower_factor = upper_factor = Fraction(1)
    for state in word:
        a, b = WEIGHTS[state][i], WEIGHTS[state][j]
        lo, hi = Fraction(low, GRID), Fraction(high, GRID)
        if invader is not None:
            c = WEIGHTS[state][invader]
            factors = [rare_factor(c, a * x + b * (1 - x)) for x in (lo, hi)]
            lower_factor *= min(factors)
            upper_factor *= max(factors)
        low = floor_on_grid(update_edge(lo, a, b), GRID)
        high = ceil_on_grid(update_edge(hi, a, b), GRID)
    return low, high, lower_factor, upper_factor


def bracket_fixed_point(word, i, j):
    low, high = GRID // 10**9, GRID - GRID // 10**9
    assert run_edge(word, i, j, low, low)[0] > low
    assert run_edge(word, i, j, high, high)[1] < high
    while high - low > GRID // 10**14:
        mid = (low + high) // 2
        left, right, _, _ = run_edge(word, i, j, mid, mid)
        if left > mid:
            low = mid
        elif right < mid:
            high = mid
        else:
            raise AssertionError("Grid is too wide to decide midpoint sign")
    assert run_edge(word, i, j, low, low)[0] > low
    assert run_edge(word, i, j, high, high)[1] < high
    return low, high


def display_bound(lo, hi):
    low = floor_on_grid(lo, DISPLAY_GRID)
    high = ceil_on_grid(hi, DISPLAY_GRID)
    def fixed(i):
        return f"{i // DISPLAY_GRID}.{i % DISPLAY_GRID:012d}"
    return [fixed(low), fixed(high)]


def certify(word, ab_invades):
    per_resident = {
        i: {j: vertex_invasion(word, i, j) for j in range(3) if j != i}
        for i in range(3)
    }
    for values in per_resident.values():
        assert prod(values.values()) > 1
    records = {}
    for i, j in combinations(range(3), 2):
        key = f"{i+1},{j+1}"
        r_i, r_j = per_resident[j][i], per_resident[i][j]
        if (i, j) == (1, 2):
            assert r_i < 1 < r_j
            records[key] = {"boundary_attractor": j + 1}
            continue
        assert r_i > 1 and r_j > 1
        low, high = bracket_fixed_point(word, i, j)
        invader = 3 - i - j
        _, _, lo, hi = run_edge(word, i, j, low, high, invader)
        if (i, j) == (0, 1) and not ab_invades:
            assert hi < 1
        else:
            assert lo > 1
        records[key] = {
            "first_species_share_at_phase_zero": display_bound(Fraction(low, GRID), Fraction(high, GRID)),
            "invader_species": invader + 1,
            "invader_period_multiplier": display_bound(lo, hi),
        }
    return {
        "schedule": word,
        "vertices": {
            i + 1: {
                "missing_species_multipliers": {
                    j + 1: display_bound(value, value) for j, value in values.items()
                },
                "product": display_bound(prod(values.values()), prod(values.values())),
            }
            for i, values in per_resident.items()
        },
        "edges": records,
    }


def main():
    pair_histogram, block_histograms = check_histories()
    results = [certify(word, index == 1) for index, word in enumerate(WORDS)]
    assert results[0]["vertices"] == results[1]["vertices"]
    print(json.dumps({
        "survival_fraction": str(SURVIVAL),
        "fertility_weights": {state: [str(x) for x in w] for state, w in WEIGHTS.items()},
        "pair_counts_at_all_lags": pair_histogram,
        "consecutive_block_counts": block_histograms,
        "certified": results,
    }, indent=2))


if __name__ == "__main__":
    main()
