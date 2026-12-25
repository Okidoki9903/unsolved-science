"""Check nested matching-pair corrections and the coupling of repeated-clade maxima."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from math import comb
from pathlib import Path

from check import clades, harmonic, ordered_collision, root_split, size, tree_law
from check_windows import unordered_moment
from finite_maximum import interval_strings, minimal_power
from finite_mixture import read_endpoints
from finite_tail import outward
from maximum_law import count_moments
from verify_finite_maximum import GRID, ceildiv, exp_point, interval_distance


def collision(j, unordered):
    return unordered_moment(j, 2) if unordered else ordered_collision(j)


@cache
def parent_power(j, i, unordered):
    """Collision power of parents whose largest child has j leaves, with sibling size i."""
    assert 1 <= i <= j
    split = root_split(j + i, i)
    child = collision(j, unordered)
    if i < j:
        return (4 if unordered else 2) * split ** 2 * child * collision(i, unordered)
    if unordered:
        return split ** 2 * (2 * child ** 2 - unordered_moment(j, 4))
    return split ** 2 * child ** 2


def exp_bounds(value):
    scaled = GRID * value
    return (exp_point(ceildiv(scaled.numerator, scaled.denominator))[0],
            exp_point(scaled.numerator // scaled.denominator)[1])


def show(bounds):
    return interval_strings(bounds, 75, 15)


def finite_coupling(n, unordered, terminal_control):
    h = n // 2
    pairs = {j: count_moments(n, j)[1] for j in range(2, h + 1)}
    old = {0: (0, 0), h + 1: (GRID, GRID)}
    new = {0: (0, 0), 1: (0, 0), h + 1: (GRID, GRID)}
    old_tail = new_tail = Fraction(0)
    mismatch_lo = mismatch_hi = 0
    identities = 0
    for j in range(h, 1, -1):
        rate = pairs[j] * collision(j, unordered)
        removed = sum(pairs[j + i] * parent_power(j, i, unordered)
                      for i in range(1, min(j, h - j) + 1))
        kept = rate - removed
        assert 0 <= removed <= rate
        # Positive mismatch when the highest mark is at j and its marks are all removed.
        before_old = exp_bounds(old_tail + kept)
        old_tail += rate
        new_tail += kept
        old[j], new[j] = exp_bounds(old_tail), exp_bounds(new_tail)
        mismatch_lo += max(0, before_old[0] - old[j][1])
        mismatch_hi += max(0, before_old[1] - old[j][0])
        # Independent terminal split sum for the same tail intensity, in exact arithmetic.
        direct = sum(pairs[k] * minimal_power(j, k, 2, unordered)
                     for k in range(j, min(2 * j - 2, h) + 1))
        assert new_tail == direct
        identities += 1
    old[1] = exp_bounds(old_tail + comb(n, 2))
    mismatch_lo += old[1][0]
    mismatch_hi += old[1][1]
    best = max(range(2, h + 2), key=lambda j: new[j][0] - old[j][1])
    discrepancy = interval_distance(new, old, h)
    assert new[best][0] - old[best][1] <= discrepancy[1] <= mismatch_hi
    if terminal_control is not None:
        for m, values in zip(terminal_control['thresholds'],
                             terminal_control['probability_below'], strict=True):
            low, high = map(Fraction, values)
            assert low * GRID <= new[m][0] <= new[m][1] <= high * GRID
    return {
        'leaves': n, 'order': 'unordered' if unordered else 'ordered',
        'rational_tail_identities': identities, 'witness_threshold': best,
        'strict_cdf_gap_at_witness': show((new[best][0] - old[best][1],
                                           new[best][1] - old[best][0])),
        'tv_between_terminal_and_exact_pair_maxima': show(discrepancy),
        'disagreement_under_independent_thinning': show((mismatch_lo, mismatch_hi)),
    }


def terminal_shapes(tree, m):
    if size(tree) < m:
        return
    if not tree or all(size(t) < m for t in tree):
        yield tree
    else:
        for t in tree:
            yield from terminal_shapes(t, m)


def count_terminal_pairs(tree, m):
    return sum(comb(count, 2) for count in Counter(terminal_shapes(tree, m)).values())


def enumeration():
    trees = balances = powers = 0
    for unordered, limit in [(False, 10), (True, 13)]:
        for n in range(2, limit + 1):
            root_groups = Counter()
            for tree, probability in tree_law(n, unordered).items():
                left, right = sorted(size(t) for t in tree)
                root_groups[right, left] += probability ** 2
                by_size, by_child = Counter(), Counter()
                for t, count in Counter(clades(tree)).items():
                    if t and count >= 2:
                        by_size[size(t)] += comb(count, 2)
                        by_child[max(size(t[0]), size(t[1]))] += comb(count, 2)
                previous = count_terminal_pairs(tree, 2)
                for m in range(2, n // 2 + 1):
                    following = count_terminal_pairs(tree, m + 1)
                    assert previous + by_child[m] == following + by_size[m]
                    assert 0 <= by_child[m] <= by_size[m]
                    previous = following
                    balances += 1
                trees += 1
            for (j, i), value in root_groups.items():
                assert value == parent_power(j, i, unordered)
                powers += 1
    return {'trees': trees, 'pathwise_pair_balance_checks': balances,
            'root_collision_power_checks': powers}


def scaled_removed_share(n, j, unordered, moments):
    a, b = moments[n, j][0]
    full_lo, full_hi = a * collision(j, unordered), b * collision(j, unordered)
    low = high = Fraction(0)
    for i in range(1, j + 1):
        weight = parent_power(j, i, unordered)
        a, b = moments[n, j + i][0]
        low += a * weight
        high += b * weight
    leaf_lower = moments[n, j + 1][0][0] * parent_power(j, 1, unordered)
    assert 0 < leaf_lower <= low <= high < full_lo
    return {'leaves': n, 'size': j, 'order': 'unordered' if unordered else 'ordered',
            'removed_share': [outward(low / full_hi, 15, False), outward(high / full_lo, 15, True)],
            'harmonic_squared_times_removed_share': [
                outward(harmonic(j) ** 2 * low / full_hi, 15, False),
                outward(harmonic(j) ** 2 * high / full_lo, 15, True)]}


def report(folder):
    controls = json.loads((folder / 'terminal-poisson.json').read_text())['cases']
    finite = [finite_coupling(c['leaves'], c['order'] == 'unordered', c) for c in controls]
    moments = read_endpoints(folder / 'finite-moment-endpoints.json')
    selected = [(1000, 8, False), (1000, 11, True), (10000, 11, False), (10000, 16, True)]
    return {'enumeration': enumeration(), 'finite_couplings': finite,
            'large_host_removed_shares': [scaled_removed_share(*row, moments) for row in selected]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifact-dir', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(report(args.artifact_dir), indent=2))
