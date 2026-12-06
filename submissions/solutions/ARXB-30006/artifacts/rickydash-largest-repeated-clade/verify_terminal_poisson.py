"""Check terminal-pair monotonicity, the expected counts, the fitted law and its errors."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from math import comb
from pathlib import Path

from check import clades, size, tree_law
from maximum_law import count_moments
from verify_finite_maximum import (
    GRID, ceildiv, counts_by_descent, exp_point, lca_pair_counts, restricted_sum,
)


def check_trees():
    trees = adjacent = exact_means = 0
    for unordered, limit in [(False, 10), (True, 13)]:
        for n in range(1, limit + 1):
            totals = [Fraction(0)] * (n // 2 + 2)
            for tree, probability in tree_law(n, unordered).items():
                counts = [0] * len(totals)
                counts[1] = comb(n, 2)
                largest = int(n >= 2)
                for shape, copies in Counter(clades(tree)).items():
                    if copies < 2 or not shape:
                        continue
                    j = size(shape)
                    largest = max(largest, j)
                    # A shape is minimal exactly while its two children lie below m <= j.
                    first = max(size(child) for child in shape) + 1
                    for m in range(first, j + 1):
                        counts[m] += comb(copies, 2)
                for m in range(1, len(counts)):
                    if m + 1 < len(counts):
                        assert counts[m] >= counts[m + 1]
                        adjacent += 1
                    assert (counts[m] > 0) == (largest >= m)
                    totals[m] += probability * counts[m]
                trees += 1
            for m in range(2, n // 2 + 2):
                value = sum(count_moments(n, j)[1] * restricted_sum(m, j, 2, unordered)
                            for j in range(m, min(2 * m - 2, n // 2) + 1))
                assert value == totals[m]
                exact_means += 1
    return trees, adjacent, exact_means


def atom_interval(cdf, j):
    before, after = cdf[j], cdf[j + 1]
    return max(0, after[0] - before[1]), min(1, after[1] - before[0])


def error_interval(first, second, n):
    lower = upper = Fraction(0)
    for j in range(n + 1):
        a, b = atom_interval(first, j)
        c, d = atom_interval(second, j)
        lower += max(0, a - d, c - b)
        upper += max(abs(d - a), abs(b - c))
    return lower / 2, upper / 2


def check_case(case, counts, control):
    n = case['leaves']
    unordered = case['order'] == 'unordered'
    cuts = case['thresholds']
    assert cuts == list(range(2, n // 2 + 1))
    base = int(n >= 2)
    cdf = {m: ((0, 0) if m <= base else (1, 1)) for m in range(n + 2)}
    for m, encoded in zip(cuts, case['probability_below'], strict=True):
        lo = hi = Fraction(0)
        for j in range(m, min(2 * m - 2, n // 2) + 1):
            power = restricted_sum(m, j, 2, unordered)
            a, b = counts[j][n]
            lo += a * power
            hi += b * power
        low = Fraction(exp_point(ceildiv(hi.numerator, hi.denominator))[0], GRID)
        high = Fraction(exp_point(lo.numerator // lo.denominator)[1], GRID)
        given_lo, given_hi = map(Fraction, encoded)
        assert given_lo <= low <= high <= given_hi
        cdf[m] = low, high
    if control:
        actual = cdf.copy()
        assert control['thresholds'] == cuts
        for m, values in zip(cuts, control['probability_below'], strict=True):
            actual[m] = tuple(map(Fraction, values))
        low, high = error_interval(actual, cdf, n)
        given_lo, given_hi = map(Fraction, case['full_law_total_variation'])
        assert given_lo <= low <= high <= given_hi
    else:
        assert 'full_law_total_variation' not in case


def report(path, control_path):
    cases = json.loads(path.read_text())['cases']
    hosts = sorted({case['leaves'] for case in cases})
    keys = {(case['leaves'], case['order']) for case in cases}
    assert len(cases) == len(keys) == 2 * len(hosts)
    assert keys == {(n, order) for n in hosts for order in ('ordered', 'unordered')}
    means = counts_by_descent(max(hosts))
    counts = {j: lca_pair_counts(hosts, j, means) for j in range(2, max(hosts) // 2 + 1)}
    controls = {(case['leaves'], case['order']): case
                for case in json.loads(control_path.read_text())['cases']}
    verified_errors = 0
    for case in cases:
        control = controls.get((case['leaves'], case['order']))
        check_case(case, counts, control)
        verified_errors += int(control is not None)
    trees, adjacent, exact_means = check_trees()
    inputs = [(Fraction('0.27467'), Fraction('0.1075')),
              (Fraction('0.43175'), Fraction('0.48610') ** 2)]
    assert all(rho_low ** 17 > theta_squared ** 10 for rho_low, theta_squared in inputs)
    return {
        'trees_enumerated': trees, 'adjacent_pair_count_comparisons': adjacent,
        'exact_enumerated_mean_checks': exact_means,
        'independent_reference_cdfs': sum(len(case['thresholds']) for case in cases),
        'independent_full_law_error_intervals': verified_errors,
        'exact_rate_margin_checks': len(inputs),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?',
                        default=Path(__file__).with_name('terminal-poisson.json'))
    parser.add_argument('--control', type=Path, default=Path(__file__).with_name('finite-maximum.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.certificate, args.control), indent=2))
