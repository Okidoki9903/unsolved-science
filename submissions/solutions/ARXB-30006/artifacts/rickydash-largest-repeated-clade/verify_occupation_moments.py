"""Verify the million-leaf bounds with direct small-subtree means and independent split powers."""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
import json
from math import comb
from pathlib import Path

from check import clades, harmonic, size, tree_law
from maximum_law import count_moments
from verify_finite_maximum import ceildiv, split_numerators
from verify_occupation_poisson import Reference, contained, negative_exp, reference_zeta, up_root

UNIT = 10 ** 105


def profile_bounds(j):
    a, b = reference_zeta()
    unscaled = harmonic(j - 1) / (j * (j - 1))
    return unscaled / b, unscaled / a


def expected(n, j):
    if j == 1:
        return F(n), F(n)
    if n <= j:
        return (F(n == j),) * 2
    p, P = profile_bounds(j)
    return n * p, min(F(n // j), n * P + n * harmonic(j - 1) / (8 * j * (n - j)))


def small_means(cutoff, j):
    """Keep all oriented splits and round only once per subtree size."""
    rows = [(0, 0)] * j + [(UNIT, UNIT)]
    for s in range(j + 1, cutoff + 1):
        weights, total = split_numerators(s)
        lo = 2 * sum(weights[i] * rows[i][0] for i in range(j, s))
        hi = 2 * sum(weights[i] * rows[i][1] for i in range(j, s))
        rows.append((lo // total, ceildiv(hi, total)))
    return rows


@cache
def sums(n, j):
    cutoff = min(n, 4 * j)
    values = small_means(cutoff, j)
    p, P = profile_bounds(j)
    det = ave = F(0)
    for s in range(1, cutoff + 1):
        a, b = (F(value, UNIT) for value in values[s])
        residual = max(abs(a - s * P), abs(b - s * p))
        ave += expected(n, s)[1] * residual ** 2
        det += (n // s) * residual ** 2
    if cutoff < n:
        tail_sq = (harmonic(j - 1) * (cutoff + 1) / (8 * j * (cutoff + 1 - j))) ** 2
        ave += tail_sq * (n * harmonic(cutoff) / cutoff - 1)
        det += tail_sq * (n - 1)
    return min(F(324 * (n - 1)), 2 * ave), min(F(324 * (n - 1)), 6 * det)


@cache
def moments(n, j):
    cap = n // j
    e, E = expected(n, j)
    v, q = sums(n, j)
    fourth = min(F(1296 * (n - 1)), 5 * up_root(v * q, UNIT))
    low = max(F(0), (e * e - E) / 2)
    high = min(F(comb(cap, 2)), (E * E - e + v) / 2)
    triple = min(F(6 * comb(cap, 3)), E ** 3 + 3 * E * v + min(cap * v, up_root(v, UNIT) * fourth))
    sd = min(cap * up_root(v, UNIT), (E + F(1, 2)) * up_root(v, UNIT) + fourth / 2)
    return low, high, triple, sd


def strict(n, m, unordered, table):
    mu_lo = mu_hi = product = triple = spread = F(0)
    for j in range(m, min(2 * m - 2, n // 2) + 1):
        b, B, T, sd = moments(n, j)
        a, _ = table.conditional_moment(m, j, 1, False)
        p, P = table.conditional_moment(m, j, 2, unordered)
        _, t = table.conditional_moment(m, j, 3, unordered)
        mu_lo += b * p
        mu_hi += B * P
        product += B * (P / a) ** 2 + T * P ** 2 / a
        triple += T * t
        normalized = sd ** 2 + B * (1 / a ** 2 - 1) + T * (1 / a - 1)
        spread += P * up_root(normalized, UNIT)
    low, high = negative_exp(mu_lo, mu_hi)
    c = min(F(1, 2), 1 / mu_lo ** 2) if mu_lo else F(1, 2)
    return max(0, low - product - triple), min(1, high + product + triple + c * spread ** 2)


def small_checks():
    paths = identities = cuts = 0
    for n in range(2, 10):
        law = tree_law(n, False)
        for j in range(2, n + 1):
            e = count_moments(n, j)[0]
            v, q = sums(n, j)
            actual_variance = average_square = fourth = F(0)
            for tree, weight in law.items():
                occurrences = Counter(clades(tree))
                count = sum(k for t, k in occurrences.items() if size(t) == j)
                square = F(0)
                for t, k in occurrences.items():
                    if size(t) > j:
                        change = (count_moments(size(t[0]), j)[0] + count_moments(size(t[1]), j)[0]
                                  - count_moments(size(t), j)[0])
                        square += k * change ** 2
                assert square <= q
                average_square += weight * square
                actual_variance += weight * (count - e) ** 2
                fourth += weight * (count - e) ** 4
                paths += 1
            assert average_square == actual_variance <= v
            assert fourth <= 25 * q * v
            identities += 1
        for cutoff in range(1, n):
            value = sum(count_moments(n, s)[0] for s in range(cutoff + 1, n + 1))
            assert value <= n * harmonic(cutoff) / cutoff - 1
            cuts += 1
    return paths, identities, cuts


def report(path):
    data = json.loads(path.read_text())
    table = Reference(105)
    n = 10 ** 6
    assert sorted(case['order'] for case in data['cases']) == ['ordered', 'unordered']
    required_sizes = {j for case in data['cases'] for cut in case['strict_cdfs']
                      for j in range(cut['m'], 2 * cut['m'] - 1)}
    assert sorted(row['size'] for row in data['count_witnesses']) == sorted(required_sizes)
    for row in data['count_witnesses']:
        v, q = sums(n, row['size'])
        assert v <= row['variance_upper'] and q <= row['pathwise_squared_increment_sum_upper']
    thresholds = certified = 0
    for case in data['cases']:
        assert case['leaves'] == n
        assert [F(row['level']) for row in case['quantiles']] == [
            F(1, 2), F(9, 10), F(19, 20), F(99, 100), F(999, 1000)]
        cdfs = {}
        for row in case['strict_cdfs']:
            m = row['m']
            assert m not in cdfs
            cdfs[m] = strict(n, m, case['order'] == 'unordered', table)
            contained(row['bounds'], cdfs[m])
            thresholds += 1
        for row in case['quantiles']:
            lo, hi = row['true_quantile']
            assert lo == hi and cdfs[lo][1] < F(row['level']) <= cdfs[hi + 1][0]
            certified += 1
    paths, identities, cuts = small_checks()
    return {'verified_million_leaf_quantiles': certified, 'independent_thresholds': thresholds,
            'size_dependent_moment_witnesses': len(data['count_witnesses']),
            'deterministic_tree_and_count_checks': paths, 'exact_martingale_variance_identities': identities,
            'expected_large_clade_count_checks': cuts}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?', default=Path(__file__).with_name('occupation-moments.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.certificate), indent=2))
