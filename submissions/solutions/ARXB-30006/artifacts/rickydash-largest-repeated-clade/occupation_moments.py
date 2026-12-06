"""Bounds for million-leaf quantiles using the squared clade-occupation residuals."""

import argparse
from fractions import Fraction as F
from functools import cache
import json
from math import comb
from pathlib import Path

from check import harmonic
from occupation_poisson import (
    LEVELS, ShapePowers, ceil_fraction, finite_cdf, profile, show, sqrt_upper,
    uniform_count_bounds, zeta_two,
)


@cache
def coefficient(j):
    zl, zh = zeta_two()
    return profile(j) / zh, profile(j) / zl


def residual_cap(s, j):
    """Upper bound for |E N_(s,j) - s phi_j|, including leaf and diagonal cases."""
    lo, hi = coefficient(j)
    if s < j:
        return s * hi
    if s == j:
        return 1 - j * lo
    return min(F(s // j) - s * lo, F(s, s - j) * harmonic(j - 1) / (8 * j))


@cache
def mean_bounds(n, j):
    if j == 1:
        return F(n), F(n)
    if n <= j:
        return (F(n == j),) * 2
    lo, hi = coefficient(j)
    return n * lo, min(F(n // j), n * hi + residual_cap(n, j))


@cache
def quadratic_bounds(n, j, unit):
    """Expected and pathwise bounds on the sum of squared split-martingale increments."""
    cutoff = min(n, 4 * j)
    expected = deterministic = 0
    for s in range(1, cutoff + 1):
        square = residual_cap(s, j) ** 2
        expected += ceil_fraction(unit * square * mean_bounds(n, s)[1])
        deterministic += ceil_fraction(unit * square * (n // s))
    if cutoff < n:
        tail = F(cutoff + 1, cutoff + 1 - j) * harmonic(j - 1) / (8 * j)
        expected += ceil_fraction(unit * tail ** 2 * (n * harmonic(cutoff) / cutoff - 1))
        deterministic += ceil_fraction(unit * tail ** 2 * (n - 1))
    coarse = F(324 * (n - 1))
    return min(coarse, F(2 * expected, unit)), min(coarse, F(6 * deterministic, unit))


@cache
def count_bounds(n, j, unit):
    cap = n // j
    e, E = mean_bounds(n, j)
    v, path = quadratic_bounds(n, j, unit)
    fourth_norm = min(F(4 * 324 * (n - 1)), 5 * sqrt_upper(path * v, unit))
    two_low = max(F(0), (e ** 2 - E) / 2)
    two_high = min(F(comb(cap, 2)), (E ** 2 + v - e) / 2)
    central_third = min(cap * v, sqrt_upper(v, unit) * fourth_norm)
    triples = min(F(6 * comb(cap, 3)), E ** 3 + 3 * E * v + central_third)
    pair_variance = min(cap ** 2 * v, ((E + F(1, 2)) * sqrt_upper(v, unit) + fourth_norm / 2) ** 2)
    old = uniform_count_bounds(n, j, unit)
    return (max(two_low, old[0]), min(two_high, old[1]), min(triples, old[2]),
            min(pair_variance, old[3]))


def report(path):
    n = 10 ** 6
    targets = {c['order']: [r['approximation_quantile'][0] for r in c['quantiles']]
               for c in json.loads(path.read_text())['cases'] if c['leaves'] == n}
    assert set(targets) == {'ordered', 'unordered'}
    powers = ShapePowers(80)
    cases = []
    for order, candidates in targets.items():
        cuts = range(min(candidates) - 3, max(candidates) + 5)
        actual = {m: finite_cdf(n, m, order == 'unordered', powers, count_bounds) for m in cuts}
        result = []
        for level, k in zip(LEVELS, candidates, strict=True):
            lo = max([1] + [m for m, bounds in actual.items() if bounds[1] < level])
            hi = min([n // 2] + [m - 1 for m, bounds in actual.items() if bounds[0] >= level])
            assert lo <= hi
            result.append({'level': str(level), 'old_forecast': k, 'true_quantile': [lo, hi]})
        cases.append({'leaves': n, 'order': order, 'quantiles': result,
                      'strict_cdfs': [{'m': m, 'bounds': show(interval)} for m, interval in actual.items()]})
    sizes = sorted({j for c in cases for row in c['strict_cdfs']
                    for j in range(row['m'], 2 * row['m'] - 1)})
    records = []
    for j in sizes:
        v, path_bound = quadratic_bounds(n, j, powers.unit)
        records.append({'size': j, 'variance_upper': ceil_fraction(v),
                        'pathwise_squared_increment_sum_upper': ceil_fraction(path_bound)})
    return {'cases': cases, 'count_witnesses': records}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecasts', type=Path, default=Path(__file__).with_name('occupation-poisson.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.forecasts), indent=2))
