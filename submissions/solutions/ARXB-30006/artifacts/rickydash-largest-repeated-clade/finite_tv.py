"""Enclose full-distribution total variation from finite tree threshold certificates."""

import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path

from check import harmonic, ordered_collision
from check_windows import unordered_moment
from finite_maximum import ceil_div, exp_negative
from finite_mixture import read_endpoints
from finite_tail import GRID, build_moments
from verify_finite_tail import check_witness

PLACES = 18
UNIT = 10 ** PLACES


def grid_pair(low, high):
    return (low.numerator * UNIT // low.denominator,
            ceil_div(high.numerator * UNIT, high.denominator))


def show(x):
    return f'{x // UNIT}.{x % UNIT:0{PLACES}d}'


def proxy_cdf(low, high):
    a, b = grid_pair(low, high)
    return exp_negative(a, b, PLACES)


def geometric_tail(n, last):
    return Fraction(2 * n * n, (last + 1) * 2 ** last)


def check_collision_envelope():
    ratios = [2 ** j * unordered_moment(j, 2) / j for j in range(1, 33)]
    assert max(ratios) <= 4 and harmonic(31) >= 4
    return {'base_sizes': len(ratios), 'maximum_base_ratio': str(max(ratios))}


def host_means(moments, cache_dir):
    by_size = {}
    for n, j in moments:
        by_size.setdefault(j, set()).add(n)
    values = {}
    tests = 0
    for j, hosts in sorted(by_size.items()):
        limit = max(hosts)
        file = cache_dir / f'{j}-{limit}.json.gz' if cache_dir else None
        if file and file.exists():
            with gzip.open(file, 'rt') as stream:
                low, high = json.load(stream)
            low, high = low[:2], high[:2]
        else:
            low = build_moments(limit, j, GRID, False, 1)
            high = build_moments(limit, j, GRID, True, 1)
        tests += check_witness(j, limit, low, high, GRID)
        for n in hosts:
            values[n, j] = Fraction(n*low[1][n], GRID), Fraction(n*high[1][n], GRID)
    return values, tests


def monotone(cdf):
    lower = [v[0] for v in cdf]
    upper = [v[1] for v in cdf]
    for i in range(1, len(cdf)):
        lower[i] = max(lower[i], lower[i-1])
    for i in range(len(cdf)-2, -1, -1):
        upper[i] = min(upper[i], upper[i+1])
    assert all(x <= y for x, y in zip(lower, upper, strict=True))
    return list(zip(lower, upper))


def proxy_boundaries(n, thresholds, moments, means, unordered, kind):
    last = max(j for host, j in moments if host == n)
    low, high = Fraction(0), geometric_tail(n, last)
    cdf = {}
    for j in range(last, min(thresholds)-1, -1):
        s = unordered_moment(j, 2) if unordered else ordered_collision(j)
        if kind == 'exact_pair_mean':
            a, b = moments[n, j][0]
        else:
            ml, mh = means[n, j]
            a, b = ml**2/2, mh**2/2
        low += s*a
        high += s*b
        if j in thresholds:
            cdf[j] = proxy_cdf(low, high)
    return monotone([(0, 0), *(cdf[m] for m in thresholds), (UNIT, UNIT)])


def best_runs(start, stop, weight):
    """Maximum total weight of runs of bins separated by at least one excluded bin."""
    dp = [0] * (stop + 3)
    choice = {}
    for i in range(stop, start-1, -1):
        dp[i] = dp[i+1]
        for j in range(i, stop+1):
            value = weight(i, j) + dp[j+2]
            if value > dp[i]:
                dp[i] = value
                choice[i] = j
    runs = []
    i = start
    while i <= stop:
        if i in choice:
            j = choice[i]
            runs.append([i, j])
            i = j+2
        else:
            i += 1
    assert sum(weight(i, j) for i, j in runs) == dp[start]
    return dp[start], runs


def interval_objectives(actual, proxy):
    def guaranteed(i, j):
        return max(0, actual[j+1][0] - actual[i][1])
    def proxy_upper(i, j):
        return min(UNIT, proxy[j+1][1] - proxy[i][0])
    def lower_weight(i, j):
        return guaranteed(i, j) - proxy_upper(i, j)
    def upper_weight(i, j):
        return proxy_upper(i, j) - guaranteed(i, j)
    return lower_weight, upper_weight


def total_variation(actual, proxy):
    final_bin = len(actual)-2
    lower_weight, upper_weight = interval_objectives(actual, proxy)
    lower, witness = best_runs(0, final_bin, lower_weight)
    excess, _ = best_runs(1, final_bin-1, upper_weight)
    outside = proxy[1][1] + UNIT - proxy[-2][0]
    upper = min(UNIT, excess + outside)
    assert 0 <= lower <= upper
    return lower, upper, witness


def report(moments_path, data_path, cache_dir=None):
    collision = check_collision_envelope()
    moments = read_endpoints(moments_path)
    means, tests = host_means(moments, cache_dir)
    data = json.loads(data_path.read_text())
    cases = []
    for c in data['cases']:
        n, order = c['leaves'], c['order']
        thresholds = [r['threshold'] for r in c['rows']]
        assert thresholds == list(range(min(thresholds), max(thresholds)+1))
        actual = [(0, 0)]
        for r in c['rows']:
            a, b = map(Fraction, r['combined_probability_at_least'])
            actual.append(grid_pair(1-b, 1-a))
        actual = monotone(actual + [(UNIT, UNIT)])
        result = {}
        for kind in ('squared_mean', 'exact_pair_mean'):
            proxy = proxy_boundaries(n, thresholds, moments, means, order == 'unordered', kind)
            low, high, runs = total_variation(actual, proxy)
            result[kind] = {'full_law_total_variation': [show(low), show(high)],
                            'lower_witness_runs_of_collapsed_bins': runs,
                            'proxy_cdf_at_thresholds': [[show(a), show(b)] for a,b in proxy[1:-1]]}
        last = max(j for host, j in moments if host == n)
        cases.append({'leaves': n, 'order': order, 'thresholds': thresholds,
                      'last_rate_size': last, 'omitted_intensity_upper': str(geometric_tail(n, last)),
                      'proxies': result})
    return {'mean_endpoint_inequalities': tests, 'collision_envelope': collision, 'cases': cases}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--moments', type=Path, default=Path('finite-moment-endpoints.json'))
    parser.add_argument('--thresholds', type=Path, default=Path('finite-mixture.json'))
    parser.add_argument('--witness-cache', type=Path, help='optional locally verified moment arrays')
    args = parser.parse_args()
    print(json.dumps(report(args.moments, args.thresholds, args.witness_cache), indent=2))
