"""Verify nested-pair certificates through two tail sums and conditioning on the smaller maximum."""

import argparse
from fractions import Fraction
import json
from math import comb
from pathlib import Path

from check import harmonic
from finite_maximum import ceil_div, exp_negative, ordered_power
from finite_mixture import read_endpoints
from check_windows import unordered_moment
from verify_finite_maximum import GRID, counts_by_descent, lca_pair_counts, restricted_sum
from verify_terminal_poisson import atom_interval, error_interval

PLACES = 53
UNIT = 10 ** PLACES


def enclosed(given, bounds):
    a, b = map(Fraction, given)
    lo, hi = bounds
    assert a <= lo <= hi <= b, (given, str(float(lo)), str(float(hi)))


def power(j, unordered):
    return unordered_moment(j, 2) if unordered else ordered_power(j, 2)


def exponential(bounds):
    a, b = (value * UNIT for value in bounds)
    low, high = exp_negative(a.numerator // a.denominator, ceil_div(b.numerator, b.denominator), PLACES)
    return Fraction(low, UNIT), Fraction(high, UNIT)


def aggregate(jobs):
    lo = hi = Fraction(0)
    for (a, b), p in jobs:
        lo += a * p
        hi += b * p
    return lo, hi


def terminal_tail(n, m, counts, unordered):
    return aggregate((counts[n, j], restricted_sum(m, j, 2, unordered))
                     for j in range(m, min(n // 2, 2 * m - 2) + 1))


def verify_case(c, counts):
    n, unordered = c['leaves'], c['order'] == 'unordered'
    h = n // 2
    new = {0: (0, 0), 1: (0, 0), h + 1: (1, 1)}
    old = {0: (0, 0), h + 1: (1, 1)}
    no_extra = {h + 1: (1, 1)}
    old_tail = (0, 0)
    for m in range(h, 1, -1):
        old_tail = aggregate([(old_tail, 1), (counts[n, m], power(m, unordered))])
        kept = terminal_tail(n, m, counts, unordered)
        discarded = max(0, old_tail[0] - kept[1]), max(0, old_tail[1] - kept[0])
        old[m], new[m], no_extra[m] = exponential(old_tail), exponential(kept), exponential(discarded)
    old[1] = exponential((old_tail[0] + comb(n, 2), old_tail[1] + comb(n, 2)))
    enclosed(c['tv_between_terminal_and_exact_pair_maxima'], error_interval(new, old, h))
    j = c['witness_threshold']
    enclosed(c['strict_cdf_gap_at_witness'], (new[j][0] - old[j][1], new[j][1] - old[j][0]))
    # The removed process is independent of the kept process. Condition on its kept maximum.
    low, high = old[1]
    for j in range(1, h + 1):
        a, b = atom_interval(new, j)
        none_low, none_high = no_extra[j + 1]
        low += a * (1 - none_high)
        high += b * (1 - none_low)
    enclosed(c['disagreement_under_independent_thinning'], (low, high))


def verify_large(c, moments):
    n, j, unordered = c['leaves'], c['size'], c['order'] == 'unordered'
    counts = {key: bounds[0] for key, bounds in moments.items()}
    a, b = terminal_tail(n, j, counts, unordered)
    l, h = terminal_tail(n, j + 1, counts, unordered)
    v, V = aggregate([(counts[n, j], power(j, unordered))])
    # d_j / v_j = 1 - (mu_j - mu_(j+1)) / v_j.
    low, high = 1 - (b - l) / v, 1 - (a - h) / V
    assert 0 < low <= high < 1
    enclosed(c['removed_share'], (low, high))
    enclosed(c['harmonic_squared_times_removed_share'], (harmonic(j) ** 2 * low, harmonic(j) ** 2 * high))


def report(path):
    data = json.loads(path.read_text())
    cases = data['finite_couplings']
    hosts = sorted({c['leaves'] for c in cases})
    assert len({(c['leaves'], c['order']) for c in cases}) == len(cases) == 2 * len(hosts)
    means = counts_by_descent(max(hosts))
    counts = {}
    for j in range(2, max(hosts) // 2 + 1):
        for n, interval in lca_pair_counts(hosts, j, means).items():
            counts[n, j] = tuple(Fraction(k, GRID) for k in interval)
    for case in cases:
        verify_case(case, counts)
    moments = read_endpoints(Path(__file__).with_name('finite-moment-endpoints.json'))
    for case in data['large_host_removed_shares']:
        verify_large(case, moments)
    return {'independent_full_law_distances': len(cases),
            'independent_threshold_witnesses': len(cases),
            'independent_thinning_costs': len(cases),
            'large_host_removal_identities': len(data['large_host_removed_shares'])}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?', default=Path(__file__).with_name('nested-pairs.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.certificate), indent=2))
