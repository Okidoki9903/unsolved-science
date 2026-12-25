"""Compute the threshold-minimal Poisson approximation for repeated critical beta-splitting clades."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from finite_maximum import (
    ceil_div,
    exp_negative,
    interval_strings,
    minimal_power,
    moment_intervals,
    tv_bounds,
)

PLACES = 42
DIGITS = 15
GRID = 10 ** PLACES


def mean_intervals(hosts):
    """Enclose the expected number of matching minimal pairs at every threshold."""
    limit = max(hosts)
    means = {(n, unordered): [[0, 0] for _ in range(n // 2 + 2)]
             for n in hosts for unordered in (False, True)}
    for j in range(2, limit // 2 + 1):
        rows = moment_intervals(limit, j, GRID)
        for m in range((j + 1) // 2 + 1, j + 1):
            for unordered in (False, True):
                weight = minimal_power(m, j, 2, unordered)
                for n in hosts:
                    if 2 * j > n:
                        continue
                    lo, hi = rows[n][2:]
                    target = means[n, unordered][m]
                    target[0] += lo * weight.numerator // weight.denominator
                    target[1] += ceil_div(hi * weight.numerator, weight.denominator)
    return means


def distribution(n, means):
    """Strict CDF P(X < m), including the support endpoints."""
    baseline = int(n >= 2)
    cdf = {m: ((0, 0) if m <= baseline else (GRID, GRID)) for m in range(n + 2)}
    for m in range(2, n // 2 + 1):
        cdf[m] = exp_negative(*means[m], PLACES)
    return cdf


def reference_cdf(n, control):
    assert control['thresholds'] == list(range(2, n // 2 + 1))
    cdf = {m: ((0, 0) if m <= 1 else (GRID, GRID)) for m in range(n + 2)}
    for m, bounds in zip(control['thresholds'], control['probability_below'], strict=True):
        a, b = (Fraction(value) * GRID for value in bounds)
        assert a.denominator == b.denominator == 1
        cdf[m] = (a.numerator, b.numerator)
    return cdf


def report(hosts, controls_path):
    hosts = sorted(set(hosts))
    if not hosts or hosts[0] < 1:
        raise ValueError('host leaf counts must be positive integers')
    controls = {(case['leaves'], case['order']): case
                for case in json.loads(controls_path.read_text())['cases']}
    means = mean_intervals(hosts)
    cases = []
    for n in hosts:
        for unordered in (False, True):
            order = 'unordered' if unordered else 'ordered'
            cdf = distribution(n, means[n, unordered])
            cuts = list(range(2, n // 2 + 1))
            result = {
                'leaves': n, 'order': order, 'thresholds': cuts,
                'probability_below': [interval_strings(cdf[m], PLACES, DIGITS) for m in cuts],
            }
            if (n, order) in controls:
                actual = reference_cdf(n, controls[n, order])
                result['full_law_total_variation'] = interval_strings(
                    tv_bounds(cdf, actual, n, GRID), PLACES, DIGITS)
            cases.append(result)
    return {'grid_decimal_places': PLACES, 'display_decimal_places': DIGITS, 'cases': cases}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hosts', nargs='+', type=int, default=[32, 64, 100])
    parser.add_argument('--control', type=Path, default=Path(__file__).with_name('finite-maximum.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.hosts, args.control), indent=2))
