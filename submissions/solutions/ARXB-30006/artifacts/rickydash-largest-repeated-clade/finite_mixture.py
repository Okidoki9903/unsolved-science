"""Finite Poisson error for collisions among disjoint threshold-minimal clades."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from finite_maximum import ceil_div, exp_negative, minimal_power
from finite_tail import LEVELS, outward, quantile_bounds, root_upper


def read_endpoints(path):
    with path.open() as stream:
        document = json.load(stream)
    assert document['orders'] == [2, 3, 4]
    scale = int(document['grid'])
    moments = {}
    for n, j, bounds in document['records']:
        key = n, j
        assert key not in moments and len(bounds) == 3
        moments[key] = [(Fraction(int(low), scale), Fraction(int(high), scale))
                        for low, high in bounds]
        assert all(0 <= low <= high for low, high in moments[key])
    return moments


def zero_probability(mean_lo, mean_hi):
    places = 60
    scale = 10 ** places
    lower_arg = mean_lo.numerator * scale // mean_lo.denominator
    upper_arg = ceil_div(mean_hi.numerator * scale, mean_hi.denominator)
    low, high = exp_negative(lower_arg, upper_arg, places)
    return Fraction(low, scale), Fraction(high, scale)


def mixture_bracket(n, m, unordered, moments):
    mean_lo = mean_hi = neighborhood = shared = sd_sum = Fraction(0)
    for j in range(m, min(n // 2, 2 * m - 2) + 1):
        (count2_lo, count2_hi), (_, count3_hi), (_, count4_hi) = moments[n, j]
        a = minimal_power(m, j, 1, unordered)
        pair = minimal_power(m, j, 2, unordered)
        triple = minimal_power(m, j, 3, unordered)
        conditional_pair = pair / a ** 2
        chosen2_lo = count2_lo * a ** 2
        chosen2_hi = count2_hi * a ** 2
        chosen3_hi = count3_hi * a ** 3
        chosen4_hi = count4_hi * a ** 4
        mean_lo += count2_lo * pair
        mean_hi += count2_hi * pair
        neighborhood += (chosen2_hi + 6 * chosen3_hi) * conditional_pair ** 2
        shared += 6 * count3_hi * triple
        var_hi = chosen2_hi + 6 * chosen3_hi + 6 * chosen4_hi - chosen2_lo ** 2
        sd_sum += conditional_pair * root_upper(var_hi, 10 ** 40)
    zero_lo, zero_hi = zero_probability(mean_lo, mean_hi)
    variance = sd_sum ** 2
    curvature = Fraction(1, 2)
    if mean_lo > 0:
        curvature = min(curvature, (1 - (1 + mean_lo) * zero_lo) / mean_lo ** 2)
    assert 0 <= curvature <= Fraction(1, 2)
    delta = neighborhood + shared
    lower = max(Fraction(0), 1 - zero_hi - delta - curvature * variance)
    upper = min(Fraction(1), 1 - zero_lo + delta)
    assert lower <= upper
    return lower, upper, neighborhood, shared, variance, curvature * variance


def report(endpoint_path, tail_path):
    moments = read_endpoints(endpoint_path)
    baseline = json.loads(tail_path.read_text())
    cases = []
    for original in baseline['cases']:
        n, order = original['leaves'], original['order']
        combined = {}
        rows = []
        for old in original['rows']:
            m = old['threshold']
            lo, hi, b1, b2, variance, mixing = mixture_bracket(n, m, order == 'unordered', moments)
            old_lo, old_hi = map(Fraction, old['probability_at_least'])
            low = max(old_lo, lo)
            high = min(old_hi, hi)
            assert low <= high
            combined[m] = low, high
            rows.append({'threshold': m,
                         'conditional_poisson': [outward(lo, 15, False), outward(hi, 15, True)],
                         'combined_probability_at_least': [outward(low, 15, False), outward(high, 15, True)],
                         'dependency_product_upper': outward(b1, 15, True),
                         'shared_vertex_upper': outward(b2, 15, True),
                         'intensity_variance_upper': outward(variance, 15, True),
                         'mixing_penalty_upper': outward(mixing, 15, True)})
        cases.append({'leaves': n, 'order': order,
                      'quantiles': quantile_bounds(n, combined, LEVELS), 'rows': rows})
    return {'cases': cases}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--moments', type=Path, default=Path('finite-moment-endpoints.json'))
    parser.add_argument('--tail', type=Path, default=Path('finite-tail.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.moments, args.tail), indent=2))
