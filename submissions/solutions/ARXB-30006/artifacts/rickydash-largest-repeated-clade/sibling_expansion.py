"""Sibling-size coefficients and finite lattice effects for the largest repeated clade."""

import argparse
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path

from check import harmonic
from occupation_poisson import ShapePowers, host_free_weights, profile, show, strict_cdf, zeta_two


def coefficients(powers, unordered, limit):
    factor = F(1) if unordered else F(1, 2)
    bounds = []
    for r in range(4):
        lo = hi = F(0)
        for i in range(1, limit + 1):
            a, b = powers.full(i, 2, unordered)
            weight = factor * F(i) ** (r - 2) / powers.unit
            lo += weight * a
            hi += weight * b
        k = limit + 1
        ratio = F(k + 1, k) ** max(0, r - 1) / 2
        tail = factor * 4 * F(k) ** (r - 1) / (2 ** k * (1 - ratio))
        bounds.append((lo, hi + tail))
    return bounds


def truncated_share(j, terms, constants):
    lower = upper = F(0)
    for r, (a, b) in enumerate(constants[:terms]):
        weight = F((-1) ** r * (r + 1), (j - 1) ** r)
        lower += min(weight * a, weight * b)
        upper += max(weight * a, weight * b)
    h2 = harmonic(j - 1) ** 2
    return max(0, min(1, lower / h2)), max(0, min(1, upper / h2))


def tail_coefficients(unordered, powers, constants, terms, limit):
    zl, zh = zeta_two()
    # phi_j <= 1/j and S_j <= 4*j*2^-j.
    low, high = F(0), F(2, (limit + 1) * 2 ** limit)
    result = {}
    for j in range(limit, 1, -1):
        a, b = powers.full(j, 2, unordered)
        rlo, rhi = truncated_share(j, terms, constants)
        base = profile(j) ** 2 / (2 * powers.unit)
        low += base * a * (1 - rhi) / zh ** 2
        high += base * b * (1 - rlo) / zl ** 2
        result[j] = low, high
    return result


def tv(left, right):
    lo = hi = F(0)
    for a, b, c, d in zip(left, left[1:], right, right[1:]):
        lower = b[0] - a[1] - d[1] + c[0]
        upper = b[1] - a[0] - d[0] + c[1]
        lo += max(0, lower, -upper)
        hi += max(abs(lower), abs(upper))
    return lo / 2, min(F(1), hi / 2)


def modulator(n, weights):
    def value(m):
        a, b = weights[m]
        low, high = strict_cdf(n, (a, b))
        return n * n * a * low, n * n * b * high

    crossing = next(m for m in range(2, max(weights))
                    if n * n * weights[m][0] >= 1 >= n * n * weights[m + 1][1])
    values = [value(crossing), value(crossing + 1)]
    return {'leaves': str(n), 'straddling_thresholds': [crossing, crossing + 1],
            'max_x_exp_minus_x': show((max(x[0] for x in values), max(x[1] for x in values)))}


def report(path):
    actual = json.loads(path.read_text())['cases']
    powers = ShapePowers(140)
    out = []
    for unordered in (False, True):
        order = 'unordered' if unordered else 'ordered'
        constants = coefficients(powers, unordered, 118)
        exp_one = strict_cdf(1, (F(1), F(1)))
        rows = [{'r': r, 'kappa': show((a, b)), 'normalized_limsup': show(
            ((r + 1) * a * exp_one[0], (r + 1) * b * exp_one[1]))}
                for r, (a, b) in enumerate(constants)]
        tails = [tail_coefficients(unordered, powers, constants, terms, 125) for terms in range(4)]
        comparisons = []
        for c in actual:
            if c['order'] != order:
                continue
            n = c['leaves']
            truth = [(F(0), F(0))] + [tuple(map(F, p)) for p in c['probability_below']] + [(F(1), F(1))]
            errors = []
            for rates in tails:
                proxy = [(F(0), F(0))] + [strict_cdf(n, rates[m]) for m in c['thresholds']] + [(F(1), F(1))]
                errors.append(show(tv(truth, proxy)))
            comparisons.append({'leaves': n, 'true_tv_for_terms_0_to_3': errors})
        weights = host_free_weights(175, unordered, powers)
        hosts = [10 ** 6, 10 ** 12, 10 ** 30]
        tuned = []
        for m in (20, 40, 80):
            mid = sum(weights[m]) / 2
            n = isqrt(mid.denominator // mid.numerator) + 1
            tuned.append({'target_threshold': m, **modulator(n, weights)})
        out.append({'order': order, 'coefficients': rows, 'finite_true_errors': comparisons,
                    'lattice_factors': [modulator(n, weights) for n in hosts], 'tuned_hosts': tuned})
    return {'cases': out}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact-law', type=Path, default=Path(__file__).with_name('finite-maximum.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.exact_law), indent=2))
