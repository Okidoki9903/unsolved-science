"""Host-independent threshold weights and finite repeated-clade quantile bounds."""

import argparse
from fractions import Fraction as F
from functools import cache
import json
from math import comb, isqrt

from check import harmonic, root_split
from finite_maximum import ceil_div
from finite_tail import outward
from verify_finite_maximum import GRID as EXP_GRID, exp_point

LEVELS = (F(1, 2), F(9, 10), F(19, 20), F(99, 100), F(999, 1000))


def floor_fraction(x):
    return x.numerator // x.denominator


def ceil_fraction(x):
    return ceil_div(x.numerator, x.denominator)


@cache
def zeta_two():
    """Machin's identity with two alternating arctangent enclosures."""
    def atan(q):
        x = F(1, q)
        terms = 40
        partial = sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
        return partial, partial + x ** (2 * terms + 1) / (2 * terms + 1)
    a, b = atan(5)
    c, d = atan(239)
    # The endpoints are rounded here to keep subsequent rational arithmetic small.
    unit = 10 ** 43
    lo = (16 * a - 4 * d) ** 2 / 6
    hi = (16 * b - 4 * c) ** 2 / 6
    return F(floor_fraction(unit * lo), unit), F(ceil_fraction(unit * hi), unit)


@cache
def profile(j):
    return harmonic(j - 1) / (j * (j - 1))


class ShapePowers:
    """Nonnegative interval recursions for shape probabilities at a chosen precision."""

    def __init__(self, places):
        self.unit = 10 ** places

    @cache
    def full(self, size, r, unordered):
        if size == 1 or r == 1:
            return self.unit, self.unit
        lo = hi = 0
        for i in range(1, size // 2 + 1):
            a, b = self.split(i, size - i, r, unordered)
            lo += a
            hi += b
        return lo, min(self.unit, hi)

    @cache
    def split(self, i, k, r, unordered):
        assert 1 <= i <= k
        q = root_split(i + k, i)
        if r == 1:
            weight = q if i == k else 2 * q
            return floor_fraction(self.unit * weight), ceil_fraction(self.unit * weight)
        il, ih = self.full(i, r, unordered)
        kl, kh = self.full(k, r, unordered)
        lo, hi = il * kl, ih * kh
        if i < k:
            factor = 2 ** r if unordered else 2
            lo *= factor
            hi *= factor
        elif unordered:
            dl, dh = self.full(i, 2 * r, True)
            factor = 2 ** (r - 1)
            lo = max(0, factor * lo - (factor - 1) * dh * self.unit)
            hi = min(self.unit ** 2, factor * hi - (factor - 1) * dl * self.unit)
        weight = q ** r
        denominator = self.unit * weight.denominator
        return (lo * weight.numerator // denominator,
                ceil_div(hi * weight.numerator, denominator))

    @cache
    def terminal(self, m, j, r, unordered):
        lo = hi = 0
        for i in range(max(1, j - m + 1), j // 2 + 1):
            a, b = self.split(i, j - i, r, unordered)
            lo += a
            hi += b
        return F(lo, self.unit), F(hi, self.unit)


def host_free_weights(limit, unordered, powers):
    """Sum profile(j)^2 times the restricted collision power on k < m <= i+k."""
    lo_change = [0] * (limit + 2)
    hi_change = [0] * (limit + 2)
    for k in range(1, limit):
        for i in range(1, k + 1):
            j = i + k
            lo, hi = powers.split(i, k, 2, unordered)
            factor = profile(j) ** 2
            lo = lo * factor.numerator // factor.denominator
            hi = ceil_div(hi * factor.numerator, factor.denominator)
            start, after = k + 1, min(limit, j) + 1
            lo_change[start] += lo
            lo_change[after] -= lo
            hi_change[start] += hi
            hi_change[after] -= hi
    lo = hi = 0
    weights = {}
    zl, zh = zeta_two()
    for m in range(2, limit + 1):
        lo += lo_change[m]
        hi += hi_change[m]
        assert 0 <= lo <= hi
        weights[m] = F(lo, 2 * powers.unit) / zh ** 2, F(hi, 2 * powers.unit) / zl ** 2
    return weights


def strict_cdf(n, weight):
    a, b = (n * n * x * EXP_GRID for x in weight)
    return (F(exp_point(ceil_fraction(b))[0], EXP_GRID),
            F(exp_point(floor_fraction(a))[1], EXP_GRID))


def show(bounds):
    return [outward(bounds[0], 15, False), outward(bounds[1], 15, True)]


def sqrt_upper(value, unit):
    squared = value * unit ** 2
    root = isqrt(floor_fraction(squared))
    return F(root + (root ** 2 < squared), unit)


def uniform_count_bounds(n, j, unit):
    """Lower/upper pair mean, upper ordered-triple mean and upper pair variance."""
    zl, zh = zeta_two()
    variance = 324 * (n - 1)
    cap = n // j
    mean = min(F(cap), n * profile(j) / zl + 6)
    mean_low = max(F(0), n * profile(j) / zh - 6)
    two = min(F(comb(cap, 2)), (mean ** 2 + variance - mean_low) / 2)
    two_low = max(0, mean_low ** 2 - mean) / F(2)
    six_three = min(F(6 * comb(cap, 3)), mean ** 3 + (3 * mean + cap) * variance)
    deviation = (mean + F(1, 2)) * sqrt_upper(F(variance), unit) + 2 * variance
    pair_variance = min(cap ** 2 * variance, deviation ** 2)
    return two_low, two, six_three, pair_variance


def finite_cdf(n, m, unordered, powers, count_bounds=uniform_count_bounds):
    """Enclose the actual strict CDF from count residuals and conditional factorial moments."""
    mu_lo = mu_hi = first = triples = spread = F(0)
    for j in range(m, min(n // 2, 2 * m - 2) + 1):
        a2_low, a2 = powers.terminal(m, j, 2, unordered)
        a, _ = powers.terminal(m, j, 1, False)
        _, a3 = powers.terminal(m, j, 3, unordered)
        two_low, two, six_three, pair_variance = count_bounds(n, j, powers.unit)
        mu_lo += two_low * a2_low
        mu_hi += two * a2
        first += (two / a ** 2 + six_three / a) * a2 ** 2
        triples += six_three * a3
        # Condition on N_j before taking the variance of the binomially thinned pair count.
        normalized_variance = pair_variance + two * (1 / a ** 2 - 1) + six_three * (1 / a - 1)
        spread += a2 * sqrt_upper(normalized_variance, powers.unit)
    zero_low, zero_high = strict_cdf(1, (mu_lo, mu_hi))
    # c(mu) <= min(1/2, 1/mu^2); this also covers a zero lower endpoint.
    curvature = min(F(1, 2), 1 / mu_lo ** 2) if mu_lo else F(1, 2)
    return (max(0, zero_low - first - triples),
            min(1, zero_high + first + triples + curvature * spread ** 2))


def host_case(n, unordered, powers, weights, limit):
    baseline = int(n > 1)
    h = max(baseline, n // 2)
    cdf = {m: strict_cdf(n, w) for m, w in weights.items() if m <= h}
    cdf[baseline] = (F(0), F(0))
    if h + 1 <= limit:
        cdf[h + 1] = (F(1), F(1))
    cuts = sorted(cdf)
    if cdf[cuts[-1]][0] < LEVELS[-1]:
        return None

    @cache
    def true_cdf(m):
        if m <= baseline:
            return F(0), F(0)
        if m > h:
            return F(1), F(1)
        return finite_cdf(n, m, unordered, powers)

    quantiles = []
    for level in LEVELS:
        first = next(m for m in cuts if cdf[m][1] >= level)
        last = next(m for m in cuts if cdf[m][0] >= level)
        row = {'level': str(level), 'approximation_quantile': [first - 1, last - 1]}
        # Check the two decisive true thresholds. Exact small-host laws are separate controls.
        if first == last:
            k = first - 1
            below, above = true_cdf(k), true_cdf(k + 1)
            row['approximation_strict_cdf_at_candidate'] = show(cdf[k])
            row['approximation_strict_cdf_after_candidate'] = show(cdf[k + 1])
            row['true_strict_cdf_at_candidate'] = show(below)
            row['true_strict_cdf_after_candidate'] = show(above)
            row['true_quantile_certified'] = bool(below[1] < level <= above[0])
        quantiles.append(row)
    return {'leaves': n, 'order': 'unordered' if unordered else 'ordered', 'quantiles': quantiles}


def report(hosts):
    hosts = sorted(set(hosts))
    if not hosts or min(hosts) < 1:
        raise ValueError('host leaf counts must be positive')
    places = max(65, 3 * len(str(max(hosts))) + 38)
    limit = max(8, (5 * max(hosts).bit_length()) // 3 + 8)
    powers = ShapePowers(places)
    while True:
        weights = {u: host_free_weights(limit, u, powers) for u in (False, True)}
        cases = [host_case(n, u, powers, weights[u], limit) for n in hosts for u in (False, True)]
        if all(c is not None for c in cases):
            return {'shape_grid_decimal_places': places, 'largest_threshold_evaluated': limit, 'cases': cases}
        limit *= 2


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hosts', type=int, nargs='+', default=[10 ** 6, 10 ** 12, 10 ** 30])
    args = parser.parse_args()
    print(json.dumps(report(args.hosts), indent=2))
