"""Independent interval calculation for the occupation approximation and its finite quantiles."""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
import json
from math import comb, isqrt
from pathlib import Path

from check import clades, harmonic, size, tree_law
from finite_maximum import exp_negative
from verify_finite_maximum import ceildiv, split_numerators


class Reference:
    """Sum oriented splits with a single denominator before rounding."""

    def __init__(self, places):
        self.grid = 10 ** places

    @cache
    def full(self, j, r, unordered):
        if j == 1 or r == 1:
            return self.grid, self.grid
        return self.restricted(j, j, r, unordered)

    @cache
    def restricted(self, m, j, r, unordered):
        raw, den = split_numerators(j)
        low = high = 0
        factor = 2 ** (r - 1) if unordered else 1
        for i in range(max(1, j - m + 1), min(j, m)):
            k = j - i
            a, b = self.full(i, r, unordered)
            c, d = self.full(k, r, unordered)
            w = raw[i] ** r
            low += w * a * c
            high += w * b * d
        low *= factor
        high *= factor
        if factor > 1 and j % 2 == 0 and j // 2 < m:
            h = j // 2
            a, b = self.full(h, 2 * r, unordered)
            w = (factor - 1) * raw[h] ** r * self.grid
            low -= w * b
            high -= w * a
        denom = self.grid * den ** r
        return max(0, low // denom), min(self.grid, ceildiv(high, denom))

    def conditional_moment(self, m, j, r, unordered):
        return tuple(F(v, self.grid) for v in self.restricted(m, j, r, unordered))

    @cache
    def cancelled_kernel(self, m, unordered):
        lo = hi = 0
        for k in range(1, m):
            for i in range(max(1, m - k), k + 1):
                a, b = self.full(i, 2, unordered)
                c, d = self.full(k, 2, unordered)
                low, high = a * c, b * d
                if i < k:
                    multiplicity = 4 if unordered else 2
                    low *= multiplicity
                    high *= multiplicity
                elif unordered:
                    e, f = self.full(i, 4, True)
                    low, high = max(0, 2 * low - f * self.grid), 2 * high - e * self.grid
                den = self.grid * (i * k * (i + k - 1)) ** 2
                lo += low // den
                hi += ceildiv(high, den)
        zl, zh = reference_zeta()
        return F(lo, 8 * self.grid) / zh ** 2, F(hi, 8 * self.grid) / zl ** 2


@cache
def reference_zeta():
    # pi/4 = atan(1/2) + atan(1/3). An even number of terms gives a lower bound.
    def two_terms(q):
        x = F(1, q)
        terms = 140
        value = sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
        return value, value + x ** (2 * terms + 1) / (2 * terms + 1)
    a, b = two_terms(2)
    c, d = two_terms(3)
    grid = 10 ** 70
    low, high = (4 * (a + c)) ** 2 * grid / 6, (4 * (b + d)) ** 2 * grid / 6
    return F(low.numerator // low.denominator, grid), F(ceildiv(high.numerator, high.denominator), grid)


def negative_exp(a, b):
    grid = 10 ** 60
    # e > 2, so exponents above this threshold have size below one unit.
    limit = grid.bit_length()
    if a >= limit:
        return F(0), F(1, grid)
    x, y = grid * a, grid * min(b, F(limit))
    lo, hi = exp_negative(x.numerator // x.denominator, ceildiv(y.numerator, y.denominator), 60)
    return F(0 if b > limit else lo, grid), F(hi, grid)


def up_root(x, grid):
    lower = isqrt(x.numerator * grid ** 2 // x.denominator)
    upper = lower if lower ** 2 * x.denominator == x.numerator * grid ** 2 else lower + 1
    return F(upper, grid)


@cache
def bounds(n, m, unordered, table):
    if m <= int(n > 1):
        return (F(0), F(0)), (F(0), F(0))
    if m > max(int(n > 1), n // 2):
        return (F(1), F(1)), (F(1), F(1))
    coef = table.cancelled_kernel(m, unordered)
    proxy = negative_exp(*(n ** 2 * v for v in coef))
    zlo, zhi = reference_zeta()
    v = 324 * (n - 1)
    mu0 = mu1 = neighborhood = spread = F(0)
    for j in range(m, min(n // 2, 2 * m - 2) + 1):
        cap = n // j
        center = n * harmonic(j - 1) / (j * (j - 1))
        e = max(F(0), center / zhi - 6)
        E = min(F(cap), center / zlo + 6)
        b = max(F(0), (e ** 2 - E) / 2)
        B = min(F(comb(cap, 2)), (E ** 2 + v - e) / 2)
        T = min(F(6 * comb(cap, 3)), E ** 3 + (cap + 3 * E) * v)
        a, _ = table.conditional_moment(m, j, 1, False)
        l, h = table.conditional_moment(m, j, 2, unordered)
        _, third = table.conditional_moment(m, j, 3, unordered)
        mu0 += b * l
        mu1 += B * h
        neighborhood += B * (h / a) ** 2 + T * (h ** 2 / a + third)
        sd = min(cap * up_root(F(v), table.grid), (E + F(1, 2)) * up_root(F(v), table.grid) + 2 * v)
        spread += (h / a ** 2) * up_root(
            a ** 4 * sd ** 2 + B * (a ** 2 - a ** 4) + T * (a ** 3 - a ** 4), table.grid)
    zero = negative_exp(mu0, mu1)
    remainder = min(F(1, 2), 1 / mu0 ** 2) if mu0 else F(1, 2)
    true = max(0, zero[0] - neighborhood), min(1, zero[1] + neighborhood + remainder * spread ** 2)
    return proxy, true


def check_inputs(table):
    comparisons = trees = 0
    for unordered, last in [(False, 9), (True, 12)]:
        for j in range(2, last + 1):
            mass = Counter()
            for tree, p in tree_law(j, unordered).items():
                k = max(size(t) for t in tree)
                for m in range(k + 1, j + 1):
                    for r in (1, 2, 3, 4):
                        mass[m, r] += p ** r
                trees += 1
            for m in range((j + 1) // 2 + 1, j + 1):
                for r in (1, 2, 3, 4):
                    low, high = table.conditional_moment(m, j, r, unordered)
                    assert low <= mass[m, r] <= high
                    comparisons += 1
    # Verify the variance and fourth-moment envelopes from exact small count distributions.
    count_checks = 0
    for n in range(2, 10):
        frequencies = [Counter() for _ in range(n + 1)]
        for tree, p in tree_law(n, False).items():
            counts = Counter(size(t) for t in clades(tree))
            for j in range(2, n + 1):
                frequencies[j][counts[j]] += p
        for j in range(2, n + 1):
            law = frequencies[j]
            e = sum(p * k for k, p in law.items())
            v = 324 * (n - 1)
            assert sum(p * (k - e) ** 2 for k, p in law.items()) <= v
            assert sum(p * (k - e) ** 4 for k, p in law.items()) <= 16 * v ** 2
            count_checks += 1
    return trees, comparisons, count_checks


def contained(encoded, value):
    lo, hi = map(F, encoded)
    assert lo <= value[0] <= value[1] <= hi, (encoded, tuple(float(x) for x in value))


def report(path):
    data = json.loads(path.read_text())
    table = Reference(data['shape_grid_decimal_places'] + 25)
    verified = certified = interval_checks = 0
    for case in data['cases']:
        n, unordered = case['leaves'], case['order'] == 'unordered'
        for row in case['quantiles']:
            level = F(row['level'])
            k, last = row['approximation_quantile']
            if k < last:
                low = bounds(n, k, unordered, table)[0]
                high = bounds(n, last + 1, unordered, table)[0]
                assert low[1] < level <= high[0]
                verified += 1
                continue
            assert k == last
            left, right = bounds(n, k, unordered, table), bounds(n, k + 1, unordered, table)
            assert left[0][1] < level <= right[0][0]
            for prefix, index in [('approximation', 0), ('true', 1)]:
                contained(row[prefix + '_strict_cdf_at_candidate'], left[index])
                contained(row[prefix + '_strict_cdf_after_candidate'], right[index])
            flag = left[1][1] < level <= right[1][0]
            assert flag == row['true_quantile_certified']
            certified += flag
            verified += 1
            interval_checks += 4
    trees, powers, moments = check_inputs(table)
    return {'quantiles_checked': verified, 'true_quantiles_certified': certified,
            'adjacent_probability_intervals_checked': interval_checks,
            'trees_for_restricted_powers': trees, 'exact_restricted_power_checks': powers,
            'exact_count_moment_checks': moments}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?', default=Path(__file__).with_name('occupation-poisson.json'))
    args = parser.parse_args()
    print(json.dumps(report(args.certificate), indent=2))
