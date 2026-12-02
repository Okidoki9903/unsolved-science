"""Replay the conditional Poisson brackets with rational exponential enclosures."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from math import comb, factorial
from pathlib import Path

from check import clades, size, tree_law
from finite_mixture import read_endpoints
from verify_finite_maximum import GRID as EXP_GRID, exp_point, restricted_sum
from verify_finite_tail import minimal_shapes, upper_sqrt


@cache
def powers(m, j, unordered):
    return tuple(restricted_sum(m, j, r, unordered) for r in (1, 2, 3))


def exact_exp_interval(low, high):
    x = low * EXP_GRID
    y = high * EXP_GRID
    lo = x.numerator // x.denominator
    hi = -(-y.numerator // y.denominator)
    return Fraction(exp_point(hi)[0], EXP_GRID), Fraction(exp_point(lo)[1], EXP_GRID)


def recompute(moments, n, m, unordered):
    mean = [Fraction(0), Fraction(0)]
    product = overlap = deviations = Fraction(0)
    for j in range(m, min(n // 2, 2 * m - 2) + 1):
        a, q, t = powers(m, j, unordered)
        (al, ah), (_, bh), (_, ch) = moments[n, j]
        mean[0] += al * q
        mean[1] += ah * q
        product += q ** 2 * (ah / a ** 2 + 6 * bh / a)
        overlap += 6 * bh * t
        # Factor out a^2 from the variance before bounding the square root.
        radicand = ah + 6 * a * bh + a ** 2 * (6 * ch - al ** 2)
        deviations += q * upper_sqrt(radicand) / a
    low, high = mean
    zlo, zhi = exact_exp_interval(low, high)
    curvature = Fraction(1, 2)
    if low > 0:
        at_low = exact_exp_interval(low, low)[0]
        curvature = min(curvature, (1 - (1 + low) * at_low) / low ** 2)
    variance = deviations ** 2
    width = product + overlap
    return (max(Fraction(0), 1 - zhi - width - curvature * variance),
            min(Fraction(1), 1 - zlo + width), product, overlap, variance,
            curvature * variance, low, high)


def small_models():
    trees = thresholds = thinnings = 0
    for u, cutoff in [(False, 9), (True, 12)]:
        for n in range(2, cutoff + 1):
            law = tree_law(n, u)
            trees += len(law)
            for m in range(2, n // 2 + 1):
                js = range(m, min(n // 2, 2 * m - 2) + 1)
                counts = {j: [Fraction(0)] * 3 for j in js}
                terminals = {j: [Fraction(0)] * 3 for j in js}
                intensity = squared = matches = event = first = second = Fraction(0)
                for shape, mass in law.items():
                    sizes = Counter(size(t) for t in clades(shape))
                    occurrences = Counter(minimal_shapes(shape, m))
                    marked = Counter()
                    for t, k in occurrences.items():
                        marked[size(t)] += k
                    value = b1 = b2 = Fraction(0)
                    for j in js:
                        a, q, p3 = powers(m, j, u)
                        k = marked[j]
                        for r in (2, 3, 4):
                            counts[j][r - 2] += mass * comb(sizes[j], r)
                            terminals[j][r - 2] += mass * comb(k, r)
                        s2, s3 = q / a ** 2, p3 / a ** 3
                        value += comb(k, 2) * s2
                        b1 += comb(k, 2) * (2 * k - 3) * s2 ** 2
                        b2 += 6 * comb(k, 3) * s3
                    w = sum(comb(k, 2) for k in occurrences.values())
                    intensity += mass * value
                    squared += mass * value ** 2
                    matches += mass * w
                    event += mass * bool(w)
                    first += mass * b1
                    second += mass * b2
                values = {}
                for j in js:
                    a = powers(m, j, u)[0]
                    values[n, j] = [(v, v) for v in counts[j]]
                    for r in (2, 3, 4):
                        assert terminals[j][r - 2] == a ** r * counts[j][r - 2]
                        thinnings += 1
                l, h, p, b, v, _, ml, mh = recompute(values, n, m, u)
                assert ml == mh == intensity == matches
                assert first == p and second == b
                assert squared - intensity ** 2 <= v and l <= event <= h
                thresholds += 1
    return {'enumerated_trees': trees, 'exact_mixture_profiles': thresholds,
            'factorial_thinning_identities': thinnings}


def verify(moments, baseline, certificate, full_law):
    bsrc = {(c['leaves'], c['order']): c for c in baseline['cases']}
    exact = {(c['leaves'], c['order']): dict(zip(c['thresholds'], c['probability_below'], strict=True))
             for c in full_law['cases']}
    checked = quantiles = fully_known = checks100 = improvements = 0
    special = {}
    for c in certificate['cases']:
        n, order = c['leaves'], c['order']
        old = bsrc[n, order]
        by_m = {}
        assert [r['threshold'] for r in c['rows']] == [r['threshold'] for r in old['rows']]
        for row, prior in zip(c['rows'], old['rows'], strict=True):
            m = row['threshold']
            low, high, b1, b2, v, mix, ml, mh = recompute(moments, n, m, order == 'unordered')
            components = [row[k] for k in ('dependency_product_upper', 'shared_vertex_upper',
                          'intensity_variance_upper', 'mixing_penalty_upper')]
            assert all(a <= Fraction(z) for a, z in zip((b1, b2, v, mix), components, strict=True))
            cl, ch = map(Fraction, row['conditional_poisson'])
            assert cl <= low <= high <= ch
            original_low, original_high = map(Fraction, prior['probability_at_least'])
            published_low, published_high = map(Fraction, row['combined_probability_at_least'])
            assert published_low <= max(low, original_low)
            assert published_high >= min(high, original_high)
            assert original_low <= published_low <= published_high <= original_high
            by_m[m] = published_low, published_high
            improvements += published_low > original_low or published_high < original_high
            if (n, order) in exact:
                a, b = map(Fraction, exact[n, order][m])
                assert max(1-b, published_low) <= min(1-a, published_high)
                checks100 += 1
            if (n, order, m) == (10000, 'unordered', 16):
                # A short, deliberately coarser rational sign certificate.
                x = Fraction(82863, 100000)
                assert x < ml and b1 + b2 < Fraction(4595, 100000) and v < Fraction(3397, 100000)
                upper_exp = sum((-x) ** i / factorial(i) for i in range(9))
                assert upper_exp < Fraction(43665, 100000)
                coarse = 1 - Fraction(43665, 100000) - Fraction(4595, 100000) - Fraction(3397, 200000)
                assert coarse > Fraction(1, 2)
                special['coarse_lower_at_16'] = str(coarse)
            if (n, order, m) == (10000, 'unordered', 17):
                assert mh < Fraction(31468, 100000) < Fraction(1, 2)
                special['first_moment_upper_at_17'] = '0.31468'
            checked += 1
        for label, qq in c['quantiles'].items():
            p = Fraction(label)
            lo = max([1] + [m for m, (a, b) in by_m.items() if 1 - a < p])
            hi = min([n//2] + [m-1 for m, (a, b) in by_m.items() if 1 - b >= p])
            assert [lo, hi] == qq
            quantiles += 1
            fully_known += lo == hi
    return {'brackets': checked, 'strictly_tighter_brackets': improvements,
            'quantile_intervals': quantiles, 'singleton_quantiles': fully_known,
            'comparisons_to_full_100_leaf_distribution': checks100, **special}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--moments', type=Path, default=Path('finite-moment-endpoints.json'))
    parser.add_argument('--tail', type=Path, default=Path('finite-tail.json'))
    parser.add_argument('--certificate', type=Path, default=Path('finite-mixture.json'))
    parser.add_argument('--full-law', type=Path, default=Path('finite-maximum.json'))
    args = parser.parse_args()
    def read(path):
        return json.loads(path.read_text())
    result = verify(read_endpoints(args.moments), read(args.tail), read(args.certificate),
                    read(args.full_law))
    print(json.dumps({**result, **small_models()}, indent=2))
