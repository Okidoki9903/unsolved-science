"""Replay the finite maximum using marked-subtree coefficients and signed differences."""

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import factorial, lcm
from pathlib import Path

from check import clades, size as leaf_count, tree_law
from check_windows import unordered_moment
from finite_maximum import ordered_power

GRID = 10 ** 75


def ceildiv(x, y):
    return -(-x // y)


@cache
def split_numerators(n):
    common = lcm(*range(1, n))
    weights = [0] + [common // i + common // (n - i) for i in range(1, n)]
    return weights, sum(weights)


def primes(count):
    result = []
    candidate = 2
    while len(result) < count:
        if all(candidate % p for p in result if p * p <= candidate):
            result.append(candidate)
        candidate += 1
    return result


def marked_polynomials(limit, m, last, encodings):
    """Coefficient lower bounds, with a separate upper evaluation at all variables one."""
    rows = [{1: GRID} for _ in range(m)]
    totals = [GRID] * m
    for n in range(m, limit + 1):
        raw, denominator = split_numerators(n)
        accum = defaultdict(int)
        total = 0
        for i in range(1, n // 2 + 1):
            k = n - i
            w = raw[i] * (1 if i == k else 2)
            total += w * totals[i] * totals[k]
            for u, p in rows[i].items():
                weighted = w * p
                for v, q in rows[k].items():
                    accum[u * v] += weighted * q
        if n <= last:
            # A selected root is possible exactly on the splits with both children below m.
            root_weight = sum(raw[i] for i in range(n - m + 1, m))
            increment = root_weight * GRID ** 2
            accum[encodings[n - m]] += increment
            total += increment
        unit = denominator * GRID
        row = {key: v // unit for key, v in accum.items() if v >= unit}
        rows.append(row)
        totals.append(ceildiv(total, unit))
        assert sum(row.values()) <= totals[-1]
    return rows, totals


def restricted_sum(m, j, r, unordered):
    """Subtract all nonterminal shapes from the full power sum. Their split is unbalanced."""
    power = unordered_moment if unordered else ordered_power
    total = power(j, r)
    raw, denominator = split_numerators(j)
    for big in range(m, j):
        small = j - big
        assert small < m <= big
        q = Fraction(raw[small], denominator)
        orientations = (2 * q) ** r if unordered else 2 * q ** r
        total -= orientations * power(small, r) * power(big, r)
    return total


def differences(m, j, max_k, unordered):
    """Derivatives at zero of exp(-z) times the distinct-draw generating polynomial."""
    a = restricted_sum(m, j, 1, unordered)
    normalized = [Fraction(0), Fraction(0)]
    values = [Fraction(1), Fraction(0)]
    for k in range(2, max_k + 1):
        normalized.append(restricted_sum(m, j, k, unordered) / a ** k)
        values.append(sum((-1) ** (r - 1) * (factorial(k - 1) // factorial(k - r))
                          * normalized[r] * values[k - r] for r in range(2, k + 1)))
    assert all(abs(v) <= 2 ** k for k, v in enumerate(values))
    return [(v.numerator * GRID // v.denominator, ceildiv(v.numerator * GRID, v.denominator))
            for v in values]


def signed_weights(limit, m, last, prime_list, unordered):
    weights = [(0, 1, GRID, GRID)]
    for j, prime in zip(range(m, last + 1), prime_list):
        ds = differences(m, j, limit // j, unordered)
        extended = list(weights)
        for used, key, low, high in weights:
            for k in range(2, (limit - used) // j + 1):
                dl, dh = ds[k]
                bounds = [x * y for x in (low, high) for y in (dl, dh)]
                extended.append((used + j * k, key * prime ** k,
                                 min(bounds) // GRID, ceildiv(max(bounds), GRID)))
        weights = extended
    return weights


def independent_cdfs(hosts):
    limit = max(hosts)
    output = {(n, u): {m: (0, 0) if m <= 1 else (GRID, GRID) for m in range(n + 2)}
              for n in hosts for u in (False, True)}
    for m in range(2, limit // 2 + 1):
        last = min(2 * m - 2, limit // 2)
        prime_list = primes(last - m + 1)
        rows, totals = marked_polynomials(limit, m, last, prime_list)
        for u in (False, True):
            weights = signed_weights(limit, m, last, prime_list, u)
            for n in hosts:
                if n < 2 * m:
                    continue
                row = rows[n]
                low = high = 0
                for used, key, dl, dh in weights:
                    if used <= n:
                        coeff = row.get(key, 0)
                        low += coeff * dl
                        high += coeff * dh
                lost = (totals[n] - sum(row.values())) * (1 << (n // m))
                output[n, u][m] = (max(0, low // GRID - lost),
                                    min(GRID, ceildiv(high, GRID) + lost))
    return output


def exp_point(x):
    if x == 0:
        return GRID, GRID
    # e > 2, so such tails are smaller than one grid unit.
    if x >= GRID * GRID.bit_length():
        return 0, 1
    divisor = GRID
    halvings = 0
    while 4 * x > divisor:
        divisor *= 2
        halvings += 1
    tl = th = lower_sum = upper_sum = GRID
    lower, upper = 0, GRID
    for r in range(1, 201):
        tl = tl * x // (r * divisor)
        th = ceildiv(th * x, r * divisor)
        if r % 2:
            lower_sum -= th
            upper_sum -= tl
            lower = lower_sum
        else:
            lower_sum += tl
            upper_sum += th
            upper = upper_sum
            if th <= 1:
                break
    else:
        raise ArithmeticError('alternating exponential bound did not terminate')
    for _ in range(halvings):
        lower = lower * lower // GRID
        upper = ceildiv(upper * upper, GRID)
    return max(0, lower), min(GRID, upper)


def counts_by_descent(limit):
    """Mean size counts from propagation down the tree, with both endpoints rounded out."""
    means = [[(0, 0)] * (limit + 1) for _ in range(limit + 1)]
    for n in range(1, limit + 1):
        row = means[n]
        row[n] = (GRID, GRID)
        for l in range(n, 1, -1):
            raw, den = split_numerators(l)
            lo, hi = row[l]
            for i in range(1, l):
                a, b = row[i]
                row[i] = (a + 2 * raw[i] * lo // den, b + ceildiv(2 * raw[i] * hi, den))
    return means


def lca_pair_counts(hosts, j, means):
    """Count equal-size potential pairs at their unique lowest common ancestor."""
    limit = max(hosts)
    crossed = [(0, 0)] * (limit + 1)
    for l in range(2 * j, limit + 1):
        raw, den = split_numerators(l)
        low = high = 0
        for i in range(j, l - j + 1):
            al, ah = means[i][j]
            bl, bh = means[l - i][j]
            low += raw[i] * al * bl
            high += raw[i] * ah * bh
        crossed[l] = (low // (den * GRID), ceildiv(high, den * GRID))
    pairs = {}
    for n in hosts:
        if j <= n:
            pl = sum(means[n][l][0] * crossed[l][0] for l in range(2 * j, n + 1)) // GRID
            ph = ceildiv(sum(means[n][l][1] * crossed[l][1] for l in range(2 * j, n + 1)), GRID)
            pairs[n] = pl, ph
    return pairs


def lca_proxy(hosts):
    limit = max(hosts)
    means = counts_by_descent(limit)
    output = {}
    for n in hosts:
        for u in (False, True):
            for kind in ('squared_mean', 'exact_pair_mean'):
                output[n, u, kind] = {0: (0, 0), n + 1: (GRID, GRID)}
    tails = {key: (0, 0) for key in output}
    for j in range(limit, 0, -1):
        for n, (pl, ph) in lca_pair_counts(hosts, j, means).items():
            ml, mh = means[n][j]
            for u in (False, True):
                p = unordered_moment(j, 2) if u else ordered_power(j, 2)
                for kind, low, high, den in [('exact_pair_mean', pl, ph, 1),
                                             ('squared_mean', ml * ml, mh * mh, 2 * GRID)]:
                    key = n, u, kind
                    sl, sh = tails[key]
                    sl += low * p.numerator // (den * p.denominator)
                    sh += ceildiv(high * p.numerator, den * p.denominator)
                    tails[key] = sl, sh
                    output[key][j] = exp_point(sh)[0], exp_point(sl)[1]
    return output


def check_small_trees():
    checked = trees = 0
    for unordered, limit in [(False, 10), (True, 14)]:
        actual = independent_cdfs(list(range(2, limit + 1)))
        for n in range(2, limit + 1):
            law = Counter()
            for tree, weight in tree_law(n, unordered).items():
                mult = Counter(clades(tree))
                largest = max(leaf_count(t) for t, count in mult.items() if count >= 2)
                law[largest] += weight
                trees += 1
            for m in range(1, n + 2):
                value = sum(v for j, v in law.items() if j < m) * GRID
                lo, hi = actual[n, unordered][m]
                assert lo <= value <= hi
                checked += 1
    return trees, checked


def interval_distance(a, b, n):
    lower = upper = 0
    for j in range(n + 1):
        l = a[j + 1][0] - a[j][1] - b[j + 1][1] + b[j][0]
        h = a[j + 1][1] - a[j][0] - b[j + 1][0] + b[j][1]
        lower += max(0, l, -h)
        upper += max(abs(l), abs(h))
    return lower // 2, ceildiv(upper, 2)


def certify(expected, bounds):
    a, b = (Fraction(s) * GRID for s in expected)
    lo, hi = bounds
    assert a <= lo <= hi <= b, (expected, bounds)


def verify(path):
    data = json.loads(path.read_text())
    hosts = sorted({row['leaves'] for row in data['cases']})
    cdfs = independent_cdfs(hosts)
    proxies = lca_proxy(hosts)
    cdf_checks = tv_checks = max_cdf_width = max_tv_width = 0
    for row in data['cases']:
        n = row['leaves']
        u = row['order'] == 'unordered'
        actual = cdfs[n, u]
        for j, expected in zip(row['thresholds'], row['probability_below'], strict=True):
            interval = actual[j]
            certify(expected, interval)
            cdf_checks += 1
            max_cdf_width = max(max_cdf_width, interval[1] - interval[0])
        for kind, expected in row['total_variation'].items():
            interval = interval_distance(actual, proxies[n, u, kind], n)
            certify(expected, interval)
            tv_checks += 1
            max_tv_width = max(max_tv_width, interval[1] - interval[0])
    trees, small_thresholds = check_small_trees()
    return {'hosts': hosts, 'threshold_intervals_contained': cdf_checks,
            'total_variation_intervals_contained': tv_checks,
            'directly_enumerated_trees': trees, 'exact_small_thresholds': small_thresholds,
            'independent_decimal_places': 75,
            'largest_independent_cdf_width_in_grid_units': max_cdf_width,
            'largest_independent_tv_width_in_grid_units': max_tv_width}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?', default=Path('finite-maximum.json'))
    args = parser.parse_args()
    print(json.dumps(verify(args.certificate), indent=2))
