"""Independently verify growing-size witnesses by root recursions and exact joint laws."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations
import json
from math import factorial
from pathlib import Path

from flint import arb, ctx, fmpq

from finite import count_laws, splits


def enclose(value, digits=12):
    scale = 10 ** digits
    endpoints = ((value.lower() * scale).floor(), (value.upper() * scale).ceil())
    result = []
    for endpoint in endpoints:
        z = int(endpoint.unique_fmpz())
        result.append(('-' if z < 0 else '') + str(abs(z) // scale) + '.' + str(abs(z) % scale).zfill(digits))
    return result


def within(value, endpoints):
    assert value >= arb(endpoints[0]) and value <= arb(endpoints[1]), (value, endpoints)


def root_check(case):
    """Apply deterministic vertex tolls and split independence to uncentered moments."""
    n, sizes = case['n'], tuple(case['sizes'])
    d = len(sizes)
    width = 2 * d + 2
    pairs = [(u, v) for u in range(d) for v in range(u, d)]
    pairs += [(d + u, d + u) for u in range(d)]
    mean = [[arb(0)] * width for _ in range(2)]
    raw = [[arb(0)] * len(pairs) for _ in range(2)]
    absence = [arb(1), arb(1)]
    inv = [arb(0)] + [arb(1) / i for i in range(1, n + 1)]
    harmonic = arb(0)
    for s in range(2, n + 1):
        harmonic += inv[s - 1]
        scale = s / (2 * harmonic)
        probability = [arb(0)] + [scale * inv[i] * inv[s - i] for i in range(1, s)]
        rates = [2 * probability[j] if j < s else arb(0) for j in sizes]
        both = sum((probability[i] for i in sizes if i < s and s-i in sizes), arb(0))
        rate = sum(rates, arb(0))
        toll = [int(s == j) for j in sizes] + rates + [rate * rate, both]
        child = [arb(0) for _ in range(width)]
        second = [arb(0) for _ in pairs]
        zero = arb(0)
        for i, q in enumerate(probability[1:], 1):
            k = s - i
            left, right = mean[i], mean[k]
            for u in range(width):
                child[u] += 2 * q * left[u]
            for k_pair, (u, v) in enumerate(pairs):
                second[k_pair] += 2 * q * (raw[i][k_pair] + left[u] * right[v])
            zero += q * absence[i] * absence[k]
        mean.append([child[u] + toll[u] for u in range(width)])
        raw.append([second[i] + toll[u] * child[v] + toll[v] * child[u] + toll[u] * toll[v]
                    for i, (u, v) in enumerate(pairs)])
        absence.append(arb(0) if s in sizes else zero)

    mu = mean[n]
    cov = {(u, v): m - mu[u] * mu[v] for (u, v), m in zip(pairs, raw[n], strict=True)}
    for u in range(d):
        assert mu[u].overlaps(mu[d + u])
        within(mu[u], case['means'][u])
        within(cov[u, u] / mu[u], case['variance_to_mean'][u])
        within(cov[d + u, d + u], case['clock_variances'][u])
    for u, v in combinations(range(d), 2):
        correlation = cov[u, v] / (cov[u, u] * cov[v, v]).sqrt()
        within(correlation, case['correlations'][f'{sizes[u]},{sizes[v]}'])
    within(mu[-2], case['expected_sum_squared_birth_rates'])
    within(mu[-1], case['expected_two_target_children'])
    within(absence[n], case['true_joint_absence'])
    within((-sum(mu[:d], arb(0))).exp(), case['product_poisson_joint_absence'])
    bound = 2 * mu[-1] + mu[-2] + sum((cov[d + u, d + u].sqrt() for u in range(d)), arb(0))
    within(bound, case['unclipped_tv_upper_bound'])
    return bound


@cache
def exact(n, sizes):
    zero = (0,) * len(sizes)
    if n < min(sizes):
        return {zero: fmpq(1)}
    toll = tuple(int(n == j) for j in sizes)
    law = defaultdict(fmpq)
    for i, q in enumerate(splits(n)[:n // 2], 1):
        k = n - i
        mass = fmpq(q.numerator, q.denominator) * (1 if i == k else 2)
        for left, p in exact(i, sizes).items():
            for right, r in exact(k, sizes).items():
                value = tuple(x + y + root for x, y, root in zip(left, right, toll, strict=True))
                law[value] += mass * p * r
    assert sum(law.values()) == 1
    return dict(law)


def projected_checks():
    checks = 0
    for n, reference in enumerate(count_laws(10)):
        for sizes in combinations(range(2, n), 2):
            collection = defaultdict(fmpq)
            for values, p in reference.items():
                cell = tuple(values[j - 2] for j in sizes)
                collection[cell] += fmpq(p.numerator, p.denominator)
            assert exact(n, sizes) == dict(collection)
            checks += 1
    return checks


def exact_distance(case, bound):
    sizes = tuple(case['sizes'])
    cells = exact(case['n'], sizes)
    mu = [sum(p * counts[u] for counts, p in cells.items()) for u in range(len(sizes))]
    for x, limits in zip(mu, case['means'], strict=True):
        within(arb(x), limits)
    within(arb(cells.get((0,) * len(sizes), 0)), case['true_joint_absence'])
    base = (-arb(sum(mu))).exp()
    overlap = arb(0)
    for counts, weight in cells.items():
        reference = base
        for x, k in zip(mu, counts, strict=True):
            reference *= arb(x ** k) / factorial(k)
        overlap += arb(weight).min(reference)
    distance = 1 - overlap
    assert distance >= 0 and distance <= bound
    return {'n': case['n'], 'sizes': list(sizes), 'positive_cells': len(cells),
            'true_product_poisson_tv': enclose(distance)}


def report(path):
    ctx.prec = 256
    cases = json.loads(path.read_text())['cases']
    assert [(x['n'], x['sizes']) for x in cases] == [
        (64, [7, 8]), (128, [14, 15]), (256, [24, 25]), (512, [35]),
        (512, [35, 36]), (384, [22, 26, 32])]
    full = []
    for case in cases:
        bound = root_check(case)
        if case['n'] <= 128:
            full.append(exact_distance(case, bound))
    return {'recomputed_cases': len(cases), 'exact_projections_of_full_profiles': projected_checks(),
            'exact_joint_law_comparisons': full}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.certificate), indent=2))
