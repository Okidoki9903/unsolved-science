"""Finite witnesses for counts of clades at growing sizes in a critical beta-splitting tree."""

import argparse
import json
from pathlib import Path

from flint import arb, ctx

from certify import frequencies


CASES = [(64, (7, 8)), (128, (14, 15)), (256, (24, 25)),
         (512, (35,)), (512, (35, 36)), (384, (22, 26, 32))]


def decimal_bounds(value, digits=12):
    scale = 10 ** digits
    scaled = value * scale
    lower = int(scaled.lower().floor().unique_fmpz())
    upper = int(scaled.upper().ceil().unique_fmpz())

    def write(endpoint):
        whole, fraction = divmod(abs(endpoint), scale)
        sign = '-' if endpoint < 0 else ''
        return f'{sign}{whole}.{fraction:0{digits}d}'

    return [write(lower), write(upper)]


def finite_case(n, targets):
    """Sum split innovations over the occupation measure of a uniformly tagged leaf."""
    if not targets or len(targets) != len(set(targets)) or min(targets) < 2 or max(targets) >= n:
        raise ValueError('target sizes must be distinct integers between 2 and n-1')
    inverse = [arb(0)] + [arb(1) / i for i in range(1, n + 1)]
    harmonic = [arb(0)]
    for value in inverse[1:]:
        harmonic.append(harmonic[-1] + value)

    means = {}
    for j in targets:
        per_leaf = frequencies(n, j, harmonic, inverse)
        means[j] = [s * rate for s, rate in enumerate(per_leaf)]
    visit = [arb(0) for _ in range(n + 1)]
    visit[n] = arb(1)
    for s in range(n, 1, -1):
        flow = visit[s] / harmonic[s - 1]
        for i in range(1, s):
            visit[i] += flow * inverse[s - i]
    occupation = [arb(0)] + [visit[s] * n / s for s in range(1, n + 1)]

    pairs = [(j, k) for z, j in enumerate(targets) for k in targets[z:]]
    covariance = {pair: arb(0) for pair in pairs}
    clock_variance = {j: arb(0) for j in targets}
    no_occurrence = [arb(1)] * (n + 1)
    cost = double_count = arb(0)
    for s in range(2, n + 1):
        if s < min(targets):
            continue
        birth = {j: (inverse[j] + inverse[s - j]) / harmonic[s - 1] if j < s else arb(0)
                 for j in targets}
        birth_total = sum(birth.values(), arb(0))
        cost += occupation[s] * birth_total * birth_total
        absent = arb(0)
        for i in range(1, s // 2 + 1):
            k = s - i
            mass = (inverse[i] + inverse[k]) / harmonic[s - 1]
            if i == k:
                mass /= 2
            absent += mass * no_occurrence[i] * no_occurrence[k]
            weight = mass * occupation[s]
            changes = {}
            for j in targets:
                births = int(i == j) + int(k == j)
                changes[j] = means[j][i] + means[j][k] + int(s == j) - means[j][s]
                change_clock = changes[j] - births + birth[j]
                clock_variance[j] += weight * change_clock * change_clock
            for j, h in pairs:
                covariance[j, h] += weight * changes[j] * changes[h]
            if i in targets and k in targets:
                double_count += weight
        no_occurrence[s] = arb(0) if s in targets else absent
    raw_bound = cost + 2 * double_count + sum((v.sqrt() for v in clock_variance.values()), arb(0))
    proxy_absent = (-sum((means[j][n] for j in targets), arb(0))).exp()
    return {
        'n': n, 'sizes': list(targets),
        'means': [decimal_bounds(means[j][n]) for j in targets],
        'variance_to_mean': [decimal_bounds(covariance[j, j] / means[j][n]) for j in targets],
        'correlations': {f'{j},{k}': decimal_bounds(covariance[j, k] /
                         (covariance[j, j] * covariance[k, k]).sqrt()) for j, k in pairs if j != k},
        'clock_variances': [decimal_bounds(clock_variance[j]) for j in targets],
        'expected_sum_squared_birth_rates': decimal_bounds(cost),
        'expected_two_target_children': decimal_bounds(double_count),
        'unclipped_tv_upper_bound': decimal_bounds(raw_bound),
        'true_joint_absence': decimal_bounds(no_occurrence[n]),
        'product_poisson_joint_absence': decimal_bounds(proxy_absent),
    }


def report():
    ctx.prec = 160
    return {'cases': [finite_case(n, targets) for n, targets in CASES]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, nargs='?')
    args = parser.parse_args()
    result = json.dumps(report(), indent=2) + '\n'
    if args.output is None:
        print(result, end='')
    else:
        args.output.write_text(result)
