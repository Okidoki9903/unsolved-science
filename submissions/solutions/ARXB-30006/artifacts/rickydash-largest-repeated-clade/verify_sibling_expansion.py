"""Verify sibling coefficients, finite maximum errors and lattice modulation independently."""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from check import harmonic
from check_windows import unordered_moment
from nested_pairs import collision, parent_power
from verify_finite_maximum import GRID, independent_cdfs
from verify_occupation_poisson import Reference, contained, negative_exp, reference_zeta


def moment_bounds(table, unordered, stop=145):
    convention = F(1, 2) if not unordered else F(1)
    result = []
    for r in range(4):
        lower = upper = F(0)
        for i in range(1, stop + 1):
            a, b = table.full(i, 2, unordered)
            w = convention * F(i) ** (r - 2) / table.grid
            lower += w * a
            upper += w * b
        # (stop+1+t)^(r-1) <= (stop+1)^(r-1) (1+t)^2 for r <= 3.
        # Sum (1+t)^2/2^t over t >= 0 is 12.
        tail = 48 * convention * F(stop + 1) ** (r - 1) / 2 ** (stop + 1)
        result.append((lower, upper + tail))
    return result


def rates(table, unordered, constants, count, last=150):
    zlo, zhi = reference_zeta()
    tail_lo, tail_hi = F(0), F(2, (last + 1) * 2 ** last)
    tail = {}
    for k in range(last, 1, -1):
        h = harmonic(k - 1)
        a, b = table.full(k, 2, unordered)
        # Form the retained fraction directly, without a separate removed-share calculation.
        lo = hi = F(1)
        for r in range(count):
            c, C = constants[r]
            q = F((-1) ** (r + 1) * (r + 1), (k - 1) ** r) / h ** 2
            lo += min(q * c, q * C)
            hi += max(q * c, q * C)
        clamp = lambda v: max(0, min(1, v))
        scale = h ** 2 / (2 * (k * (k - 1)) ** 2 * table.grid)
        tail_lo += a * scale * clamp(lo) / zhi ** 2
        tail_hi += b * scale * clamp(hi) / zlo ** 2
        tail[k] = tail_lo, tail_hi
    return tail


def positive_mass_tv(p, q):
    """The supremum over events equals the sum of positive atom-mass differences."""
    lower = upper = F(0)
    for p0, p1, q0, q1 in zip(p, p[1:], q, q[1:]):
        lower += max(0, p1[0] - p0[1] - q1[1] + q0[0])
        upper += max(0, p1[1] - p0[0] - q1[0] + q0[1])
    return lower, upper


def direct_fractions(unordered):
    count = 0
    for j in range(2, 21):
        # The common normalization by zeta(2) cancels exactly.
        phi = lambda n: harmonic(n - 1) / (n * (n - 1))
        sj = collision(j, unordered)
        base = phi(j) ** 2 * sj
        parent = sum(phi(j + i) ** 2 * parent_power(j, i, unordered) for i in range(1, j + 1))
        factor = F(1) if unordered else F(1, 2)
        simple = factor * sum(F((j - 1) ** 2, i ** 2 * (j + i - 1) ** 2) *
                              collision(i, unordered) for i in range(1, j))
        if unordered:
            diagonal = 2 * sj - unordered_moment(j, 4) / sj
        else:
            diagonal = sj
        simple += F((j - 1) ** 2, 4 * j ** 2 * (2 * j - 1) ** 2) * diagonal
        assert parent * harmonic(j - 1) ** 2 == simple * base
        assert 0 <= parent <= base
        count += 1
    return count


def adjacent_ratio_checks(unordered):
    b = [F(0)] + [collision(j, unordered) / j ** 2 for j in range(1, 27)]
    ratios = [F(0)] + [b[j + 1] / b[j] for j in range(1, 26)]
    if not unordered:
        assert min(ratios[1:5]) == F(2, 9)
    defects = [F(0)] * 27
    for n in range(2, 27):
        total = sum(b[i] * b[n-i] for i in range(1, n))
        if unordered and n % 2 == 0:
            k = n // 2
            defects[n] = unordered_moment(k, 4) / (2 * k ** 4 * total)
        assert b[n] == (2 if unordered else 1) * (1 - defects[n]) * total / (4 * harmonic(n-1)**2)
    for n in range(2, 26):
        mass = sum(b[i] * b[n-i] for i in range(1, n))
        average = sum(b[i] * b[n-i] * (i * ratios[i] + (n-i) * ratios[n-i])
                      for i in range(1, n)) / (n * mass)
        growth = F(n, n-1) * (harmonic(n-1) / harmonic(n))**2
        assert ratios[n] == growth * (1-defects[n+1]) / (1-defects[n]) * average
        if n >= 5:
            assert growth > 1
    return 24


def factor_check(row, table, unordered):
    n = int(row['leaves'])
    m, after = row['straddling_thresholds']
    assert after == m + 1 and 2 <= m < n // 2
    x = [tuple(n * n * u for u in table.cancelled_kernel(k, unordered)) for k in (m, after)]
    assert x[0][0] >= 1 >= x[1][1]
    vals = []
    for a, b in x:
        low, high = negative_exp(a, b)
        vals.append((a * low, b * high))
    contained(row['max_x_exp_minus_x'], (max(v[0] for v in vals), max(v[1] for v in vals)))


def scaled_distance_check(n, table, unordered):
    weights = [table.cancelled_kernel(m, unordered) for m in range(2, n // 2 + 1)]
    def cdf(scale):
        return [(F(0), F(0)), *(negative_exp(n*n*a*scale, n*n*b*scale) for a, b in weights),
                (F(1), F(1))]
    p = cdf(F(1))
    for scale in (F(19, 20), F(21, 20)):
        q = cdf(scale)
        tv = positive_mass_tv(p, q)
        low = max(max(0, a-c1, c-b) for (a,b), (c,c1) in zip(p,q))
        high = max(max(abs(a-c1), abs(b-c)) for (a,b), (c,c1) in zip(p,q))
        assert max(low, tv[0]) <= min(high, tv[1])
        assert max(high-low, tv[1]-tv[0]) < F(1, 10 ** 40)
    return 2


def verify(path):
    cases = json.loads(path.read_text())['cases']
    hosts = [32, 64, 100]
    truth = independent_cdfs(hosts)
    table = Reference(170)
    totals = dict(coefficient_intervals=0, limsup_intervals=0, finite_true_distances=0,
                  exact_parent_identities=0, exact_adjacent_ratio_identities=0,
                  lattice_factors=0, constant_scale_tv_identities=0)
    assert [c['order'] for c in cases] == ['ordered', 'unordered']
    for c in cases:
        u = c['order'] == 'unordered'
        constants = moment_bounds(table, u)
        el, eh = negative_exp(F(1), F(1))
        for r, (row, (lo, hi)) in enumerate(zip(c['coefficients'], constants, strict=True)):
            assert row['r'] == r
            contained(row['kappa'], (lo, hi))
            contained(row['normalized_limsup'], ((r + 1) * lo * el, (r + 1) * hi * eh))
            totals['coefficient_intervals'] += 1
            totals['limsup_intervals'] += 1
        tails = [rates(table, u, constants, r) for r in range(4)]
        assert [x['leaves'] for x in c['finite_true_errors']] == hosts
        for x in c['finite_true_errors']:
            n = x['leaves']
            p = [tuple(F(z, GRID) for z in truth[n, u][j]) for j in range(1, n // 2 + 2)]
            for t, wanted in zip(tails, x['true_tv_for_terms_0_to_3'], strict=True):
                q = [(F(0), F(0))] + [negative_exp(*(n*n*z for z in t[j]))
                                       for j in range(2, n // 2 + 1)] + [(F(1), F(1))]
                contained(wanted, positive_mass_tv(p, q))
                totals['finite_true_distances'] += 1
            totals['constant_scale_tv_identities'] += scaled_distance_check(n, table, u)
        assert [int(z['leaves']) for z in c['lattice_factors']] == [10**6, 10**12, 10**30]
        assert [z['target_threshold'] for z in c['tuned_hosts']] == [20, 40, 80]
        for row in c['lattice_factors'] + c['tuned_hosts']:
            if 'target_threshold' in row:
                assert row['target_threshold'] in row['straddling_thresholds']
            factor_check(row, table, u)
            totals['lattice_factors'] += 1
        totals['exact_parent_identities'] += direct_fractions(u)
        totals['exact_adjacent_ratio_identities'] += adjacent_ratio_checks(u)
    return totals


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('report', type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.report), indent=2))
