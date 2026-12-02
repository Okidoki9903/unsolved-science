"""Deterministic upper-tail bounds for repeats among threshold-minimal clades."""

import argparse
import json
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt

from finite_maximum import ceil_div, minimal_power

GRID = 10 ** 36
PANELS = {100: {'ordered': (4, 14), 'unordered': (6, 18)},
          1000: {'ordered': (7, 16), 'unordered': (10, 22)},
          10000: {'ordered': (10, 20), 'unordered': (14, 28)}}
LEVELS = [Fraction(1, 2), Fraction(9, 10), Fraction(19, 20),
          Fraction(99, 100), Fraction(999, 1000)]


def convolution(a, b, length):
    """Exact initial coefficients of two nonnegative integer polynomials."""
    if not a or not b or not any(a) or not any(b):
        return [0] * length
    if len(a) * len(b) < 1100:
        c = [0] * length
        for i, x in enumerate(a):
            for j, y in enumerate(b[:length-i] if i < length else ()):
                c[i+j] += x*y
        return c
    max_coefficient = min(len(a), len(b)) * max(a) * max(b)
    width = max(1, (max_coefficient.bit_length() + 7) // 8)
    def pack(values):
        return int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in values), 'little')
    product = pack(a) * pack(b)
    data = product.to_bytes((product.bit_length() + 7) // 8, 'little')
    return [int.from_bytes(data[i*width:(i+1)*width], 'little') for i in range(length)]


def build_moments(limit, j, grid, upper, max_order=4):
    """Enclose E[binom(N_{s,j}, r)] / s at all host sizes, up to the requested order."""
    inv = [0] + [(ceil_div(grid, k) if upper else grid // k) for k in range(1, limit+1)]
    # The denominator is bounded in the opposite direction.
    harmonic = [0]
    for k in range(1, limit+1):
        harmonic.append(harmonic[-1] + (grid // k if upper else ceil_div(grid, k)))
    if not 1 <= max_order <= 4:
        raise ValueError('moment order must lie between 1 and 4')
    arrays = [None]
    for r in range(1, max_order + 1):
        rhs = [0] * (limit+1)
        for a in range(1, r//2+1):
            c = convolution(arrays[a], arrays[r-a], limit+1)
            mult = 1 if a == r-a else 2
            for s in range(r*j, limit+1):
                rhs[s] += mult * c[s]
        x = [0] * (limit+1)
        def solve(left, stop):
            if stop <= left:
                return
            if stop == left+1:
                if left == j and r == 1:
                    x[left] = ceil_div(grid, j) if upper else grid // j
                else:
                    den = 2 * harmonic[left-1]
                    x[left] = ceil_div(rhs[left], den) if upper else rhs[left] // den
                return
            mid = (left+stop)//2
            solve(left, mid)
            # Each ordered pair of earlier and later indices meets at one recursion split.
            conv = convolution(x[left:mid], inv[:stop-left], stop-left)
            for s in range(mid, stop):
                rhs[s] += 2 * conv[s-left]
            solve(mid, stop)
        solve(r*j, limit+1)
        arrays.append(x)
    return arrays


def root_upper(value, grid):
    scaled = value.numerator * grid ** 2
    r = isqrt(scaled // value.denominator)
    if r*r*value.denominator < scaled:
        r += 1
    return Fraction(r, grid)


def outward(value, digits, upper):
    scale = 10 ** digits
    number = (ceil_div(value.numerator * scale, value.denominator) if upper
              else value.numerator * scale // value.denominator)
    return f'{number // scale}.{number % scale:0{digits}d}'


@cache
def weight(m, j, r, u):
    return minimal_power(m, j, r, u)


def probability_bracket(n, m, unordered, moments, grid):
    """Pair-event Bonferroni and the optimal integer two-moment lower bound."""
    mu_lo = mu_hi = same = Fraction(0)
    cross_terms = []
    for j in range(m, min(2*m-2, n//2)+1):
        (b2l, b2h), (_, b3h), (_, b4h) = moments[n, j]
        pair = weight(m, j, 2, unordered)
        triple = weight(m, j, 3, unordered)
        mu_lo += pair*b2l
        mu_hi += pair*b2h
        same += 3*triple*b3h + 3*pair**2*b4h
        var_hi = b2h + 6*b3h + 6*b4h - b2l**2
        assert var_hi >= 0
        cross_terms.append((pair*b2h, pair*root_upper(var_hi, grid)))
    cross = sum((a*b + v*w for (a,v),(b,w) in combinations(cross_terms, 2)), Fraction(0))
    second = same + cross
    if mu_lo:
        t = 2*second / mu_lo
        h = max(1, ceil_div(t.numerator, t.denominator))
        lower = max(Fraction(0), 2*(h*mu_lo-second)/(h*(h+1)))
    else:
        h, lower = 1, Fraction(0)
    upper = min(Fraction(1), mu_hi)
    assert 0 <= lower <= upper
    return lower, upper, mu_lo, mu_hi, second, h


def quantile_bounds(n, m_bounds, levels):
    # Each input encloses P(R >= m). The quantile is the least k with P(R <= k) >= p.
    result = {}
    for p in levels:
        low, high = 1, n//2
        for m, (a,b) in m_bounds.items():
            if a > 1-p:
                low = max(low, m)
            if b <= 1-p:
                high = min(high, m-1)
        assert low <= high
        result[str(p)] = [low, high]
    return result


def calculate(hosts, grid=GRID, inspect_moments=None):
    all_j = {}
    for n in hosts:
        for start, end in PANELS[n].values():
            for j in range(start, min(2*end-2, n//2)+1):
                all_j.setdefault(j,set()).add(n)
    moments = {}
    for j, requested in sorted(all_j.items()):
        lim = max(requested)
        lo = build_moments(lim, j, grid, False)
        hi = build_moments(lim, j, grid, True)
        if inspect_moments is not None:
            inspect_moments(j, lim, lo, hi)
        for n in requested:
            moments[n,j] = [(Fraction(n*lo[r][n],grid),Fraction(n*hi[r][n],grid)) for r in (2,3,4)]
    cases = []
    for n in hosts:
        for ordering, (start,end) in PANELS[n].items():
            rows, bounds = [], {}
            for m in range(start,end+1):
                lo,hi,ml,mh,b2,h = probability_bracket(n,m,ordering=='unordered',moments,grid)
                bounds[m] = lo,hi
                rows.append({'threshold':m,'probability_at_least':[outward(lo,15,False),outward(hi,15,True)],
                             'mean_minimal_pairs':[outward(ml,15,False),outward(mh,15,True)],
                             'second_binomial_moment_upper':outward(b2,15,True),'integer_bound_index':h})
            cases.append({'leaves':n,'order':ordering,'quantiles':quantile_bounds(n,bounds,LEVELS),
                          'rows':rows})
    return {'moment_grid':str(grid),'cases':cases}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hosts',nargs='+',type=int,choices=sorted(PANELS),default=[100,1000,10000])
    ns=parser.parse_args()
    print(json.dumps(calculate(sorted(set(ns.hosts))),indent=2))
