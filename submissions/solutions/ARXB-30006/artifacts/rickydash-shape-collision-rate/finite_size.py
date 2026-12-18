"""Finite checks for exact-size gluing and a certified four-tree rate interval."""

import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import isqrt

from certify import Q, ceil_div, harmonic, harmonic_grid, moment, off_center, shapes, units


REFERENCE = F(88, 1000)
RATE_GRID = 10**6
SEED = 48
CUTOFFS = (128, 512, 2048, 4096)


@cache
def ordered_hist(n):
    if n == 1:
        return Counter({F(1): 1})
    out = Counter()
    for i in range(1, n):
        j = n-i
        split = n / (2 * harmonic(n-1) * i * j)
        for left, u in ordered_hist(i).items():
            for right, v in ordered_hist(j).items():
                out[split * left * right] += u * v
    return out


def finite_gluings():
    glues = paths = multiblock = 0
    for ordered in (False, True):
        laws = {n: ordered_hist(n) if ordered else Counter(shapes(n).values())
                for n in range(1, 11)}
        for n, hist in laws.items():
            assert sum(count*p for p, count in hist.items()) == 1
        for s in (1, 2, 3, 4):
            c = 2**(s-1) if ordered else 1
            discount = F(c, 2**s)
            for rate in (F(2, 5), F(1), F(4, 3)):
                a = {n: sum(count*p**s for p, count in hist.items()) / (c*n**s*rate**n)
                     for n, hist in laws.items()}
                for n in range(2, 11):
                    for i in range(1, n):
                        assert a[n]*harmonic(n-1)**s >= discount*a[i]*a[n-i]
                        glues += 1
                # For each residual take a coefficient of maximal weight in
                # its upper logarithmic band. Ceil(sqrt(j)) is computed exactly.
                for target in range(1, 11):
                    rest = target
                    blocks = []
                    while rest:
                        low = 1 + isqrt(rest-1)
                        chosen = max(range(low, rest+1), key=a.__getitem__)
                        blocks.append(chosen)
                        rest -= chosen
                    assert sum(blocks) == target
                    assert len(blocks)**2 <= 4*target
                    bound = a[blocks[0]]
                    total = blocks[0]
                    for k in blocks[1:]:
                        total += k
                        bound = discount*bound*a[k]/harmonic(total-1)**s
                        assert a[total] >= bound
                    multiblock += len(blocks) > 1
                    paths += 1
    return {"prescribed_split_inequalities": glues, "exact_size_block_paths": paths,
            "paths_requiring_several_blocks": multiblock,
            "ordered_trees_through_ten_leaves": sum(sum(ordered_hist(n).values()) for n in range(1, 11))}


def four_tree_grid(cutoff):
    # x_n = S_4(n)/(n^4 r^n) and y_n = S_8(n)/(n^8 r^(2n)).
    hlo, hhi = harmonic_grid(cutoff, False), harmonic_grid(cutoff, True)

    def seed(order, upper):
        return [0] + [units(moment(order, n)/(n**order * REFERENCE**(n*(order//4))), upper)
                      for n in range(1, SEED+1)]

    y_upper = seed(8, True)
    y_lower = seed(8, False)
    for n in range(SEED+1, cutoff//2+1):
        square = 2*off_center(y_upper, n)
        if n % 2 == 0:
            square += y_upper[n//2]**2
        y_upper.append(ceil_div(square * Q**7, 2*hlo[n-1]**8))

    xlo, xhi = seed(4, False), seed(4, True)
    for n in range(SEED+1, cutoff+1):
        # Multiply the parent identity by 8 to clear the 7/8 diagonal correction.
        lower = 16*off_center(xlo, n)
        upper = 16*off_center(xhi, n)
        if n % 2 == 0:
            m = n//2
            lower += max(xlo[m]**2, 8*xlo[m]**2-7*Q*y_upper[m])
            upper += 8*xhi[m]**2 - (7*Q*y_lower[m] if m <= SEED else 0)
        xlo.append(lower * Q**3 // (16*hhi[n-1]**4))
        xhi.append(ceil_div(upper * Q**3, 16*hlo[n-1]**4))
    for n in range(SEED+1, SEED+13):
        truth = moment(4, n)/(n**4 * REFERENCE**n)
        assert F(xlo[n],Q) <= truth <= F(xhi[n],Q)
        truth_y = moment(8, n)/(n**8 * REFERENCE**(2*n))
        assert truth_y <= F(y_upper[n],Q)
    return xlo, xhi, hlo, hhi


def retile(values, n, rate, upper):
    ratio = REFERENCE / rate
    divide = ceil_div if upper else lambda a, b: a//b
    factor = Q
    out = [0]
    for i in range(1, n+1):
        factor = divide(factor*ratio.numerator, ratio.denominator)
        out.append(divide(values[i]*factor, Q))
    return out


def tail_square(values):
    running = excluded = 0
    for i, weight in enumerate(values[1:], 1):
        running += values[-i]
        excluded += weight*running
    return F(excluded, Q**2)


def check_tail_sum():
    tests = 0
    for n in range(1, 20):
        values = [0]+[1+i*i for i in range(1, n+1)]
        brute = sum(values[i]*values[j] for i in range(1,n+1)
                    for j in range(1,n+1) if i+j>n)
        assert tail_square(values) == F(brute, Q**2)
        tests += 1
    return tests


def bracket(n, xlo, xhi, hlo, hhi):
    low_h, high_h = F(hlo[n],Q), F(hhi[n],Q)
    # K_N = 2/(1-alpha)*(1+1/H_N)^(2s), here s=4 and alpha=7/8.
    lower_threshold_upper = 16*(1+1/low_h)**8*high_h**4

    def lower_margin(tick):
        vals = retile(xlo, n, F(tick, RATE_GRID), False)
        return F(sum(vals),Q) - lower_threshold_upper

    def upper_margin(tick):
        vals = retile(xhi, n, F(tick, RATE_GRID), True)
        headroom = low_h**4-F(sum(vals),Q)
        if headroom <= 0:
            return headroom
        return min(headroom, headroom*headroom - tail_square(vals))

    def last_lower():
        left, right = 70_000, 110_000
        assert lower_margin(left) > 0 and lower_margin(right) <= 0
        while right-left > 1:
            mid = (left+right)//2
            if lower_margin(mid)>0:
                left = mid
            else:
                right = mid
        return left

    def first_upper():
        left, right = 70_000, 110_000
        assert upper_margin(left) <= 0 and upper_margin(right) > 0
        while right-left > 1:
            mid = (left+right)//2
            if upper_margin(mid)>0:
                right = mid
            else:
                left = mid
        return right

    lo, hi = last_lower(), first_upper()
    assert lo < hi and lower_margin(lo)>0 and upper_margin(hi)>0
    return {"leaves":n, "strict_lower":str(F(lo, RATE_GRID)), "strict_upper":str(F(hi, RATE_GRID)),
            "lower_margin_floor_in_billionths": int(lower_margin(lo)*10**9),
            "upper_margin_floor_in_billionths": int(upper_margin(hi)*10**9)}


def run():
    grid = four_tree_grid(max(CUTOFFS))
    intervals = [bracket(n, *grid) for n in CUTOFFS]
    return {"exact_gluing": finite_gluings(), "direct_tail_square_checks": check_tail_sum(),
            "four_unordered_trees": {"rate_grid_denominator": RATE_GRID,
              "arithmetic_grid_denominator": Q, "exact_seed": SEED, "reference_rate":str(REFERENCE),
              "next_exact_fourth_and_eighth_moment_comparisons": 12, "intervals":intervals}}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that each inequality is checked.")
    print(json.dumps(run(), indent=2, sort_keys=True))
