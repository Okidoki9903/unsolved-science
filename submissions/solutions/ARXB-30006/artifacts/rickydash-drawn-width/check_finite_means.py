"""Certified mean-length enclosure and small-tree checks, using only Python integers."""

import argparse
from fractions import Fraction as Q
from functools import cache
import json

from check_width import LEAF, MAX_LEAVES, cdf, edge_intervals, law


SCALE = 1 << 48


def ceil_div(a, b):
    return (a + b - 1) // b


def convolution(left, right, count, width):
    """Multiply polynomials by packing coefficients in base 256**width, without carries."""
    def pack(values):
        return int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in values), 'little')

    product = pack(left) * pack(right)
    data = product.to_bytes(max(count * width, (product.bit_length() + 7) // 8), 'little')
    return [int.from_bytes(data[j * width:(j + 1) * width], 'little') for j in range(count)]


def mean_height_bounds(n, cutoff):
    """Enclose the height CDF at every step, then sum its survivor probabilities."""
    width = ceil_div(((n + 1) * SCALE**2).bit_length(), 8)
    den_lo = [0, 0]
    den_hi = [0, 0]
    for k in range(2, n + 1):
        den_lo.append(den_lo[-1] + SCALE // (k - 1))
        den_hi.append(den_hi[-1] + ceil_div(SCALE, k - 1))
    low = [0, SCALE] + [0] * (n - 1)
    high = low.copy()
    low_sum = [0] * (n + 1)
    high_sum = low_sum.copy()
    for h in range(cutoff + 1):
        for k in range(1, n + 1):
            low_sum[k] += SCALE - high[k]
            high_sum[k] += SCALE - low[k]
            if k <= 18 and h < k:
                assert Q(low[k], SCALE) <= cdf(k, h) <= Q(high[k], SCALE)
        if h == cutoff:
            # Height never exceeds k-1. We have summed h=0,...,cutoff.
            for k in range(1, n + 1):
                high_sum[k] += max(0, k - 2 - h) * (SCALE - low[k])
            break
        left_lo = [0] + [low[i] // i for i in range(1, n + 1)]
        left_hi = [0] + [ceil_div(high[i], i) for i in range(1, n + 1)]
        conv_lo = convolution(left_lo, low, n + 1, width)
        conv_hi = convolution(left_hi, high, n + 1, width)
        for k in range(2, n + 1):
            if k <= h + 2:
                low[k] = high[k] = SCALE
            elif k > 1 << (h + 1):
                low[k] = high[k] = 0
            else:
                low[k] = conv_lo[k] // den_hi[k]
                high[k] = min(SCALE, ceil_div(conv_hi[k], den_lo[k]))
                assert 0 <= low[k] <= high[k] <= SCALE
    return low_sum, high_sum


@cache
def paths(tree):
    if tree == LEAF:
        return ((),)
    return tuple((side,) + path for side, child in enumerate(tree) for path in paths(child))


def remove_leaf(tree, path):
    side, *rest = path
    if not rest:
        return tree[1 - side]
    pruned = remove_leaf(tree[side], rest)
    return (pruned, tree[1]) if side == 0 else (tree[0], pruned)


def marks(tree, path):
    count = 0
    for side in path:
        count += tree[1 - side] == LEAF
        tree = tree[side]
    return count


def small_checks():
    previous = [Q(0)] * MAX_LEAVES
    checked = 0
    for n in range(2, MAX_LEAVES + 1):
        moment = Q(0)
        means = [Q(0)] * MAX_LEAVES
        for tree, prob in law(n):
            height, edges = edge_intervals(tree)
            all_paths = paths(tree)
            deepest = max(all_paths, key=len)
            drops = [height - edge_intervals(remove_leaf(tree, p))[0] for p in all_paths]
            assert set(drops) <= {0, 1} and sum(drops) <= 1 + marks(tree, deepest)
            moment += prob * sum(2**marks(tree, p) for p in all_paths) / n
            for child, parent in edges:
                for h in range(child, parent):
                    means[h] += prob / n
            checked += 1
        assert moment == n
        for h, (a, b) in enumerate(zip(previous, means)):
            assert b >= a and ((b > a) == (n == 2 if h == 0 else n >= h + 2))
        previous = means
    return checked


def enclose(power, cutoff):
    n = 2**power
    low, high = mean_height_bounds(n, cutoff)
    # Bound zeta(2) by a finite sum and the two integral-test tails.
    m = 1024
    z = sum(Q(1, i*i) for i in range(1, m + 1))
    zlo, zhi = z + Q(1, m + 1), z + Q(1, m)
    mass = weight_lo = weight_hi = H = Q(0)
    for k in range(2, n + 1):
        H += Q(1, k - 1)
        coefficient = H / (k * (k - 1))
        mass += coefficient
        weight_lo += coefficient * low[k] / SCALE
        weight_hi += coefficient * high[k] / SCALE
    assert mass < zlo
    flat_lo = weight_lo / zhi + (1 - mass / zlo) * Q(low[n], SCALE)
    flat_hi = weight_hi / zlo + (1 - mass / zhi) * Q(high[n], SCALE)
    # log(2) = 2 * atanh(1/3). Bound the positive tail by a geometric series.
    terms = 10
    loglo = 2 * sum(Q(1, (2*i + 1) * 3**(2*i + 1)) for i in range(terms))
    loghi = loglo + Q(2, (2*terms + 1) * 3**(2*terms + 1)) * Q(9, 8)
    a, c = power * loghi, 2 / loglo
    remainder = ((1 + c/n) * (a + 3) + c * (a + 2)**2) / (zlo * n)

    def outward(lo, hi, places=6):
        unit = 10**places
        lower = lo.numerator * unit // lo.denominator
        upper = ceil_div(hi.numerator * unit, hi.denominator)

        def display(value):
            return f'{value // unit}.{value % unit:0{places}d}'

        return [display(lower), display(upper)]

    result = {"leaves": n, "last_height_in_cdf": cutoff, "fixed_point_bits": 48,
              "mean_height_interval": outward(Q(low[n], SCALE), Q(high[n], SCALE)),
              "flattened_series_interval": outward(flat_lo, flat_hi),
              "tail_upper_bound": outward(Q(0), remainder)[1],
              "lambda_interval": outward(flat_lo, flat_hi + remainder)}
    if n >= 4000:
        result["mean_height_interval_at_published_size_4000"] = outward(
            Q(low[4000], SCALE), Q(high[4000], SCALE))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--power', type=int, default=13)
    parser.add_argument('--height-cutoff', type=int, default=224)
    opts = parser.parse_args()
    if not 2 <= opts.power <= 16 or opts.height_cutoff < 1:
        parser.error('use 2 <= power <= 16 and a positive height cutoff')
    result = enclose(opts.power, opts.height_cutoff)
    result['ordered_nontrivial_trees_checked'] = small_checks()
    print(json.dumps(result, indent=2, sort_keys=True))
