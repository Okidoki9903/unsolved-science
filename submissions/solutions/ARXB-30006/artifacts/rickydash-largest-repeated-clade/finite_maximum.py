"""Certified finite CDF of the largest repeated clade in a critical beta-splitting tree."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import factorial

from check import ordered_collision, root_split
from check_windows import unordered_moment


@cache
def splits(size):
    """Unordered child sizes and their probabilities, retaining plane symmetry in the law."""
    return tuple(
        (i, size - i, root_split(size, i) * (1 if 2 * i == size else 2))
        for i in range(1, size // 2 + 1)
    )


@cache
def ordered_power(size, order):
    if size == 1 or order == 1:
        return Fraction(1)
    if order == 2:
        return ordered_collision(size)
    return sum(root_split(size, i) ** order
               * ordered_power(i, order) * ordered_power(size - i, order)
               for i in range(1, size))


def minimal_power(threshold, size, order, unordered):
    """Unconditional sum of p(shape)^order over threshold-minimal shapes of this size."""
    total = Fraction(0)
    for left, right, weight in splits(size):
        if right >= threshold:
            continue
        if not unordered:
            orientations = 1 if left == right else 2
            total += (orientations * (weight / orientations) ** order
                      * ordered_power(left, order) * ordered_power(right, order))
        elif left != right:
            total += weight ** order * unordered_moment(left, order) * unordered_moment(right, order)
        else:
            orientations = 2 ** (order - 1)
            total += weight ** order * (
                orientations * unordered_moment(left, order) ** 2
                - (orientations - 1) * unordered_moment(left, 2 * order))
    return total


def no_equal_probabilities(threshold, size, count, unordered):
    """Birthday probabilities for independent, threshold-minimal shapes, exactly rational."""
    mass = minimal_power(threshold, size, 1, unordered)
    assert 0 < mass <= 1
    powers = [None, Fraction(1)]
    distinct = [Fraction(1), Fraction(1)]
    for k in range(2, count + 1):
        if distinct[-1] == 0:
            distinct.extend([Fraction(0)] * (count - k + 1))
            break
        powers.append(minimal_power(threshold, size, k, unordered) / mass ** k)
        value = sum((-1) ** (r - 1) * (factorial(k - 1) // factorial(k - r))
                    * powers[r] * distinct[k - r] for r in range(1, k + 1))
        assert 0 <= value <= distinct[-1]
        distinct.append(value)
    return distinct


def floor_grid(value, grid):
    return value.numerator * grid // value.denominator


def ceil_div(x, y):
    return -(-x // y)


def terminal_profiles(limit, threshold, grid):
    """Coefficientwise lower probabilities for the vector of terminal size counts."""
    width = (limit // threshold).bit_length()
    last = min(2 * threshold - 2, limit // 2)
    units = {j: 1 << (width * (j - threshold)) for j in range(threshold, last + 1)}
    rows = [{0: grid} for _ in range(threshold)]
    denominator = grid * grid
    for size in range(threshold, limit + 1):
        accum = defaultdict(int)
        for left, right, probability in splits(size):
            weight = floor_grid(probability, grid)
            if right < threshold:
                accum[units.get(size, 0)] += weight * denominator
                continue
            right_row = rows[right]
            for left_key, mass in rows[left].items():
                weighted_mass = weight * mass
                for right_key, rhs in right_row.items():
                    accum[left_key + right_key] += weighted_mass * rhs
        row = {}
        for key, value in accum.items():
            lower = value // denominator
            if lower:
                row[key] = lower
        assert sum(row.values()) <= grid
        rows.append(row)
    return rows, width, last


def conditional_cdf(row, width, groups, grid):
    """Bound the retained conditional weights and charge all lost mass to the upper end."""
    mask = (1 << width) - 1
    total_lo = total_hi = 0
    for key, mass in row.items():
        lo = hi = grid
        group = 0
        while key:
            k = key & mask
            if k >= 2:
                factor_lo, factor_hi = groups[group][k]
                lo = lo * factor_lo // grid
                hi = ceil_div(hi * factor_hi, grid)
            key >>= width
            group += 1
        total_lo += mass * lo
        total_hi += mass * hi
    lost = grid - sum(row.values())
    return total_lo // grid, min(grid, ceil_div(total_hi, grid) + lost)


def threshold_cdfs(hosts, threshold, grid):
    limit = max(hosts)
    rows, width, last = terminal_profiles(limit, threshold, grid)
    output = {}
    for unordered in (False, True):
        groups = []
        for j in range(threshold, last + 1):
            values = no_equal_probabilities(threshold, j, limit // j, unordered)
            groups.append([(floor_grid(v, grid), ceil_div(v.numerator * grid, v.denominator))
                           for v in values])
        output[unordered] = {n: conditional_cdf(rows[n], width, groups, grid) for n in hosts}
    return output


@cache
def grid_splits(size, grid):
    return tuple((i, k, floor_grid(q, grid), ceil_div(q.numerator * grid, q.denominator))
                 for i, k, q in splits(size))


def moment_intervals(limit, j, grid):
    """Outward intervals for E N and E binom(N,2), before any shape comparison."""
    rows = [(0, 0, 0, 0)] * j + [(grid, grid, 0, 0)]
    for size in range(j + 1, limit + 1):
        lo = hi = pairs_lo = pairs_hi = 0
        for left, right, qlo, qhi in grid_splits(size, grid):
            ml, Ml, fl, Fl = rows[left]
            mr, Mr, fr, Fr = rows[right]
            lo += qlo * (ml + mr)
            hi += qhi * (Ml + Mr)
            pairs_lo += qlo * ((fl + fr) * grid + ml * mr)
            pairs_hi += qhi * ((Fl + Fr) * grid + Ml * Mr)
        rows.append((lo // grid, ceil_div(hi, grid),
                     pairs_lo // grid ** 2, ceil_div(pairs_hi, grid ** 2)))
    return rows


def exp_negative(lo, hi, places):
    """Bound exp(-x) on a decimal grid using the correctly rounded Decimal.exp."""
    from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext

    grid = 10 ** places
    if hi == 0:
        return grid, grid
    with localcontext() as ctx:
        ctx.prec = places + 35
        lower = (-Decimal(hi).scaleb(-places)).exp().next_minus().scaleb(places)
        upper = (-Decimal(lo).scaleb(-places)).exp().next_plus().scaleb(places)
        return (max(0, int(lower.to_integral_value(rounding=ROUND_FLOOR))),
                min(grid, int(upper.to_integral_value(rounding=ROUND_CEILING))))


def proxy_cdfs(hosts, places):
    grid = 10 ** places
    limit = max(hosts)
    rates = {(n, u, v): {} for n in hosts for u in (False, True)
             for v in ('squared_mean', 'exact_pair_mean')}
    for j in range(1, limit + 1):
        moments = moment_intervals(limit, j, grid)
        for unordered in (False, True):
            collision = unordered_moment(j, 2) if unordered else ordered_collision(j)
            sl = floor_grid(collision, grid)
            sh = ceil_div(collision.numerator * grid, collision.denominator)
            for n in hosts:
                if j > n:
                    continue
                ml, mh, fl, fh = moments[n]
                rates[n, unordered, 'squared_mean'][j] = (
                    ml * ml * sl // (2 * grid ** 2),
                    ceil_div(mh * mh * sh, 2 * grid ** 2))
                rates[n, unordered, 'exact_pair_mean'][j] = (
                    fl * sl // grid, ceil_div(fh * sh, grid))
    cdfs = {}
    for key, series in rates.items():
        n = key[0]
        result = {0: (0, 0), n + 1: (grid, grid)}
        lo = hi = 0
        for j in range(n, 0, -1):
            lo += series[j][0]
            hi += series[j][1]
            result[j] = exp_negative(lo, hi, places)
        cdfs[key] = result
    return cdfs


def mass(cdf, j, grid):
    return (max(0, cdf[j + 1][0] - cdf[j][1]),
            min(grid, cdf[j + 1][1] - cdf[j][0]))


def tv_bounds(first, second, n, grid):
    lo = hi = 0
    for j in range(n + 1):
        al, ah = mass(first, j, grid)
        bl, bh = mass(second, j, grid)
        lo += max(0, al - bh, bl - ah)
        hi += max(ah - bl, bh - al)
    return lo // 2, ceil_div(hi, 2)


def exact_cdfs(hosts, grid):
    tables = {(n, u): {m: ((0, 0) if m <= 1 else (grid, grid))
                       for m in range(n + 2)} for n in hosts for u in (False, True)}
    for m in range(2, max(hosts) // 2 + 1):
        relevant = [n for n in hosts if 2 * m <= n]
        result = threshold_cdfs(relevant, m, grid)
        for n in relevant:
            for u in (False, True):
                tables[n, u][m] = result[u][n]
    return tables


def interval_strings(interval, places, digits):
    reduction = 10 ** (places - digits)
    lo, hi = interval
    def render(amount):
        unit = 10 ** digits
        return f'{amount // unit}.{amount % unit:0{digits}d}'
    return [render(lo // reduction), render(ceil_div(hi, reduction))]


def report(hosts, places=46, digits=15):
    if min(hosts) < 2 or not 1 <= digits <= places:
        raise ValueError('hosts must have at least two leaves and 1 <= digits <= places')
    grid = 10 ** places
    true = exact_cdfs(hosts, grid)
    proxy = proxy_cdfs(hosts, places)
    out = []
    for n in hosts:
        for unordered in (False, True):
            cdf = true[n, unordered]
            errors = {}
            for kind in ('squared_mean', 'exact_pair_mean'):
                comparison = proxy[n, unordered, kind]
                errors[kind] = interval_strings(tv_bounds(cdf, comparison, n, grid), places, digits)
            out.append({
                'leaves': n, 'order': 'unordered' if unordered else 'ordered',
                'total_variation': errors,
                'thresholds': list(range(2, n // 2 + 1)),
                'probability_below': [interval_strings(cdf[j], places, digits)
                                      for j in range(2, n // 2 + 1)],
                'max_unrounded_cdf_width_in_grid_units': max(hi-lo for lo, hi in cdf.values()),
            })
    return {'probability_grid_decimal_places': places, 'display_decimal_places': digits, 'cases': out}


if __name__ == '__main__':
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hosts', nargs='+', type=int, default=[32, 64, 100])
    parser.add_argument('--places', type=int, default=46, help='decimal places for internal bounds')
    parser.add_argument('--digits', type=int, default=15, help='decimal places in the displayed intervals')
    args = parser.parse_args()
    print(json.dumps(report(sorted(set(args.hosts)), args.places, args.digits), indent=2))
