"""Exact checks for the discrete critical beta-splitting drawn width. Python 3.9+."""

import json
from collections import defaultdict
from fractions import Fraction
from functools import cache


LEAF = ()
ZERO = Fraction(0)
ONE = Fraction(1)
MAX_LEAVES = 10
BOUNDARY = 4


@cache
def harmonic(n):
    return sum((Fraction(1, j) for j in range(1, n + 1)), ZERO)


@cache
def split(n, i):
    return Fraction(n, 2 * i * (n - i)) / harmonic(n - 1)


@cache
def law(n):
    if n == 1:
        return ((LEAF, ONE),)
    return tuple(
        ((left, right), split(n, i) * pl * pr)
        for i in range(1, n)
        for left, pl in law(i)
        for right, pr in law(n - i)
    )


@cache
def edge_intervals(tree):
    """Draw each edge explicitly, recording the heights of its two endpoints."""
    if tree == LEAF:
        return 0, ()
    a, edges_a = edge_intervals(tree[0])
    b, edges_b = edge_intervals(tree[1])
    top = max(a, b) + 1
    return top, edges_a + edges_b + ((a, top), (b, top))


@cache
def internal_heights(tree):
    if tree == LEAF:
        return ()
    a, b = map(internal_heights, tree)
    top = 1 + max(a[-1] if a else 0, b[-1] if b else 0)
    return a + b + (top,)


def short(tree, h):
    return sum(level <= h for level in internal_heights(tree))


@cache
def cdf(n, h):
    """Height distribution by conditioning on root sizes, without enumerating shapes."""
    if h < 0 or n > 2**h:
        return ZERO
    if n == 1 or h >= n - 1:
        return ONE
    return sum(
        (split(n, i) * cdf(i, h - 1) * cdf(n - i, h - 1) for i in range(1, n)),
        ZERO,
    )


@cache
def skeleton(tree):
    n = len(internal_heights(tree)) + 1
    return n if n <= BOUNDARY else tuple(map(skeleton, tree))


def blocks(skel):
    if isinstance(skel, int):
        return [skel]
    return blocks(skel[0]) + blocks(skel[1])


def raw_pair(tree):
    x, y = short(tree, 1), short(tree, 2)
    return x, y, x*x, x*y, y*y


def means_cov(raw):
    x, y, xx, xy, yy = raw
    return x, y, xx - x*x, xy - x*y, yy - y*y


def add_weighted(acc, values, weight):
    for i, value in enumerate(values):
        acc[i] += weight * value


def verify_conditional_marks():
    per_block = {}
    for j in range(1, BOUNDARY + 1):
        raw = [ZERO] * 5
        for tree, probability in law(j):
            add_weighted(raw, raw_pair(tree), probability)
        per_block[j] = means_cov(raw)

    group_counts = {}
    for n in range(BOUNDARY + 1, MAX_LEAVES + 1):
        groups = defaultdict(lambda: [ZERO] * 6)
        for tree, probability in law(n):
            add_weighted(groups[skeleton(tree)], (1,) + raw_pair(tree), probability)
        for skel, (mass, *raw) in groups.items():
            observed = means_cov([v / mass for v in raw])
            parts = [per_block[j] for j in blocks(skel)]
            assert observed == tuple(map(sum, zip(*parts)))
        group_counts[n] = len(groups)
    return group_counts


def length(tree):
    return sum(high - low for low, high in edge_intervals(tree)[1])


def verify_shapes():
    by_n = {}
    for n in range(1, MAX_LEAVES + 1):
        height_mass = defaultdict(Fraction)
        for tree, probability in law(n):
            top, edges = edge_intervals(tree)
            levels = internal_heights(tree)
            assert len(levels) == n - 1 and len(edges) == 2 * (n - 1)
            widths = []
            for h in range(top + 1):
                width = sum(low <= h < high for low, high in edges)
                assert width == sum(level > h for level in levels) + int(top > h)
                if top > h:
                    assert width + short(tree, h) == n
                widths.append(width)
            assert sum(widths) == length(tree)
            height_mass[top] += probability
        assert sum(height_mass.values()) == ONE
        for h in range(n):
            assert sum(p for k, p in height_mass.items() if k <= h) == cdf(n, h)
        by_n[n] = len(law(n))
    return by_n


def variance_at_six():
    moments = defaultdict(lambda: [ZERO] * 3)
    for tree, probability in law(6):
        d = edge_intervals(tree)[0]
        ell = length(tree)
        add_weighted(moments[d], (1, ell, ell*ell), probability)
    return sum(second - first*first/mass for mass, first, second in moments.values())


def verify_witnesses():
    cherry = (LEAF, LEAF)
    three = (cherry, LEAF)
    balanced = (cherry, cherry)
    comb = (three, LEAF)
    six_a, six_b = (cherry, balanced), (three, three)
    assert edge_intervals(six_a)[0] == edge_intervals(six_b)[0] == 3
    assert (length(six_a), length(six_b)) == (11, 12)
    for h in range(1, 8):
        assert short(six_a, h) - short(six_b, h) == int(h == 1)
    for r in range(13):
        for h in range(1, r + 5):
            assert short(balanced, h) - short(comb, h) == int(h <= r + 2)
        balanced, comb = (balanced, LEAF), (comb, LEAF)


def main():
    by_n = verify_shapes()
    groups = verify_conditional_marks()
    verify_witnesses()
    coefficients = {
        h: sum(
            (harmonic(k - 1) * cdf(k, h) / (k * (k - 1)) for k in range(2, 2**h + 1)),
            ZERO,
        )
        for h in range(5)
    }
    assert coefficients[1] == Fraction(1, 2)
    assert coefficients[2] == Fraction(19, 24)
    v6 = variance_at_six()
    assert v6 > 0
    print(json.dumps({
        "mean_conditional_length_variance_at_six": str(v6),
        "boundary_size": BOUNDARY,
        "boundary_skeletons_checked_by_n": groups,
        "ordered_shapes_checked_by_n": by_n,
        "ordered_shapes_total": sum(by_n.values()),
        "six_leaf_witness_lengths": [11, 12],
        "witness_wrap_counts_checked": list(range(13)),
        "zeta2_times_one_minus_width": {h: str(v) for h, v in coefficients.items()},
        "zeta2_times_total_variance_lower_bound": str(harmonic(5) * v6 / 30),
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
