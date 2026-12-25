"""Exact stopping-line checks and finite tail intensities for DTCS trees."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

from check import ordered_collision, root_split, size, tree_law


@cache
def unordered_moment(n, order):
    if n == 1:
        return Fraction(1)
    result = sum(
        (2 * root_split(n, i)) ** order
        * unordered_moment(i, order) * unordered_moment(n - i, order)
        for i in range(1, (n + 1) // 2)
    )
    if n % 2 == 0:
        half = n // 2
        placements = 2 ** (order - 1)
        result += root_split(n, half) ** order * (
            placements * unordered_moment(half, order) ** 2
            - (placements - 1) * unordered_moment(half, 2 * order)
        )
    return result


def expected_counts(n, lower):
    means = [Fraction(0) for _ in range(n + 1)]
    means[n] = Fraction(1)
    for parent in range(n, lower, -1):
        for j in range(lower, parent):
            means[j] += means[parent] * 2 * root_split(parent, j)
    return means


def intensity(n, lower):
    means = expected_counts(n, lower)
    return {
        convention: str(sum(means[j] ** 2 * collision(j) / 2 for j in range(lower, n + 1)))
        for convention, collision in (
            ('ordered', ordered_collision),
            ('unordered', lambda j: unordered_moment(j, 2)),
        )
    }


@cache
def locations(tree):
    """Each pair records a non-leaf clade and its direct parent's size."""
    nodes = []
    def visit(t, parent_size):
        if t:
            nodes.append((t, parent_size))
            for child in t:
                visit(child, size(t))
    visit(tree, size(tree) + 1)
    return tuple(nodes)


def pairs(samples):
    return sum(comb(count, 2) for count in Counter(samples).values())


def profile_probability(samples, law):
    counts = Counter(samples)
    arrangements = factorial(len(samples)) // prod(factorial(k) for k in counts.values())
    return arrangements * prod(law[t] ** k for t, k in counts.items())


def check_cut(n, lower, upper, unordered, means):
    sizes = range(lower, upper + 1)
    missed, affected, possible = Counter(), Counter(), Counter()
    profiles, counts = Counter(), Counter()
    for tree, weight in tree_law(n, unordered).items():
        all_nodes = {j: [] for j in sizes}
        stopped = {j: [] for j in sizes}
        for t, parent_size in locations(tree):
            j = size(t)
            if lower <= j <= upper:
                all_nodes[j].append(t)
                if parent_size > upper:
                    stopped[j].append(t)
        for j in sizes:
            total, keep = len(all_nodes[j]), len(stopped[j])
            missed[j] += weight * (total - keep)
            affected[j] += weight * (pairs(all_nodes[j]) - pairs(stopped[j]))
            possible[j] += weight * (comb(total, 2) - comb(keep, 2))
        profile = tuple(tuple(sorted(stopped[j])) for j in sizes)
        profiles[profile] += weight
        counts[tuple(map(len, profile))] += weight

    for j in sizes:
        via_parents = sum(means[l] * 2 * root_split(l, j) for l in range(j + 1, upper + 1))
        assert via_parents == missed[j]
        collision = sum(p * p for p in tree_law(j, unordered).values())
        assert affected[j] == possible[j] * collision
    for profile, mass in profiles.items():
        predicted = prod(profile_probability(group, tree_law(j, unordered)) for j, group in zip(sizes, profile))
        assert counts[tuple(map(len, profile))] * predicted == mass
    assert sum(profiles.values()) == sum(counts.values()) == 1
    return len(profiles), sum(value > 0 for value in affected.values())


@cache
def shape_probability(tree):
    if not tree:
        return Fraction(1)
    left, right = tree
    return root_split(size(tree), size(left)) * shape_probability(left) * shape_probability(right)


@cache
def forget_order(tree):
    return tuple(sorted(forget_order(child) for child in tree))


def check_mixed_cut():
    # A specified positive-probability ordered cut of the 18-leaf law has
    # structure ((4,4),(5,5)). Both equality indicators can vary.
    cut_mass = root_split(18, 8) * root_split(8, 4) * root_split(10, 5)
    joint = {ordered: Counter() for ordered in (True, False)}
    four, five = tree_law(4, False), tree_law(5, False)
    cases = 0
    for a, b, c, d in product(four, four, five, five):
        conditional = shape_probability(((a, b), (c, d))) / cut_mass
        joint[True][a == b, c == d] += conditional
        joint[False][forget_order(a) == forget_order(b), forget_order(c) == forget_order(d)] += conditional
        cases += 1
    for ordered, pmf in joint.items():
        sf, sg = (sum(p * p for p in tree_law(j, not ordered).values()) for j in (4, 5))
        for u, v in product((False, True), repeat=2):
            expected = (sf if u else 1 - sf) * (sg if v else 1 - sg)
            assert pmf[u, v] == expected > 0
    return {'ordered_completions': cases, 'cut_probability': str(cut_mass),
            'both_pairs_match_given_cut': {('ordered' if ordered else 'unordered'): str(pmf[True, True])
                                           for ordered, pmf in joint.items()}}


def exact_checks():
    bands = profiles = identities = positive = 0
    for n in range(4, 11):
        means = expected_counts(n, 2)
        for unordered in (False, True):
            direct = Counter()
            for tree, p in tree_law(n, unordered).items():
                for t, _ in locations(tree):
                    direct[size(t)] += p
            for j in range(2, n + 1):
                assert direct[j] == means[j]
                s = sum(p * p for p in tree_law(j, unordered).values())
                assert s == (unordered_moment(j, 2) if unordered else ordered_collision(j))
            for m in range(2, n // 2 + 1):
                for b in range(m, min(2 * m, n)):
                    case_profiles, positive_sizes = check_cut(n, m, b, unordered, means)
                    profiles += case_profiles
                    positive += positive_sizes
                    bands += 1
                    identities += b - m + 1
    return {'maximum_enumerated_leaf_count': 10, 'band_and_orientation_cases': bands,
            'sizewise_omitted_count_and_affected_pair_identities': identities,
            'tested_conditional_joint_shape_profiles': profiles,
            'instances_with_positive_expected_affected_pairs': positive,
            'mixed_cut': check_mixed_cut(), 'example_intensity_n16_m5': intensity(16, 5)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--intensity', nargs=2, type=int, metavar=('N', 'M'))
    args = parser.parse_args()
    if args.intensity:
        n, m = args.intensity
        if not 2 <= m <= n:
            parser.error('Require 2 <= M <= N.')
        result = intensity(n, m)
    else:
        if not __debug__:
            raise SystemExit('Run without -O so the assertions execute.')
        result = exact_checks()
    print(json.dumps(result, indent=2))
