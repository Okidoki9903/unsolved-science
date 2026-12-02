"""Check the band-variance formula and the total variance with exact probabilities."""

import json
from collections import defaultdict
from functools import cache

from check_width import LEAF, MAX_LEAVES, ONE, ZERO, edge_intervals, internal_heights
from check_width import law, length, split


@cache
def band(tree, b, h):
    if tree == LEAF:
        return 0
    levels = internal_heights(tree)
    n = len(levels) + 1
    if n <= b:
        return 0
    return band(tree[0], b, h) + band(tree[1], b, h) + int(n <= 2*b and levels[-1] > h)


def direct_moments(n, observable):
    first = second = ZERO
    for tree, probability in law(n):
        value = observable(tree)
        first += probability * value
        second += probability * value**2
    return first, second - first**2


def check_one_band(b):
    comparisons = 0
    positive_skeleton = 0
    positive_boundary = 0
    for h in range(2*b):
        means = {}
        boundary_variance = {}
        skeleton_variance = {}
        for n in range(1, MAX_LEAVES + 1):
            means[n], variance = direct_moments(n, lambda tree: band(tree, b, h))
            if n <= 2*b:
                for tree, _ in law(n):
                    height = edge_intervals(tree)[0]
                    assert band(tree, b, h) <= height * (height > h)
                boundary_variance[n] = variance
                skeleton_variance[n] = ZERO
                continue
            # Independent evaluation of the right side of the variance identity.
            splits = [(i, split(n, i)) for i in range(1, n)]
            assert means[n] == sum(q * (means[i] + means[n-i]) for i, q in splits)
            boundary_variance[n] = sum(
                q * (boundary_variance[i] + boundary_variance[n-i]) for i, q in splits
            )
            skeleton_variance[n] = sum(
                q * (skeleton_variance[i] + skeleton_variance[n-i]
                     + (means[i] + means[n-i] - means[n])**2)
                for i, q in splits
            )
            assert boundary_variance[n] + skeleton_variance[n] == variance
            comparisons += 1
            positive_skeleton += int(skeleton_variance[n] > 0)
            positive_boundary += int(boundary_variance[n] > 0)
    return {
        "identities_checked_above_boundary": comparisons,
        "with_positive_skeleton_variance": positive_skeleton,
        "with_positive_boundary_variance": positive_boundary,
    }


@cache
def length_by_height(n):
    """Probability, unnormalized first and second length moments, by root height."""
    if n == 1:
        return {0: (ONE, ZERO, ZERO)}
    out = defaultdict(lambda: [ZERO, ZERO, ZERO])
    for i in range(1, n):
        q = split(n, i)
        for a, (pa, fa, sa) in length_by_height(i).items():
            for b, (pb, fb, sb) in length_by_height(n-i).items():
                toll = 2 + abs(a-b)
                mass = pa*pb
                first = fa*pb + pa*fb
                second = sa*pb + pa*sb + 2*fa*fb
                row = out[1 + max(a,b)]
                row[0] += q * mass
                row[1] += q * (first + toll*mass)
                row[2] += q * (second + 2*toll*first + toll**2*mass)
    assert sum(mass for mass, _, _ in out.values()) == ONE
    return dict(out)


def main():
    bands = {b: check_one_band(b) for b in (1, 2, 4)}
    variance_per_leaf = {}
    for n in range(1, 17):
        law_by_height = length_by_height(n)
        first = sum(f for _, f, _ in law_by_height.values())
        second = sum(s for _, _, s in law_by_height.values())
        variance = second - first**2
        if n <= MAX_LEAVES:
            assert (first, variance) == direct_moments(n, length)
        if n in (6, 10, 12, 16):
            variance_per_leaf[n] = str(variance / n)
    v6 = sum(s - f*f/p for p, f, s in length_by_height(6).values())
    assert str(v6) == "540/9727"
    print(json.dumps({
        "band_variance_checks_by_lower_size": bands,
        "direct_enumeration_max_leaves": MAX_LEAVES,
        "finite_total_length_variance_per_leaf": variance_per_leaf,
        "height_conditioned_moment_recursion_max_leaves": 16,
        "mean_conditional_length_variance_at_six": str(v6),
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
