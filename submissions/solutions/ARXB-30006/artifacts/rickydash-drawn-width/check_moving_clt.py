"""Check the moving-width CLT's conditional moment identities exactly, on small trees."""

import json
from collections import defaultdict
from fractions import Fraction
from functools import cache

from check_moving_width import leaves
from check_width import LEAF, edge_intervals, law, split


@cache
def marked(tree, low, high, h):
    if tree == LEAF:
        return 0
    own = low < leaves(tree) <= high and edge_intervals(tree)[0] > h
    return int(own) + sum(marked(child, low, high, h) for child in tree)


@cache
def exposed(tree, cutoff):
    if leaves(tree) <= cutoff:
        return leaves(tree)
    return tuple(exposed(child, cutoff) for child in tree)


@cache
def block_sizes(skeleton):
    if isinstance(skeleton, int):
        return (skeleton,)
    return block_sizes(skeleton[0]) + block_sizes(skeleton[1])


def fixed_weight_moments(n, cutoff, weights):
    """Unconditional first two raw moments of a deterministic boundary sum."""
    first = {j: weights[j] for j in range(1, cutoff + 1)}
    second = {j: weights[j]**2 for j in first}
    for j in range(cutoff + 1, n + 1):
        first[j] = sum(split(j, i) * (first[i] + first[j-i]) for i in range(1, j))
        second[j] = sum(
            split(j, i) * (second[i] + second[j-i] + 2 * first[i] * first[j-i])
            for i in range(1, j)
        )
    return first[n], second[n]


def verify(low, cutoff, h, max_leaves=9):
    means, variances, fourths = {}, {}, {}
    for j in range(1, cutoff + 1):
        support = [(marked(t, low, cutoff, h), p) for t, p in law(j)]
        mean = sum(x*p for x, p in support)
        means[j] = mean
        variances[j] = sum(p*(x-mean)**2 for x, p in support)
        fourths[j] = sum(p*(x-mean)**4 for x, p in support)

    groups_checked = positive_groups = varying_variances = multiple_random_blocks = 0
    variance_example = None
    for n in range(1, max_leaves + 1):
        by_skeleton = defaultdict(lambda: defaultdict(Fraction))
        for tree, p in law(n):
            count = marked(tree, low, cutoff, h)
            height = edge_intervals(tree)[0]
            assert low*count <= n*height
            by_skeleton[exposed(tree, cutoff)][count] += p
        all_mean = all_second = mean_v = second_v = mean_m = second_m = Fraction(0)
        for skeleton, counts in by_skeleton.items():
            mass = sum(counts.values())
            mean = sum(y*p for y, p in counts.items()) / mass
            variance = sum((y-mean)**2*p for y, p in counts.items()) / mass
            fourth = sum((y-mean)**4*p for y, p in counts.items()) / mass
            sizes = block_sizes(skeleton)
            block_v = [variances[j] for j in sizes]
            assert mean == sum(means[j] for j in sizes)
            assert variance == sum(block_v)
            # For independent centered variables the mixed (2,2) terms survive.
            fourth_by_blocks = sum(fourths[j] for j in sizes)
            fourth_by_blocks += 3 * (variance**2 - sum(v**2 for v in block_v))
            assert fourth == fourth_by_blocks
            groups_checked += 1
            positive_groups += int(variance > 0)
            multiple_random_blocks += int(sum(v > 0 for v in block_v) >= 2)
            mean_v += mass * variance
            second_v += mass * variance**2
            mean_m += mass * mean
            second_m += mass * mean**2
            all_mean += sum(y*p for y, p in counts.items())
            all_second += sum(y*y*p for y, p in counts.items())
        assert (mean_m, second_m) == fixed_weight_moments(n, cutoff, means)
        assert (mean_v, second_v) == fixed_weight_moments(n, cutoff, variances)
        assert all_second-all_mean**2 == mean_v + second_m-mean_m**2
        var_v = second_v-mean_v**2
        varying_variances += int(var_v > 0)
        if n == max_leaves:
            variance_example = {
                "leaves": n, "mean_conditional_variance": str(mean_v),
                "variance_of_conditional_variance": str(var_v),
            }
    return {
        "size_band": [low, cutoff], "level": h,
        "skeleton_moment_checks": groups_checked,
        "positive_conditional_variances": positive_groups,
        "skeletons_with_two_or_more_random_block_marks": multiple_random_blocks,
        "sizes_with_random_conditional_variance": varying_variances,
        "example": variance_example,
    }


if __name__ == "__main__":
    cases = [verify(*row) for row in ((1, 4, 2), (2, 6, 2), (3, 7, 3), (2, 5, 1))]
    print(json.dumps({"max_leaves": 9, "cases": cases}, indent=2))
