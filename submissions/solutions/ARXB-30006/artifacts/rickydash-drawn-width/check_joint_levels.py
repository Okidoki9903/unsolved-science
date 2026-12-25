"""Exact mixed width moments and resampling checks for nested size ranges."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import prod

from check_moving_clt import exposed, marked
from check_moving_width import leaves, tall_moments
from check_width import LEAF, cdf, edge_intervals, law, split


@cache
def restricted_mean(n, h, gate):
    """E[number of tall-h clades times the indicator of root height <= gate]."""
    if n == 1 or gate <= h:
        return Q(0)
    total = cdf(n, gate) - cdf(n, h)
    for i in range(1, n):
        j = n - i
        total += split(n, i) * (restricted_mean(i, h, gate-1) * cdf(j, gate-1)
                                + restricted_mean(j, h, gate-1) * cdf(i, gate-1))
    return total


@cache
def mixed_moments(n, h, k):
    """Return E[tall(h)tall(k)] and E[width(h)width(k)] by root recursion."""
    if n == 1:
        return Q(0), Q(0)
    assert 0 <= h <= k
    child_product = Q(0)
    for i in range(1, n):
        j = n - i
        terms = mixed_moments(i, h, k)[0] + mixed_moments(j, h, k)[0]
        terms += tall_moments(i, h)[0] * tall_moments(j, k)[0]
        terms += tall_moments(i, k)[0] * tall_moments(j, h)[0]
        child_product += split(n, i) * terms
    pk = 1 - cdf(n, k)
    child_k = tall_moments(n, k)[0] - pk
    child_h = tall_moments(n, h)[0] - (1 - cdf(n, h))
    child_h_short_k = restricted_mean(n, h, k) - (cdf(n, k) - cdf(n, h))
    mixed_root_child = child_k + child_h - child_h_short_k
    return child_product + mixed_root_child + pk, child_product + 2 * mixed_root_child + 4 * pk


def verify_moments(limit):
    comparisons = shapes = unequal = 0
    for n in range(1, limit + 1):
        levels = range(n)
        pairs = list(combinations_with_replacement(levels, 2))
        observed = defaultdict(Q)
        for tree, p in law(n):
            shapes += 1
            _, edges = edge_intervals(tree)
            widths = [sum(a <= h < b for a, b in edges) for h in levels]
            for h, k in pairs:
                observed[h, k] += p * widths[h] * widths[k]
        for h, k in pairs:
            assert mixed_moments(n, h, k)[1] == observed[h, k]
            comparisons += 1
            unequal += int(h < k)
    return {"max_leaves": limit, "ordered_shapes": shapes, "width_cross_moments": comparisons,
            "distinct_height_cross_moments": unequal}


@cache
def block_paths(tree, cut):
    if leaves(tree) <= cut:
        return (((), tree),)
    return tuple(((side,) + path, block) for side, child in enumerate(tree)
                 for path, block in block_paths(child, cut))


@cache
def replace_at(tree, path, new):
    if not path:
        return new
    side, rest = path[0], path[1:]
    children = list(tree)
    children[side] = replace_at(children[side], rest, new)
    return tuple(children)


@cache
def candidate_paths(tree, low, high):
    if leaves(tree) <= low:
        return ()
    own = ((),) if leaves(tree) <= high else ()
    return own + tuple((side,) + path for side, child in enumerate(tree)
                       for path in candidate_paths(child, low, high))


@cache
def low_oscillation(size, low, cut, h):
    support = [marked(t, low, cut, h) for t, _ in law(size)]
    return max(support) - min(support)


def predicted_influences(paths_sizes, candidates, h):
    """Closed forms use only the exposed skeleton and the independent height CDFs."""
    sums = [Q(0)] * len(paths_sizes)
    for v in candidates:
        probabilities = []
        for path, size in paths_sizes:
            below = path[:len(v)] == v
            probabilities.append(1 - cdf(size, h - (len(path) - len(v))) if below else Q(0))
        none = prod(1-p for p in probabilities)
        for i, p in enumerate(probabilities):
            sums[i] += 2 * none * p
    return sums


def verify_resampling(n, low, cut, low_h, high_low, high_end, high_h):
    # Full shapes are enumerated under the split law. Block replacements are independent fresh shapes.
    groups = {}
    for tree, p in law(n):
        skeleton = exposed(tree, cut)
        blocks = block_paths(tree, cut)
        paths_sizes = tuple((path, leaves(t)) for path, t in blocks)
        if skeleton not in groups:
            groups[skeleton] = {
                "paths_sizes": paths_sizes, "candidates": candidate_paths(tree, high_low, high_end),
                "mass": Q(0), "x": Q(0), "y": Q(0), "xy": Q(0),
                "changes": [Q(0)] * len(blocks),
            }
        group = groups[skeleton]
        assert paths_sizes == group["paths_sizes"]
        x = marked(tree, low, cut, low_h)
        y = marked(tree, high_low, high_end, high_h)
        group["mass"] += p
        group["x"] += p*x
        group["y"] += p*y
        group["xy"] += p*x*y
        for index, (path, old) in enumerate(blocks):
            if leaves(old) < 4:
                continue  # The height is deterministic through three leaves.
            for fresh, prob in law(leaves(old)):
                if edge_intervals(fresh)[0] == edge_intervals(old)[0]:
                    continue
                after = marked(replace_at(tree, path, fresh), high_low, high_end, high_h)
                group["changes"][index] += p * prob * abs(after - y)

    nonzero_cov = active_influences = two_active = 0
    example = None
    for skeleton, group in groups.items():
        mass = group["mass"]
        cov = group["xy"]/mass - (group["x"]/mass) * (group["y"]/mass)
        paths_sizes = group["paths_sizes"]
        influence = [v/mass for v in group["changes"]]
        assert influence == predicted_influences(paths_sizes, group["candidates"], high_h)
        assert 4 * sum(influence) <= 3 * len(group["candidates"])  # 2/e < 3/4
        bound = sum(q * low_oscillation(size, low, cut, low_h)
                    for q, (_, size) in zip(influence, paths_sizes))
        assert abs(cov) <= bound
        nonzero_cov += int(cov != 0)
        active_influences += sum(v > 0 for v in influence)
        two_active += int(sum(v > 0 for v in influence) >= 2)
        if skeleton == (4, 4) and low == 3 and low_h == 2 and high_low == 7 and high_h == 3:
            assert cov == Q(144, 1331) and sum(influence) == Q(288, 1331)
            example = {"skeleton_sizes": [4, 4], "conditional_covariance": str(cov),
                       "sum_of_resampling_influences": str(sum(influence))}
    result = {"leaves": n, "low_band": [low, cut], "low_level": low_h,
              "high_band": [high_low, high_end], "high_level": high_h, "skeletons": len(groups),
              "boundary_block_influences": sum(len(g["changes"]) for g in groups.values()),
              "positive_block_influences": active_influences, "nonzero_conditional_covariances": nonzero_cov,
              "skeletons_with_multiple_influential_blocks": two_active}
    if example:
        result["two_block_example"] = example
    return result


if __name__ == "__main__":
    cases = [(8, 3, 4, 2, 7, 8, 3), (9, 2, 5, 2, 5, 9, 4),
             (10, 3, 5, 2, 6, 10, 4), (10, 2, 4, 1, 5, 10, 5)]
    output = {"mixed_moments": verify_moments(10),
              "conditional_resampling": [verify_resampling(*c) for c in cases]}
    print(json.dumps(output, indent=2))
