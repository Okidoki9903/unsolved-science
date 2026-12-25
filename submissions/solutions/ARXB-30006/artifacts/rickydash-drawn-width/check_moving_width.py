"""Exact finite checks for the growing-level cladogram proof. Python 3.9+."""

import json
from fractions import Fraction
from functools import cache

from check_width import LEAF, cdf, edge_intervals, law, split


@cache
def tall_moments(n, h):
    """Return E[Y] and E[Y^2] for the tall-clade count."""
    if n == 1:
        return Fraction(0), Fraction(0)
    first = Fraction(0)
    second = Fraction(0)
    for left in range(1, n):
        a, a2 = tall_moments(left, h)
        b, b2 = tall_moments(n - left, h)
        prob = split(n, left)
        first += prob * (a + b)
        second += prob * (a2 + b2 + 2 * a * b)
    tall_root = 1 - cdf(n, h)
    return first + tall_root, second + 2 * first + tall_root


def width_moments(n, h):
    first, second = tall_moments(n, h)
    tall_root = 1 - cdf(n, h)
    return first + tall_root, second + 2 * first + tall_root


@cache
def leaves(tree):
    return 1 if tree == LEAF else leaves(tree[0]) + leaves(tree[1])


@cache
def boundary_counts(tree, k):
    """Count blocks at first entry into sizes <= k, including singleton blocks."""
    size = leaves(tree)
    if size <= k:
        return tuple(int(size == j) for j in range(1, k + 1))
    return tuple(a + b for a, b in zip(*(boundary_counts(t, k) for t in tree)))


@cache
def selected_children(tree, k):
    """Count actual parent-child edges from [2k, 3k] to each size <= k."""
    if tree == LEAF:
        return (0,) * k
    a, b = tree
    child_counts = tuple(x + y for x, y in
                         zip(selected_children(a, k), selected_children(b, k)))
    if not 2 * k <= leaves(tree) <= 3 * k:
        return child_counts
    return tuple(value + int(leaves(a) == j) + int(leaves(b) == j)
                 for j, value in enumerate(child_counts, start=1))


@cache
def expected_clades(n, size):
    if n <= size:
        return Fraction(n == size)
    return sum(split(n, i) * (expected_clades(i, size) + expected_clades(n-i, size))
               for i in range(1, n))


def check_against_shapes():
    shapes = moment_cases = projection_cases = edge_cases = 0
    positive_projection_cases = 0
    for n in range(1, 11):
        mean = [Fraction(0) for _ in range(n)]
        second = mean.copy()
        cuts = (2, 3, 4)
        boundary = {k: [Fraction(0)] * k for k in cuts}
        children = {k: [Fraction(0)] * k for k in cuts}
        for tree, prob in law(n):
            shapes += 1
            _, edges = edge_intervals(tree)
            for h in range(n):
                w = sum(low <= h < high for low, high in edges)
                mean[h] += prob * w
                second[h] += prob * w**2
            for k in cuts:
                for j, (count, selected) in enumerate(
                    zip(boundary_counts(tree, k), selected_children(tree, k))
                ):
                    boundary[k][j] += prob * count
                    children[k][j] += prob * selected

        for h in range(n):
            assert width_moments(n, h) == (mean[h], second[h])
            moment_cases += 1
        for k in cuts:
            for j in range(1, k + 1):
                via_parents = sum(2 * expected_clades(n, size) * split(size, j)
                                  for size in range(2*k, min(3*k, n)+1))
                assert via_parents == children[k][j-1] <= boundary[k][j-1]
                edge_cases += 1
            for h in range(n):
                projection = Fraction(0)
                for j, count in enumerate(boundary[k], start=1):
                    short_prob = cdf(j, h)
                    projection += count * short_prob * (1 - short_prob)
                assert projection <= second[h] - mean[h]**2
                projection_cases += 1
                positive_projection_cases += int(projection > 0)
    return {
        "ordered_shapes": shapes,
        "width_first_and_second_moment_cases": moment_cases,
        "parent_edge_count_cases": edge_cases,
        "projection_lower_bound_cases": projection_cases,
        "strictly_positive_projection_bounds": positive_projection_cases,
    }



def check_positive_variance_bounds():
    """Restrict to the parents used in the proof, with actual finite means."""
    count = 0
    for n in (20, 32, 48):
        for k in (4, 6, 8):
            if n < 3 * k:
                continue
            expected = [
                sum(2 * expected_clades(n, size) * split(size, j)
                    for size in range(2 * k, 3 * k + 1))
                for j in range(1, k + 1)
            ]
            for h in range(2, k - 1):
                bound = Fraction(0)
                for j, weight in enumerate(expected, start=1):
                    prob = cdf(j, h)
                    bound += weight * prob * (1 - prob)
                mean, second = width_moments(n, h)
                assert 0 < bound <= second - mean**2
                count += 1
    return count


def outward_six(x):
    scale = 10**6
    lo, rem = divmod(x.numerator * scale, x.denominator)

    def show(k):
        return f"{k // scale}.{k % scale:06d}"

    return [show(lo), show(lo + int(rem > 0))]


if __name__ == "__main__":
    result = check_against_shapes()
    result["larger_positive_selected_parent_bounds"] = check_positive_variance_bounds()
    result["finite_examples"] = []
    for n, h in ((6, 2), (10, 4), (24, 6), (48, 12)):
        first, second = width_moments(n, h)
        result["finite_examples"].append({
            "leaves": n, "level": h, "mean_interval": outward_six(first),
            "variance_interval": outward_six(second - first**2),
        })
    print(json.dumps(result, indent=2))
