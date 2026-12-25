"""Verify the common-cut covariance matrix and fourth-moment identities exactly."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product

from check_moving_clt import block_sizes, exposed, fixed_weight_moments, marked
from check_width import law


def vector_moments(distribution, dim):
    mass = sum(distribution.values())
    mean = tuple(sum(x[i] * p for x, p in distribution.items()) / mass for i in range(dim))
    centered = [(tuple(a - b for a, b in zip(x, mean)), p / mass) for x, p in distribution.items()]
    covariance = tuple(tuple(sum(p*y[i]*y[j] for y, p in centered) for j in range(dim)) for i in range(dim))
    fourth = sum(p * sum(a*a for a in y)**2 for y, p in centered)
    return mean, covariance, fourth


def rank(matrix):
    rows = [list(r) for r in matrix]
    k = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k+1, len(rows)):
            ratio = rows[i][j] / rows[k][j]
            rows[i] = [a - ratio*b for a, b in zip(rows[i], rows[k])]
        k += 1
    return k


def verify(cut, marks, limit=9):
    dim = len(marks)
    coords = range(dim)
    pairs = list(product(coords, repeat=2))

    def observed(tree):
        return tuple(marked(tree, lo, hi, h) for lo, hi, h in marks)

    block = {}
    for j in range(1, cut+1):
        distribution = defaultdict(Q)
        for t, p in law(j):
            distribution[observed(t)] += p
        block[j] = vector_moments(distribution, dim)
    groups_checked = positive = singular_positive = full_rank = varying_entries = 0
    examples = None
    for n in range(1, limit+1):
        strata = defaultdict(lambda: defaultdict(Q))
        total = defaultdict(Q)
        for t, p in law(n):
            x = observed(t)
            strata[exposed(t, cut)][x] += p
            total[x] += p
        _, population_cov, _ = vector_moments(total, dim)
        skeleton_means = defaultdict(Q)
        expectations = defaultdict(Q)
        squares = defaultdict(Q)
        for skeleton, distribution in strata.items():
            sizes = block_sizes(skeleton)
            mean, cov, fourth = vector_moments(distribution, dim)
            mass = sum(distribution.values())
            assert mean == tuple(sum(block[j][0][a] for j in sizes) for a in coords)
            skeleton_means[mean] += mass
            matrices = [block[j][1] for j in sizes]
            for a, b in pairs:
                assert cov[a][b] == sum(m[a][b] for m in matrices)
                expectations[a,b] += mass * cov[a][b]
                squares[a,b] += mass * cov[a][b]**2
            predicted_fourth = sum(block[j][2] for j in sizes)
            for A, B in combinations(matrices, 2):
                predicted_fourth += 2 * sum(A[i][i] for i in coords) * sum(B[i][i] for i in coords)
                predicted_fourth += 4 * sum(A[a][b] * B[b][a] for a, b in pairs)
            assert fourth == predicted_fourth
            r = rank(cov)
            groups_checked += 1
            positive += int(r > 0)
            singular_positive += int(0 < r < dim)
            full_rank += int(r == dim)
        _, mean_cov, _ = vector_moments(skeleton_means, dim)
        for a, b in pairs:
            weights = {j: moments[1][a][b] for j, moments in block.items()}
            assert (expectations[a,b], squares[a,b]) == fixed_weight_moments(n, cut, weights)
            assert population_cov[a][b] == expectations[a,b] + mean_cov[a][b]
            if a <= b and squares[a,b] > expectations[a,b]**2:
                varying_entries += 1
        if n == limit:
            examples = [[str(v) for v in row] for row in population_cov]
    return {"common_cutoff": cut, "marks_lower_exclusive_upper_inclusive_level": marks,
            "max_leaves": limit, "conditional_matrix_and_fourth_moment_checks": groups_checked,
            "nonzero_conditional_matrices": positive, "singular_nonzero_conditional_matrices": singular_positive,
            "full_rank_conditional_matrices": full_rank, "varying_covariance_entries_across_sizes": varying_entries,
            "unconditional_covariance_at_max_leaves": examples}


if __name__ == "__main__":
    cases = [(6, ((1, 5, 1), (2, 6, 2), (3, 6, 3))),
             (6, ((1, 5, 1), (2, 6, 2), (2, 6, 2))),
             (7, ((1, 7, 1), (2, 7, 2), (3, 7, 3))),
             (8, ((1, 8, 1), (1, 8, 2), (1, 8, 3)))]
    print(json.dumps({"cases": [verify(cut, marks) for cut, marks in cases]}, indent=2))
