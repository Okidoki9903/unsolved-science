"""Exact joint distributions for small trees and usable finite-tree covariances."""

from collections import defaultdict
import csv
from fractions import Fraction as F
from functools import cache
import json
from pathlib import Path
import sys

import numpy as np


@cache
def harmonic(n):
    return sum((F(1, j) for j in range(1, n + 1)), F(0))


@cache
def splits(n):
    return tuple(F(n, 2 * i * (n - i)) / harmonic(n - 1) for i in range(1, n))


def count_laws(limit):
    labels = tuple(range(2, limit + 1))
    zero = (0,) * len(labels)
    distributions = [{}, {zero: F(1)}]
    for n in range(2, limit + 1):
        law = defaultdict(F)
        for i, q in enumerate(splits(n), start=1):
            for left, p_left in distributions[i].items():
                for right, p_right in distributions[n - i].items():
                    profile = tuple(
                        left[j] + right[j] + int(k == n) for j, k in enumerate(labels)
                    )
                    law[profile] += q * p_left * p_right
        assert sum(law.values()) == 1
        assert all(sum(profile) == n - 1 for profile in law)
        distributions.append(dict(law))
    return distributions


def tag_visits(n):
    reached = [F(0)] * (n + 1)
    reached[n] = F(1)
    for j in range(n, 1, -1):
        for i in range(1, j):
            reached[i] += reached[j] / ((j - i) * harmonic(j - 1))
    return reached


def check_exact(laws):
    limit = len(laws) - 1
    labels = tuple(range(2, limit + 1))
    mean = [[F(0)] * len(labels) for _ in range(limit + 1)]
    local = [{} for _ in range(limit + 1)]
    comparisons = 0
    for n in range(2, limit + 1):
        visit = tag_visits(n)
        for u, k in enumerate(labels):
            mean[n][u] = F(n, k) * visit[k] if k <= n else F(0)
            assert mean[n][u] == sum(p * profile[u] for profile, p in laws[n].items())
        innovations = [
            [
                mean[i][u] + mean[n - i][u] + int(k == n) - mean[n][u]
                for u, k in enumerate(labels)
            ]
            for i in range(1, n)
        ]
        for u in range(n - 1):
            for v in range(u, n - 1):
                g = sum(
                    q * d[u] * d[v] for q, d in zip(splits(n), innovations, strict=True)
                )
                local[n][u, v] = g
                calc = sum(
                    F(n, j) * visit[j] * local[j].get((u, v), 0)
                    for j in range(2, n + 1)
                )
                truth = sum(
                    p * (profile[u] - mean[n][u]) * (profile[v] - mean[n][v])
                    for profile, p in laws[n].items()
                )
                assert calc == truth
                comparisons += 1
    return comparisons


def finite_covariance(n, sizes):
    """Evaluate the conditional innovation and tagged-leaf formulas directly."""
    sizes = np.array(sizes, dtype=int)
    means = np.zeros((n + 1, len(sizes)))
    local = np.zeros((n + 1, len(sizes), len(sizes)))
    h = np.r_[0.0, np.cumsum(1 / np.arange(1, n + 1))]
    for j in range(2, n + 1):
        i = np.arange(1, j)
        q = j / (2 * h[j - 1] * i.astype(float) * (j - i))
        children = means[1:j] + means[j - 1 : 0 : -1]
        average = q @ children
        means[j] = (j == sizes) + average
        deviation = children - average
        local[j] = (deviation.T * q) @ deviation
    weights = np.zeros(n + 1)
    weights[n] = 1.0
    for j in range(n, 1, -1):
        weights[1:j] += weights[j] / (h[j - 1] * np.arange(j - 1, 0, -1))
    k = np.arange(1, n + 1)
    model = (n * (weights[1:] / k)) @ local[1:].reshape(n, -1)
    return means[n], model.reshape(len(sizes), len(sizes))


def main(dest):
    dest.mkdir(parents=True, exist_ok=True)
    laws = count_laws(13)
    tests = check_exact(laws)
    for n in range(2, 14):
        sizes = range(2, n + 1)
        mu, model = finite_covariance(n, sizes)
        observations = np.array([k[: n - 1] for k in laws[n]])
        prob = np.array([float(v) for v in laws[n].values()])
        expectation = prob @ observations
        centered = observations - expectation
        assert np.max(abs(mu - expectation)) < 1e-11
        assert np.max(abs(model - (centered.T * prob) @ centered)) < 1e-11
        assert np.max(abs(model.sum(axis=1))) < 1e-11
    sizes = list(range(2, 9))
    example_n = 4098
    means, cov = finite_covariance(example_n, sizes)
    with (dest / "finite-example.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            [
                "tree_leaves",
                "clade_size_a",
                "clade_size_b",
                "mean_a",
                "mean_b",
                "covariance",
                "covariance_per_leaf",
                "correlation",
            ]
        )
        for u, a in enumerate(sizes):
            for v, b in enumerate(sizes):
                writer.writerow(
                    [
                        example_n,
                        a,
                        b,
                        round(means[u], 10),
                        round(means[v], 10),
                        round(cov[u, v], 10),
                        round(cov[u, v] / example_n, 12),
                        round(cov[u, v] / np.sqrt(cov[u, u] * cov[v, v]), 10),
                    ]
                )
    receipt = {
        "largest_exhaustive_tree": 13,
        "joint_profiles_by_leaf_count": {n: len(laws[n]) for n in range(1, 14)},
        "exact_covariance_comparisons": tests,
        "finite_example_leaves": example_n,
        "finite_example_pair_correlation": float(
            cov[0, 1] / np.sqrt(cov[0, 0] * cov[1, 1])
        ),
    }
    (dest / "exact-checks.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
