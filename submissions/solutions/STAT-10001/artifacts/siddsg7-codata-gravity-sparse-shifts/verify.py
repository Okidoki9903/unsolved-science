#!/usr/bin/env python3
"""Exact GLS profiles, sparse-support tests, and experiment-group contrasts."""

import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from math import erfc, exp, gamma, sqrt
from pathlib import Path


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def solve(matrix, rhs):
    size = len(matrix)
    augmented = [list(map(Fraction, row)) + [Fraction(value)]
                 for row, value in zip(matrix, rhs, strict=True)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if augmented[j][i])
        augmented[i], augmented[pivot] = augmented[pivot], augmented[i]
        scale = augmented[i][i]
        augmented[i] = [value / scale for value in augmented[i]]
        for j, row in enumerate(augmented):
            if j != i and row[i]:
                amount = row[i]
                augmented[j] = [x-amount*y for x, y in zip(row, augmented[i], strict=True)]
    return [row[-1] for row in augmented]


def chi2_tail(value, df):
    z = float(value) / 2
    if df % 2:
        a = 0.5
        tail = erfc(sqrt(z))
    else:
        a = 1.0
        tail = exp(-z)
    while a < df/2:
        a += 1
        tail += z**(a-1) * exp(-z) / gamma(a)
    return tail


@cache
def critical(alpha, df):
    low, high = 0.0, 256.0
    for _ in range(60):
        mid = (low+high) / 2
        if chi2_tail(mid, df) > alpha:
            low = mid
        else:
            high = mid
    return (low+high) / 2


def cross(l, c, r):
    return sum(l[i] * c[i][j] * r[j] for i in range(len(c)) if l[i]
               for j in range(len(c)) if r[j])


def contrast_sse(data, covariance, contrasts):
    if not contrasts:
        return Fraction(0)
    mean = [dot(contrast, data) for contrast in contrasts]
    v = [[cross(a, covariance, b) for b in contrasts] for a in contrasts]
    return dot(mean, solve(v, mean))


def exact_group_fit(data, precision, labels, group_axes):
    independent = []
    echelon = {}
    for labels_on_axis in group_axes:
        for level in sorted(set(labels_on_axis)):
            candidate = [Fraction(label == level) for label in labels_on_axis]
            orthogonalized = candidate.copy()
            for pivot, row in sorted(echelon.items()):
                amount = orthogonalized[pivot]
                orthogonalized = [x-amount*y for x, y in zip(orthogonalized, row, strict=True)]
            remaining = [i for i, x in enumerate(orthogonalized) if x]
            if remaining:
                pivot = remaining[0]
                scale = orthogonalized[pivot]
                echelon[pivot] = [x/scale for x in orthogonalized]
                independent.append(candidate)
    gram = [[cross(a, precision, b) for b in independent] for a in independent]
    rhs = [cross(x, precision, data) for x in independent]
    coefficients = solve(gram, rhs)
    residual = cross(data, precision, data) - dot(coefficients, rhs)
    return residual, len(labels)-len(independent)


def encode(number):
    return {"exact": str(number), "decimal": float(number)}


def calculate(input_data):
    labels, y, sigmas, labs, methods = zip(*input_data["rows"])
    n = len(labels)
    zeros = Fraction(0)
    covariance = [[Fraction(sigmas[i]**2) if i == j else zeros for j in range(n)]
                  for i in range(n)]
    correlation = [[Fraction(i == j) for j in range(n)] for i in range(n)]
    for a, b, rho_string in input_data["correlations"]:
        i, j = labels.index(a), labels.index(b)
        rho = Fraction(rho_string)
        covariance[i][j] = covariance[j][i] = rho*sigmas[i]*sigmas[j]
        correlation[i][j] = correlation[j][i] = rho
    assert all(sum(abs(c) for c in row)-1 < 1 for row in correlation)

    components = []
    unused = set(range(n))
    while unused:
        first = min(unused)
        connected = {first}
        queue = [first]
        while queue:
            node = queue.pop()
            neighbors = {i for i in unused-connected if covariance[node][i]}
            connected.update(neighbors)
            queue.extend(neighbors)
        components.append(sorted(connected))
        unused.difference_update(connected)
    assert sorted(map(len, components)) == [1]*11 + [2, 3]

    def block_moments(component):
        outputs = []
        for retained_count in range(len(component)+1):
            for retained in combinations(component, retained_count):
                c = [[covariance[i][j] for j in retained] for i in retained]
                sub_y = [y[i] for i in retained]
                weights = solve(c, [1]*len(retained))
                t = dot(sub_y, solve(c, sub_y))
                mask = sum(1 << i for i in retained)
                outputs.append((mask, sum(weights), dot(weights, sub_y), t))
        return outputs

    block_results = [block_moments(c) for c in components]
    full = (1 << n)-1
    by_budget = {h: [] for h in range(10)}
    for fit_components in product(*block_results):
        mask = sum(x[0] for x in fit_components)
        h = n-mask.bit_count()
        if h not in by_budget:
            continue
        weight, weighted_y, quadratic = [sum(x[i] for x in fit_components) for i in (1,2,3)]
        center = weighted_y/weight
        sse = quadratic-weighted_y*center
        by_budget[h].append((sse, (full ^ mask), center, weight))

    def names(mask):
        return [label for i, label in enumerate(labels) if mask & (1 << i)]

    results = {}
    for h, fits in by_budget.items():
        best, removed, center, _ = min(fits)
        df = n-h-1
        survivors = [names(mask) for sse, mask, _, _ in sorted(fits)
                     if sse <= critical(0.05, df)]
        observed = [i for i in range(n) if not removed & (1 << i)]
        contrasts = [
            [int(j == i)-int(j == observed[0]) for j in range(n)] for i in observed[1:]
        ]
        assert contrast_sse(y, covariance, contrasts) == best
        point_fit_cutoff = critical(0.05, df+1)
        endpoints = []
        for sse, _, u, w in fits:
            if sse <= point_fit_cutoff:
                radius = sqrt(float((point_fit_cutoff-sse) / w))
                endpoints.append((float(u)-radius, float(u)+radius))
        union = []
        for lower, upper in sorted(endpoints):
            if union and lower <= union[-1][1]:
                union[-1][1] = max(union[-1][1], upper)
            else:
                union.append([lower, upper])
        results[str(h)] = {
            "supports": len(fits), "df": df,
            "minimum_chi_squared": encode(best), "p_value": chi2_tail(best, df),
            "minimizing_correction_support": names(removed), "minimizer_mean_offset": encode(center),
            "fit_supports_not_rejected_at_5_percent": len(survivors),
            "minimal_5_percent_fit_supports": survivors if h <= 7 else None,
            "point_test_supports_at_5_percent": len(endpoints),
            "point_test_union_in_1e_minus11_SI": [
                [6.67430+v/1_000_000 for v in interval] for interval in union
            ],
        }

    precision_columns = [
        solve(covariance, [int(i == j) for i in range(n)]) for j in range(n)
    ]
    precision = list(map(list, zip(*precision_columns, strict=True)))
    group_results = {}
    for group, axes in (("lab", [labs]), ("method", [methods]), ("lab_and_method", [labs, methods])):
        minimum, df = exact_group_fit(y, precision, labels, axes)
        group_results[group] = {"chi_squared": encode(minimum), "df": df,
                                "p_value": chi2_tail(minimum, df)}
    pairs = [("BIPM-01","BIPM-14"), ("HUST-05","HUSTT-18"), ("HUST-09","HUSTT-18")]
    contrasts = [[int(name == a)-int(name == b) for name in labels] for a,b in pairs]
    for contrast in contrasts:
        assert all(dot(contrast, [int(c == label) for c in axis]) == 0
                   for axis in (labs, methods) for label in set(axis))
    joint, df = exact_group_fit(y, precision, labels, [labs, methods])
    assert df == 3 and joint == contrast_sse(y, covariance, contrasts)
    return {"source_table": input_data["source_table"], "record_support_profiles": results,
            "shared_offset_models": group_results, "lab_and_method_nullspace_pairs": pairs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-results", type=Path)
    args = parser.parse_args()
    folder = Path(__file__).parent
    result = calculate(json.loads((folder / "measurements.json").read_text()))
    serialized = json.dumps(result, indent=2) + "\n"
    if args.write_results:
        args.write_results.write_text(serialized)
    else:
        expected = json.loads((folder / "results.json").read_text())
        actual = json.loads(serialized)
        def check(a, b):
            if isinstance(a, float):
                assert abs(a - b) <= 1e-12 * max(1.0, abs(a))
            elif isinstance(a, list):
                for x, y in zip(a, b, strict=True):
                    check(x, y)
            elif isinstance(a, dict):
                assert a.keys() == b.keys()
                for key in a:
                    check(a[key], b[key])
            else:
                assert a == b
        check(actual, expected)
        print("PASS: exact subset profiles, independent contrast checks, and three group models")


if __name__ == "__main__":
    main()
