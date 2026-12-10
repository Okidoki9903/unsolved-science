"""Verify the witnesses and symmetry counts, then calculate time-sharing results."""

import csv
import json
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path


def verify_encoder_pair(n, p, truth_x, truth_y):
    """Explicitly form a posterior-majority reconstruction for each message pair."""
    alphabet = range(1 << n)
    assert len(truth_x) == len(truth_y) == len(alphabet)
    assert set(truth_y) <= {"0", "1"}
    events = defaultdict(list)
    for x, y in product(alphabet, repeat=2):
        hamming = (x ^ y).bit_count()
        weight = p.numerator ** hamming * (p.denominator - p.numerator) ** (n - hamming)
        events[truth_x[x], truth_y[y]].append((x, y, weight))

    error_x = error_y = 0
    denominator = len(alphabet) * p.denominator ** n
    assert sum(weight for cell in events.values() for _, _, weight in cell) == denominator
    for cell in events.values():
        # Minimize over every possible estimate of each source word separately.
        error_x += min(sum((x ^ choice).bit_count() * weight for x, _, weight in cell) for choice in alphabet)
        error_y += min(sum((y ^ choice).bit_count() * weight for _, y, weight in cell) for choice in alphabet)
    return Fraction(error_x, n * denominator), Fraction(error_y, n * denominator)


def binary_orbit_count(n):
    """Burnside count from cycle lengths, independent of orbit representatives."""
    total_fixed = group_size = 0
    alphabet = range(1 << n)
    for order in permutations(range(n)):
        for offset in alphabet:
            permutation = [offset ^ sum(((x >> i) & 1) << order[i] for i in range(n)) for x in alphabet]
            visited = set()
            cycle_sizes = []
            for x in alphabet:
                if x in visited:
                    continue
                length = 0
                while x not in visited:
                    visited.add(x)
                    x = permutation[x]
                    length += 1
                cycle_sizes.append(length)
            # Output inversion permits fixed binary functions exactly when every cycle is even.
            total_fixed += (1 << len(cycle_sizes)) * (1 + all(length % 2 == 0 for length in cycle_sizes))
            group_size += 2
    assert total_fixed % group_size == 0
    return total_fixed // group_size


def stirling_sum(n, limit):
    counts = [1] + [0] * limit
    for _ in range(n):
        counts = [0] + [counts[j - 1] + j * counts[j] for j in range(1, limit + 1)]
    return sum(counts)


def convex_frontier(points):
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            (ax, ay), (bx, by) = hull[-2:]
            cross = (bx - ax) * (y - ay) - (by - ay) * (x - ax)
            if cross > 0:
                break
            hull.pop()
        hull.append((x, y))
    return hull


def verify(path):
    output = defaultdict(list)
    orbit_count = binary_orbit_count(4)
    partition_count = stirling_sum(8, 4)
    assert orbit_count == 222 and partition_count == 2795
    with path.open(newline="") as file:
        for row in csv.DictReader(file):
            n, x_messages = int(row["block_bits"]), int(row["x_messages"])
            p = Fraction(int(row["flip_num"]), int(row["flip_den"]))
            x, y = row["x_truth_table"], row["y_truth_table"]
            assert len(set(x)) <= x_messages
            assert int(row["x_representatives"]) == (orbit_count if n == 4 else partition_count)
            assert int(row["y_representatives"]) == 1 << ((1 << n) - 1)
            denominator = int(row["distortion_denominator"])
            expected = Fraction(int(row["x_num"]), denominator), Fraction(int(row["y_num"]), denominator)
            assert verify_encoder_pair(n, p, x, y) == expected
            output[n, x_messages, p].append(expected)
    result = {}
    for (n, messages, p), points in output.items():
        assert all(x0 < x1 and y0 > y1 for (x0, y0), (x1, y1) in zip(points, points[1:]))
        expected_worst = min(max(x, y) for x, y in points)
        summary = {
            "deterministic_frontier": [[str(x), str(y)] for x, y in points],
            "convex_frontier_vertices": [[str(x), str(y)] for x, y in convex_frontier(points)],
            "deterministic_min_max_distortion": str(expected_worst),
        }
        if n == 4:
            # Equal rates and symmetric source law make the coordinate-swapped pair feasible.
            assert set(points) == {(y, x) for x, y in points}
            min_combined = min((x + y) / 2 for x, y in points)
            assert min_combined == min((3 + 5 * p) / 16, (2 + p) / 8)
            summary["equal_distortion_time_sharing"] = str(min_combined)
        result[f"n={n}, x_messages={messages}, p={p}"] = summary

    tenth = result["n=4, x_messages=2, p=1/10"]
    assert tenth["deterministic_min_max_distortion"] == "9/40"
    assert tenth["equal_distortion_time_sharing"] == "7/32"
    return result


if __name__ == "__main__":
    path = Path(__file__).with_name("siddsg7-dsbs-pareto-frontiers.csv")
    print(json.dumps(verify(path), indent=2))
