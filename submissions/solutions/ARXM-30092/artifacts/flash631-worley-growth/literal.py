"""Compare counts.py with explicit finite ideal lattices. Run with Python 3.10+."""

import json
from itertools import combinations
from math import comb


def literal(r):
    """Build the forced poset through the given prefix by filling degree deficits."""
    lower = []
    points = {}
    ideals = {frozenset()}
    rows = {(s, m): [0] * (s + 1) for s in range(len(r))
            for m in range(1, len(r) - s + 1)}
    thresholds = []
    unbounded = []
    degrees = []

    for s in range(len(r) + 1):
        histogram = [0] * (s + 1)
        records = []
        for ideal in ideals:
            maxima = ideal.difference(*(lower[point] for point in ideal))
            old_addable = [point for j in range(s) for subset in combinations(ideal, j)
                           for point in points.get(frozenset(subset), ()) if point not in ideal]
            histogram[len(maxima)] += 1
            records.append((ideal, maxima, old_addable))
        degrees.append(histogram)
        threshold = max((len(addable) - len(maxima)
                         for _, maxima, addable in records), default=None)
        thresholds.append(threshold)
        unbounded.append(max((max(1, len(addable)) - len(maxima)
                              for _, maxima, addable in records), default=None))
        if s == len(r):
            break
        if threshold is not None and r[s] < threshold:
            raise ValueError(f"rank {s} requires at least {threshold}")

        following = set()
        for ideal, maxima, addable in records:
            needed = r[s] + len(maxima) - len(addable)
            fresh = range(len(lower), len(lower) + needed)
            points[ideal] = fresh
            addable.extend(fresh)
            lower.extend([ideal] * needed)
            following.update(ideal | {point} for point in addable)
            for m in range(1, min(len(addable), len(r) - s) + 1):
                for selected in combinations(addable, m):
                    k = sum(all(point in lower[upper] for upper in selected)
                            for point in maxima)
                    rows[s, m][k] += 1
        ideals = following

    return {"rows": rows, "thresholds": thresholds, "unbounded": unbounded,
            "degrees": degrees}


def compare(analyze):
    """Check a signed grid and prefixes near the unbounded continuation threshold."""
    low, high, max_length = -5, 3, 5
    totals = dict.fromkeys(("feasible_prefixes", "signed_prefixes", "empty_ranks",
                            "last_thresholds", "invalid_extensions", "rows",
                            "cells", "nonzero_cells"), 0)
    checked = {}

    def check_prefix(r):
        if r in checked:
            return checked[r]
        expected = literal(r)
        actual = analyze(r)
        for key, value in expected.items():
            assert actual[key] == value, (r, key, value, actual[key])
        rows = expected["rows"]
        threshold = expected["thresholds"][-1]
        totals["feasible_prefixes"] += 1
        totals["signed_prefixes"] += any(value < 0 for value in r)
        totals["empty_ranks"] += threshold is None
        totals["last_thresholds"] += threshold is not None
        totals["rows"] += len(rows)
        totals["cells"] += sum(map(len, rows.values()))
        totals["nonzero_cells"] += sum(value > 0 for row in rows.values() for value in row)
        if threshold is not None:
            invalid = r + (threshold - 1,)
            try:
                analyze(invalid)
            except ValueError:
                totals["invalid_extensions"] += 1
            else:
                raise AssertionError(f"accepted infeasible prefix {invalid}")
        checked[r] = (threshold, expected["unbounded"][-1])
        return checked[r]

    def visit_grid(r):
        threshold, _ = check_prefix(r)
        if len(r) < max_length:
            first = low if threshold is None else max(low, threshold)
            for value in range(first, high + 1):
                visit_grid(r + (value,))

    def visit_near_unbounded(r):
        _, threshold = check_prefix(r)
        assert threshold is not None
        if len(r) < max_length:
            for value in range(threshold, threshold + 3):
                visit_near_unbounded(r + (value,))

    visit_grid(())
    grid_prefixes = totals["feasible_prefixes"]
    for start in range(1, 5):
        visit_near_unbounded((start,))
    outside_grid_near_unbounded = totals["feasible_prefixes"] - grid_prefixes

    examples = [(1, 2, 3, 5, 9), (2, 2, 4), (5, 3, 1, -1, -3)]
    for r in examples:
        check_prefix(r)

    return {"grid_parameter_range": [low, high], "max_prefix_length": max_length,
            "grid_prefixes": grid_prefixes,
            "outside_grid_near_unbounded": outside_grid_near_unbounded,
            "additional_prefixes": examples, **totals, "result": "PASS"}


def compare_large(analyze):
    """Check partition and Boolean lattice fixtures and a large parameter."""
    # In Young's lattice, removable corners correspond to distinct parts.
    limit = 50
    partitions = [[0] * (n + 1) for n in range(limit + 1)]
    partitions[0][0] = 1
    for part in range(1, limit + 1):
        for n in range(limit, part - 1, -1):
            for old in range(n - part, -1, -part):
                for distinct_parts, count in enumerate(partitions[old]):
                    partitions[n][distinct_parts + 1] += count
    assert partitions == analyze([1] * limit)["degrees"]
    assert sum(partitions[limit]) == 204226

    # In a Boolean lattice, no two addable elements are comparable.
    size = 30
    boolean = analyze([size - 2 * j for j in range(size + 1)])
    assert boolean["thresholds"][1:size + 1] == [size - 2 * j for j in range(1, size + 1)]
    assert boolean["thresholds"][-1] is None
    for (s, m), row in boolean["rows"].items():
        assert row == [comb(size, s) * comb(size - s, m)] + [0] * s

    huge = 2 ** 512
    large_parameter = analyze([huge] * 6)
    assert large_parameter["rows"][0, 6] == [comb(huge, 6)]
    assert large_parameter["degrees"][1] == [0, huge]
    return {"partitions_at_50": sum(partitions[limit]), "boolean_size": size,
            "large_parameter_bits": huge.bit_length(), "result": "PASS"}


if __name__ == "__main__":
    from counts import analyze

    if not __debug__:
        raise RuntimeError("Rerun without -O so all assertions are enabled.")
    print(json.dumps({"signed_prefix_checks": compare(analyze),
                      "large_fixtures": compare_large(analyze)}, indent=2))
