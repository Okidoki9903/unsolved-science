"""Exact time windows for a new pairing, first improvement, and unrestricted agreement."""

import argparse
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from statistics import mean, median

import numpy as np

from agreement import SOURCE, read_sensor, rounded
from audit import edges_within, nearest_assignment
from fixed_window import fixed_cost

WINDOWS = (15, 30, 60, 120)


def day_row(left, right):
    pairs, ways = nearest_assignment(edges_within(left, right, 450))
    if len(pairs) < 48:
        return None
    assert ways == 1
    t, u = np.array(pairs, dtype=np.int64).T
    assert np.all(t % 60 == 0) and np.all(u % 60 == 0)
    lag = abs(np.subtract.outer(t, u)) // 60
    a, b = np.array([left[v] for v in t]), np.array([right[v] for v in u])
    cost = abs(np.subtract.outer(a, b))
    original = int(cost.trace())
    floor = int(abs(np.sort(a) - np.sort(b)).sum())
    native = int(lag.diagonal().max())
    # A cycle crossing a cut requires both crossing directions. On ordered
    # clocks its two adjacent cross-edges then fit the same window.
    adjacent = np.maximum(lag.diagonal(1), lag.diagonal(-1))
    first_alternative = max(native, int(adjacent.min()))

    @lru_cache(None)
    def minimum(minutes):
        return fixed_cost(cost, lag, minutes)["cost_sum"]

    separations = np.unique(lag[lag >= native])

    def first_cost_at_most(target):
        low, high = 0, len(separations) - 1
        while low < high:
            mid = (low + high) // 2
            if minimum(int(separations[mid])) <= target:
                high = mid
            else:
                low = mid + 1
        first = int(separations[low])
        assert minimum(first) <= target
        if first > native:
            assert minimum(first - 1) > target
        return first

    improve_at = first_cost_at_most(original - 1) if floor < original else None
    reach_floor = first_cost_at_most(floor)
    fixed = [minimum(h) for h in WINDOWS]
    assert original == fixed[0] and floor <= fixed[-1]
    assert all(i >= j for i, j in zip(fixed, fixed[1:]))
    if improve_at is not None:
        assert first_alternative <= improve_at <= reach_floor
    return [len(pairs), original, floor, first_alternative, improve_at, reach_floor, *fixed]


def analyze(directory, baseline):
    groups = []
    base = baseline["scenarios"]["450s_minimum_48"]
    for person, reference in zip(SOURCE["bilateral_ids"], base["coverage_in_source_id_order"], strict=True):
        left, left_origin, left_days, _ = read_sensor(directory, person, 1)
        right, right_origin, right_days, _ = read_sensor(directory, person, 2)
        assert left_origin == right_origin
        by_day = [day_row(left[d], right[d]) for d in sorted(left_days & right_days)]
        rows = [row for row in by_day if row is not None]
        assert len(rows) == reference["days"] and sum(row[0] for row in rows) == reference["pairs"]
        groups.append(rows)
    rows = [row for group in groups for row in group]

    def weighted(k):
        return mean(mean(Fraction(row[k], 10 * row[0]) for row in group) for group in groups)

    observed, floor = weighted(1), weighted(2)
    assert rounded(observed) == base["mean_mmol_l"]["observed"]
    assert rounded(floor) == base["mean_mmol_l"]["unrestricted"]
    assert rounded(floor / observed) == base["fraction_remaining"]["unrestricted"]
    transitions = {}
    for k, name in ((3, "alternative"), (4, "strict_improvement"), (5, "unrestricted")):
        values = [row[k] for row in rows if row[k] is not None]
        transitions[name] = {
            "defined_days": len(values), "undefined_days": len(rows) - len(values),
            "minutes_min_median_max": [min(values), median(values), max(values)] if values else None,
        }
    limits = {}
    for k, h in enumerate(WINDOWS, start=6):
        bound = weighted(k)
        limits[str(h)] = {
            "mean_mmol_l": rounded(bound),
            "fraction_of_observed": rounded(bound / observed),
            "days_with_alternative": sum(row[3] <= h for row in rows),
            "days_with_strict_improvement": sum(row[4] is not None and row[4] <= h for row in rows),
            "days_attaining_unrestricted": sum(row[5] <= h for row in rows),
        }
    fingerprint = sha256(json.dumps(groups, separators=(",", ":")).encode()).hexdigest()
    return {
        "mode": "fixed Lausanne primary matched observations, native clock minutes",
        "people": len(groups), "days": len(rows), "pairs": sum(row[0] for row in rows),
        "observed_mmol_l": rounded(observed), "unrestricted_mmol_l": rounded(floor),
        "unrestricted_fraction_of_observed": rounded(floor / observed),
        "fixed_windows_minutes": limits, "first_window": transitions,
        "all_day_quantities_sha256": fingerprint,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("baseline", type=Path)
    args = parser.parse_args()
    print(json.dumps(analyze(args.directory, json.loads(args.baseline.read_text())), indent=2))
