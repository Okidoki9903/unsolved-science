"""Check time-window thresholds using the Zenodo clocks, dense costs, and Hall witnesses."""

import argparse
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, maximum_bipartite_matching

from verify_lausanne import decode, time_dp


def first_minute(low, high, predicate):
    """A monotone predicate is true at high and false below the first feasible minute."""
    while low < high:
        trial = (low + high) // 2
        if predicate(trial):
            high = trial
        else:
            low = trial + 1
    assert predicate(low) and (low == 0 or not predicate(low - 1))
    return low


def hall_obstruction(graph):
    """Find a set of rows whose full neighborhood has strictly fewer vertices."""
    matching = maximum_bipartite_matching(csr_matrix(graph), perm_type="column")
    rows = matching < 0
    assert rows.any()
    inverse = np.full(graph.shape[1], -1, dtype=int)
    inverse[matching[~rows]] = np.flatnonzero(~rows)
    while True:
        neighbors = graph[rows, :].any(axis=0)
        partners = inverse[neighbors]
        assert np.all(partners >= 0)
        if rows[partners].all():
            break
        rows[partners] = True
    assert int(rows.sum()) > int(neighbors.sum())


def check_day(left, right):
    paths = time_dp(left, right, 450, exhaustive=True)
    path = next(paths)
    if len(path) < 48:
        return None
    assert next(paths, None) is None
    t, u = zip(*path)
    a = np.array([left[i] for i in t])
    b = np.array([right[j] for j in u])
    seconds = abs(np.subtract.outer(t, u))
    assert np.all(seconds % 60 == 0)
    distances = seconds // 60
    losses = abs(np.subtract.outer(a, b))
    native = int(distances.diagonal().max())
    high = int(distances.max())
    equal_rows = int(losses.trace())

    # An optimal one-dimensional transport potential from the empirical CDFs.
    thresholds = np.arange(min(a.min(), b.min()), max(a.max(), b.max()))
    balance = (a[:, None] <= thresholds).sum(axis=0) - (b[:, None] <= thresholds).sum(axis=0)
    floor = int(abs(balance).sum())
    potential = np.r_[0, -np.cumsum(np.sign(balance))]
    origin = min(a.min(), b.min())
    row_value, col_value = potential[a - origin], potential[b - origin]
    slack = losses - np.subtract.outer(row_value, col_value)
    assert int(row_value.sum() - col_value.sum()) == floor and np.all(slack >= 0)
    tight = slack == 0

    @lru_cache(None)
    def dense(minutes):
        if minutes < native:
            try:
                linear_sum_assignment(np.where(distances <= minutes, losses, np.inf))
            except ValueError:
                return None
            raise AssertionError("matching below the chronological bottleneck")
        rows, cols = linear_sum_assignment(np.where(distances <= minutes, losses, np.inf))
        assert len(rows) == len(a) and np.all(distances[rows, cols] <= minutes)
        return int(losses[rows, cols].sum())

    def different(minutes):
        if minutes < native:
            assert dense(minutes) is None
            return False
        n_components, _ = connected_components(distances <= minutes, directed=True, connection="strong")
        return n_components < len(a)

    def optimal_matching(minutes):
        graph = tight & (distances <= minutes)
        partners = maximum_bipartite_matching(csr_matrix(graph), perm_type="column")
        if np.any(partners < 0):
            return False
        assert len(set(partners)) == len(a) and int(losses[np.arange(len(a)), partners].sum()) == floor
        return True

    alternative = first_minute(native, high, different)
    def improved(minutes):
        best = dense(minutes)
        return best is not None and best < equal_rows
    first_improvement = first_minute(native, high, improved) if floor < equal_rows else None
    optimum = first_minute(native, high, optimal_matching)
    hall_obstruction(tight & (distances <= optimum - 1))
    assert dense(optimum) == floor
    previous = dense(optimum - 1)
    assert previous is None or previous > floor
    fixed = [dense(r) for r in (15, 30, 60, 120)]
    return [len(path), equal_rows, floor, alternative, first_improvement, optimum, *fixed]


def validate_endpoints(groups, published):
    rows = sum(groups, [])
    assert [len(groups), len(rows), sum(row[0] for row in rows)] == [published[k] for k in ("people", "days", "pairs")]
    encoded = json.dumps(groups, separators=(",", ":")).encode()
    assert sha256(encoded).hexdigest() == published["all_day_quantities_sha256"]
    def pooled(column):
        return sum(Fraction(row[column], row[0] * 10 * len(group) * len(groups))
                   for group in groups for row in group)
    def rounded(value):
        return round(float(value), 8)
    assert rounded(pooled(1)) == published["observed_mmol_l"]
    assert rounded(pooled(2)) == published["unrestricted_mmol_l"]
    assert rounded(pooled(2) / pooled(1)) == published["unrestricted_fraction_of_observed"]
    for i, radius in enumerate((15, 30, 60, 120), 6):
        result = published["fixed_windows_minutes"][str(radius)]
        assert rounded(pooled(i)) == result["mean_mmol_l"]
        assert rounded(pooled(i) / pooled(1)) == result["fraction_of_observed"]
        assert sum(row[3] <= radius for row in rows) == result["days_with_alternative"]
        assert sum(row[i] < row[1] for row in rows) == result["days_with_strict_improvement"]
        assert sum(row[i] == row[2] for row in rows) == result["days_attaining_unrestricted"]
    for column, kind in enumerate(("alternative", "strict_improvement", "unrestricted"), 3):
        values = sorted(row[column] for row in rows if row[column] is not None)
        n = len(values)
        result = published["first_window"][kind]
        assert result["defined_days"] == n and result["undefined_days"] == len(rows) - n
        extrema = [values[0], (values[(n-1)//2]+values[n//2])/2, values[-1]] if n else None
        assert extrema == result["minutes_min_median_max"]
    return {
        "dense_fixed_window_assignments": 4 * len(rows),
        "first_alternative_and_preceding_minute_verified": len(rows),
        "defined_first_improvements_and_preceding_minute_verified": sum(r[4] is not None for r in rows),
        "no_improvement_possible_days": sum(r[4] is None for r in rows),
        "optimal_full_matching_and_preceding_hall_obstruction": len(rows),
        "all_daily_cells_and_aggregate_endpoints_reproduced": True,
    }


def replay(raw, archive, result):
    source = json.loads(Path(__file__).with_name("source.json").read_text())
    assert sha256(archive.read_bytes()).hexdigest() == source["zip_sha256"]
    entries = {r["filename"]: r for r in source["files"]}
    groups = []
    with ZipFile(archive) as zipped:
        for person in source["bilateral_ids"]:
            sensors = [decode(zipped, raw, entries[f"glucose_MSS{person}-{i}.csv"], True) for i in (1, 2)]
            (left, origin_a), (right, origin_b) = sensors
            assert origin_a == origin_b
            rows = [check_day(left[d], right[d]) for d in sorted(left.keys() & right.keys())]
            groups.append([row for row in rows if row is not None])
    return validate_endpoints(groups, result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(args.directory, args.archive, json.loads(args.result.read_text())), indent=2))
