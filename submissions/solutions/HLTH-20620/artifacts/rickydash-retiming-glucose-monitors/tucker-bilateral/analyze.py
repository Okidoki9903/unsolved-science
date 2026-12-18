"""Exact same-day timing bounds using the full left/right source frames."""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from statistics import mean
import sys

import numpy as np

from decode import full_arms
from fetch import MANIFEST, read_checked

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "openhumans"))
from audit import edges_within, nearest_assignment
sys.path.insert(0, str(BASE))
from fixed_window import fixed_cost

TOLERANCES = (120, 300, 450)
SCENARIOS = ((450, 48), (120, 48), (300, 48), (450, 1), (450, 72))
FIELDS = ("observed", "at_15_minutes", "unrestricted")


def collect_days(rows):
    readings = defaultdict(set)
    for time, glucose in rows:
        readings[time].add(glucose)
    days = defaultdict(dict)
    for time, values in sorted(readings.items()):
        if len(values) == 1:
            day, second = divmod(time, 86400)
            days[day][second] = next(iter(values))
    info = {
        "readings": len(rows), "distinct_timestamps": len(readings),
        "extra_equal_rows": len(rows) - sum(map(len, readings.values())),
        "conflicting_times": sum(len(v) > 1 for v in readings.values()),
        "outside_author_range": sum(not 65 < g < 250 for _, g in rows),
        "subminute_times": sum(time % 60 != 0 for time, _ in rows),
        "backward_steps_in_source_order": sum(b[0] < a[0] for a, b in zip(rows, rows[1:])),
        "adjacent_changes_at_least_45_in_source_order": sum(abs(b[1]-a[1]) >= 45 for a, b in zip(rows, rows[1:])),
        "days_with_readings": len(days),
    }
    return days, info


def compare_day(left, right, tolerance):
    candidates = edges_within(left, right, tolerance)
    if all(t < v and u < w for (t, u), (v, w) in zip(candidates, candidates[1:])):
        pairs, ways = candidates, 1
    else:
        pairs, ways = nearest_assignment(candidates)
    if not pairs:
        return (0, 0, 0, 0, 0, 0)
    t, u = np.asarray(pairs, dtype=np.int64).T
    a, b = np.array([left[i] for i in t]), np.array([right[j] for j in u])
    cost = abs(a[:, None] - b)
    lag = abs(t[:, None] - u)
    observed = int(abs(a - b).sum())
    limited = fixed_cost(cost, lag, 900)["cost_sum"]
    unlimited = int(abs(np.sort(a) - np.sort(b)).sum())
    assert 0 <= unlimited <= limited <= observed
    return (len(pairs), int(abs(t-u).sum()), int(ways > 1), observed, limited, unlimited)


def digest(rows):
    # The ordering is participant, then native date. The digest contains no time labels.
    return sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()


def rounded(value):
    return round(float(value), 8)


def group_summary(people, include_loo=False):
    groups = []
    counts = []
    for rows in people:
        n = sum(r[0] for r in rows)
        counts.append({"days": len(rows), "pairs": n, "days_with_timing_ties": sum(r[2] for r in rows)})
        if rows:
            groups.append([mean(Fraction(r[k], r[0]) for r in rows) for k in (3, 4, 5)])
    if not groups:
        return {"participants": 0, "days": 0, "pairs": 0, "coverage_by_source_file": counts}
    avgs = list(map(mean, zip(*groups)))
    out = {"participants": len(groups), "days": sum(c["days"] for c in counts),
           "pairs": sum(c["pairs"] for c in counts),
           "days_with_timing_ties": sum(c["days_with_timing_ties"] for c in counts),
           "coverage_by_source_file": counts,
           "mean_mg_dl": dict(zip(FIELDS, map(rounded, avgs))),
           "fraction_remaining": {FIELDS[i]: rounded(avgs[i]/avgs[0]) for i in (1,2)}}
    if include_loo and len(groups) > 1:
        ranges = {}
        for k in (1,2):
            ratios = [(avgs[k]*len(groups)-g[k])/(avgs[0]*len(groups)-g[0]) for g in groups]
            ranges[FIELDS[k]] = [rounded(min(ratios)), rounded(max(ratios))]
        out["leave_one_participant_out_fraction_range"] = ranges
    return out


def analyze(directory):
    by_tolerance = {tol: [] for tol in TOLERANCES}
    coverage = []
    for entry in MANIFEST["files"]:
        arms = full_arms(read_checked(directory, entry))
        (left, left_info), (right, right_info) = map(collect_days, arms)
        dates = sorted(left.keys() | right.keys())
        coverage.append({"left": left_info, "right": right_info,
                         "days_either_arm": len(dates), "days_both_arms": len(left.keys() & right.keys())})
        for tol in TOLERANCES:
            by_tolerance[tol].append([compare_day(left.get(d, {}), right.get(d, {}), tol) for d in dates])
    results = {"source_commit": MANIFEST["commit"], "source_coverage": coverage,
               "all_day_cell_hashes": {str(t): digest(rows) for t, rows in by_tolerance.items()},
               "scenarios": {}}
    for tol, minimum in SCENARIOS:
        include = [[r for r in rows if r[0] >= minimum] for rows in by_tolerance[tol]]
        key = f"{tol}s_at_least_{minimum}_pairs"
        results["scenarios"][key] = group_summary(include, (tol, minimum) == SCENARIOS[0])
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(analyze(args.directory), indent=2)+"\n")
