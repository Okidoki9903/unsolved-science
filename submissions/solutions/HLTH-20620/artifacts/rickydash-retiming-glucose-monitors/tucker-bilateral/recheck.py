"""Verify every day using separate daily buffers, a suffix DP and a dense assignment."""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linear_sum_assignment

from decode import full_arms, stored_daily_arms
from fetch import MANIFEST, read_checked

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "damiano-2013"))
from verify import independent_costs, time_dp

TOLERANCES = (120, 300, 450)


def day_lookup(rows):
    # All 26 archived arms must have distinct meter timestamps.
    assert len({t for t, _ in rows}) == len(rows)
    days = defaultdict(dict)
    for t, glucose in rows:
        days[t // 86400][t % 86400] = glucose
    return days


def checked_cell(x, y, tol):
    paths = time_dp(x, y, tol, exhaustive=True)
    path = next(paths)
    tied = int(next(paths, None) is not None)
    if not path:
        assert not tied
        return (0, 0, 0, 0, 0, 0)
    t, u = zip(*path)
    a = [x[s] for s in t]
    b = [y[s] for s in u]
    observed, unlimited = independent_costs(a, b, assignment=False)
    cost = abs(np.subtract.outer(a, b))
    lag = abs(np.subtract.outer(t, u))
    rows, cols = linear_sum_assignment(np.where(lag <= 900, cost, np.inf))
    assert len(rows) == len(a) and np.all(lag[rows, cols] <= 900)
    limited = int(cost[rows, cols].sum())
    return (len(path), sum(abs(s-v) for s,v in path), tied, observed, limited, unlimited)


def check_group(cells, minimum, target):
    expected_counts = []
    sums = []
    for rows in cells:
        active = [r for r in rows if r[0] >= minimum]
        expected_counts.append(dict(days=len(active), pairs=sum(r[0] for r in active),
                                    days_with_timing_ties=sum(r[2] for r in active)))
        if active:
            sums.append([sum(Fraction(r[k], r[0]*len(active)) for r in active) for k in range(3, 6)])
    assert expected_counts == target["coverage_by_source_file"]
    assert len(sums) == target["participants"]
    assert sum(c["days"] for c in expected_counts) == target["days"]
    assert sum(c["pairs"] for c in expected_counts) == target["pairs"]
    if not sums:
        return
    totals = list(map(sum, zip(*sums)))
    keys = ("observed", "at_15_minutes", "unrestricted")
    rounded = lambda q: round(float(q), 8)
    for k,name in enumerate(keys):
        assert rounded(totals[k] / len(sums)) == target["mean_mg_dl"][name]
        if k:
            assert rounded(totals[k] / totals[0]) == target["fraction_remaining"][name]
            if "leave_one_participant_out_fraction_range" in target:
                ratios = [(totals[k]-row[k])/(totals[0]-row[0]) for row in sums]
                assert [rounded(min(ratios)), rounded(max(ratios))] == target["leave_one_participant_out_fraction_range"][name]


def verify_all(directory, result):
    cells = {t: [] for t in TOLERANCES}
    reading_count = 0
    for i,entry in enumerate(MANIFEST["files"]):
        data = read_checked(directory, entry)
        primary = full_arms(data)
        daily = stored_daily_arms(data)
        assert all(sorted(a) == sorted(b) for a,b in zip(primary, daily))
        by_arm = list(map(day_lookup, daily))
        for arm, rows, ordered, days in zip(("left","right"), daily, primary, by_arm):
            coverage = result["source_coverage"][i][arm]
            assert len(rows) == coverage["readings"] == coverage["distinct_timestamps"]
            assert coverage["conflicting_times"] == coverage["extra_equal_rows"] == 0
            assert coverage["outside_author_range"] == sum(not 65 < g < 250 for _, g in rows)
            assert coverage["subminute_times"] == sum(t % 60 != 0 for t,_ in rows)
            assert len(days) == coverage["days_with_readings"]
            assert coverage["backward_steps_in_source_order"] == sum(b[0] < a[0] for a,b in zip(ordered, ordered[1:]))
            assert coverage["adjacent_changes_at_least_45_in_source_order"] == sum(abs(b[1]-a[1]) >= 45 for a,b in zip(ordered, ordered[1:]))
            reading_count += len(rows)
        left, right = by_arm
        dates = sorted(set(left) | set(right))
        assert len(dates) == result["source_coverage"][i]["days_either_arm"]
        assert len(set(left) & set(right)) == result["source_coverage"][i]["days_both_arms"]
        for tol in TOLERANCES:
            cells[tol].append([checked_cell(left[d], right[d], tol) for d in dates])
    for tol, group in cells.items():
        raw = json.dumps(group, separators=(",", ":")).encode()
        assert sha256(raw).hexdigest() == result["all_day_cell_hashes"][str(tol)]
    for name, target in result["scenarios"].items():
        tol, minimum = name.removesuffix("_pairs").split("s_at_least_")
        check_group(cells[int(tol)], int(minimum), target)
    return {"source_blobs_checked": len(MANIFEST["files"]), "matched_general_and_daily_source_rows": reading_count,
            "participant_day_tolerance_cells_checked": sum(len(rows) for group in cells.values() for rows in group),
            "nonempty_dense_assignment_checks": sum(r[0]>0 for group in cells.values() for rows in group for r in rows),
            "equal_weight_scenarios_checked": len(result["scenarios"]),
            "all_day_hashes_agree": True, "all_published_endpoint_and_leave_one_out_values_agree": True}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_all(args.directory, json.loads(args.result.read_text())), indent=2))
