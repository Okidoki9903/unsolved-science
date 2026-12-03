"""Recalculate the Lausanne endpoints from the deposited Zenodo ZIP."""

import argparse
from collections import Counter
from csv import DictReader
from fractions import Fraction
from hashlib import md5, sha256
from io import TextIOWrapper
import json
from pathlib import Path
import sys
from zipfile import ZipFile

import numpy as np
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tucker-bilateral"))
from recheck import checked_cell, time_dp


def decode(zipped, raw, entry, include_glucose):
    """Start with absolute fractional days, independently of the main decoder."""
    names = [name for name in zipped.namelist() if name.endswith("/" + entry["repo_path"])]
    assert len(names) == 1
    released = zipped.read(names[0])
    assert released == (raw / entry["filename"]).read_bytes()
    assert sha256(released).hexdigest() == entry["sha256"]
    by_day = {}
    origin = set()
    previous = None
    with zipped.open(names[0]) as member:
        for row in DictReader(TextIOWrapper(member, encoding="utf-8-sig")):
            exact = Fraction(row["abs_time_days"]) * 86400
            second = round(exact)
            assert abs(exact - second) < Fraction(1, 10**6)
            assert abs(Fraction(row["abs_time_hours"]) * 3600 - second) < Fraction(1, 10**6)
            day, clock = divmod(second, 86400)
            assert day == Fraction(row["days"])
            assert abs(Fraction(row["hours"]) * 3600 - clock) < Fraction(1, 10**6)
            assert clock % 60 == 0 and (previous is None or second > previous)
            weekday = Fraction(row["weekday"])
            assert weekday.denominator == 1 and 0 <= weekday < 7
            origin.add((int(weekday) - day) % 7)
            previous = second
            readings = by_day.setdefault(day, {})
            assert clock not in readings
            if include_glucose:
                value = Fraction(row["Historic Glucose (mmol/L)"]) * 10
                assert value.denominator == 1
                readings[clock] = int(value)
            else:
                readings[clock] = None
    assert len(origin) == 1
    return by_day, origin.pop()


def check_summary(groups, minimum, expected):
    eligible = [[cell for cell in group if cell[0] >= minimum] for group in groups]
    counts = [dict(days=len(group), pairs=sum(cell[0] for cell in group)) for group in eligible]
    assert counts == expected["coverage_in_source_id_order"]
    assert sum(count["days"] for count in counts) == expected["days"]
    assert sum(count["pairs"] for count in counts) == expected["pairs"]
    weights = []
    for group in eligible:
        if group:
            weights.append([
                sum(Fraction(row[k], row[0] * len(group)) for row in group) for k in (3, 4, 5)
            ])
    assert len(weights) == expected["participants"]
    if not weights:
        assert "mean_mmol_l" not in expected and "fraction_remaining" not in expected
        return
    assert sum(row[2] for group in eligible for row in group) == expected["days_with_timing_ties"]
    def rounded(value):
        return round(float(value), 8)
    total = [sum(column) for column in zip(*weights)]
    for k, key in enumerate(("observed", "at_15_minutes", "unrestricted")):
        scaled = total[k] / (10 * len(weights))
        assert rounded(scaled) == expected["mean_mmol_l"][key]
        assert rounded(scaled * 18) == expected["mean_mg_dl"][key]
        if k:
            assert rounded(total[k] / total[0]) == expected["fraction_remaining"][key]
            if "leave_one_out_fraction_range" in expected:
                ratios = [(total[k] - p[k]) / (total[0] - p[0]) for p in weights]
                assert list(map(rounded, (min(ratios), max(ratios)))) == expected["leave_one_out_fraction_range"][key]


def verify(raw, archive, result):
    source = json.loads(Path(__file__).with_name("source.json").read_text())
    archive_bytes = archive.read_bytes()
    assert sha256(archive_bytes).hexdigest() == source["zip_sha256"]
    assert md5(archive_bytes).hexdigest() == source["zenodo_md5"]
    assert result["source_commit"] == source["commit"]
    manifest = {entry["filename"]: entry for entry in source["files"]}
    tolerances = (120, 300, 450)
    all_cells = {t: [] for t in tolerances}
    mobility = dict(days=0, pairs=0, days_with_alternative=0, pairs_with_alternative=0, days_strictly_improved=0)
    pair_distances = Counter()
    tested = set()
    bilateral_readings = control_times = 0
    with ZipFile(archive) as zipped:
        for control, ids, key in (
            (False, source["bilateral_ids"], "bilateral_coverage"),
            (True, source["clock_control_ids"], "extra_suffix_clock_controls"),
        ):
            for person, coverage in zip(ids, result[key], strict=True):
                assert person == coverage["source_id"]
                sensors = []
                origins = set()
                for sensor in (1, 2):
                    filename = f"glucose_MSS{person}-{sensor}.csv"
                    daily, origin = decode(zipped, raw, manifest[filename], not control)
                    tested.add(filename)
                    origins.add(origin)
                    sensors.append(daily)
                    count = sum(map(len, daily.values()))
                    numbers = coverage[f"sensor_{sensor}"]
                    assert count == numbers["rows"] == numbers["distinct_source_times"]
                    assert len(daily) == numbers["recording_days"]
                    assert numbers["off_minute_clock_rows"] == numbers["backward_clock_steps"] == 0
                    if control:
                        control_times += count
                    else:
                        bilateral_readings += count
                        assert numbers["missing_glucose"] == numbers["conflicting_times"] == numbers["extra_identical_readings"] == 0
                assert len(origins) == 1 and coverage["same_weekday_origin"]
                left, right = sensors
                days = sorted(left.keys() | right.keys())
                overlap = left.keys() & right.keys()
                assert len(days) == coverage["days_either"] and len(overlap) == coverage["days_both"]
                if control:
                    assert not overlap
                    continue
                for tol in tolerances:
                    cells = []
                    for day in days:
                        x, y = left.get(day, {}), right.get(day, {})
                        cell = checked_cell(x, y, tol)
                        cells.append(cell)
                        if tol != 450 or cell[0] < 48:
                            continue
                        pairs = next(time_dp(x, y, tol, exhaustive=True))
                        t, u = np.array(pairs, dtype=int).T
                        pair_distances.update(int(value // 60) for value in abs(t - u))
                        # A vertex can change partner iff a nontrivial directed
                        # cycle contains it in the original-matching coordinates.
                        feasible = abs(np.subtract.outer(t, u)) <= 900
                        _, lab = connected_components(feasible, directed=True, connection="strong")
                        movable = int((np.bincount(lab)[lab] > 1).sum())
                        mobility["days"] += 1
                        mobility["pairs"] += cell[0]
                        mobility["days_with_alternative"] += int(movable > 0)
                        mobility["pairs_with_alternative"] += movable
                        mobility["days_strictly_improved"] += int(cell[4] < cell[3])
                    all_cells[tol].append(cells)
    assert tested == set(manifest) and mobility == result["primary_15_minute_mobility"]
    for tol, groups in all_cells.items():
        obj = json.dumps(groups, separators=(",", ":")).encode()
        assert sha256(obj).hexdigest() == result["day_cell_hashes"][str(tol)]
    for name, target in result["scenarios"].items():
        tolerance, minimum = map(int, name.split("s_minimum_"))
        check_summary(all_cells[tolerance], minimum, target)
    every_cell = [row for groups in all_cells.values() for group in groups for row in group]
    return {
        "identical_github_and_zenodo_files": len(tested),
        "bilateral_original_glucose_readings": bilateral_readings,
        "extra_suffix_source_clock_rows": control_times,
        "participant_day_tolerance_cells_verified": len(every_cell),
        "nonempty_dense_assignments_checked": sum(row[0] > 0 for row in every_cell),
        "verified_scenarios_including_empty_support": len(result["scenarios"]),
        "all_daily_digests_and_endpoints_agree": True,
        "primary_graph_mobility_verified": mobility,
        "primary_abs_clock_difference_minutes_and_pairs": dict(sorted(pair_distances.items())),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.directory, args.archive, json.loads(args.result.read_text())), indent=2))
