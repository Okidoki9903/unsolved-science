"""Between-sensor disagreement in the documented bilateral Lausanne participants."""

import argparse
from collections import Counter, defaultdict
import csv
from decimal import Decimal
from fractions import Fraction
from io import StringIO
import json
from pathlib import Path
from statistics import mean
import sys

import numpy as np

from source import SOURCE, BY_NAME, checked_file

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "tucker-bilateral"))
from analyze import compare_day, TOLERANCES, SCENARIOS, FIELDS, digest
from audit import edges_within, nearest_assignment


def read_sensor(directory, person, sensor, control=False):
    name = f"glucose_MSS{person}-{sensor}.csv"
    data = checked_file((directory / name).read_bytes(), BY_NAME[name])
    readings = defaultdict(set)
    clocks = []
    origins = set()
    missing = 0
    for row in csv.DictReader(StringIO(data.decode("utf-8-sig"))):
        day = Decimal(row["days"])
        hour = Decimal(row["hours"])
        assert day == int(day) and 0 <= hour < 24
        seconds = (24 * day + hour) * 3600
        t = round(seconds)
        # Remove serialization noise only. All three day-and-time fields agree.
        native = (seconds, Decimal(row["abs_time_days"]) * 86400, Decimal(row["abs_time_hours"]) * 3600)
        assert max(abs(s - t) for s in native) < Decimal("0.000001")
        weekday = Decimal(row["weekday"])
        assert weekday == int(weekday) and 0 <= weekday < 7
        origins.add((int(weekday) - int(day)) % 7)
        clocks.append(t)
        if control:
            continue
        raw = row["Historic Glucose (mmol/L)"]
        if not raw or not Decimal(raw).is_finite():
            missing += 1
            continue
        tenths = 10 * Decimal(raw)
        assert tenths == int(tenths)
        readings[t].add(int(tenths))
    assert len(origins) == 1
    recorded_days = {t // 86400 for t in clocks}
    days = defaultdict(dict)
    for t, values in readings.items():
        if len(values) == 1:
            day, second = divmod(t, 86400)
            days[day][second] = next(iter(values))
    summary = {
        "rows": len(clocks),
        "distinct_source_times": len(set(clocks)),
        "recording_days": len(recorded_days),
        "off_minute_clock_rows": sum(t % 60 != 0 for t in clocks),
        "backward_clock_steps": sum(u < t for t, u in zip(clocks, clocks[1:])),
    }
    if not control:
        summary.update(
            missing_glucose=missing,
            conflicting_times=sum(len(v) > 1 for v in readings.values()),
            extra_identical_readings=len(clocks) - missing - sum(map(len, readings.values())),
        )
    return days, origins, recorded_days, summary


def primary_mobility(left, right):
    edges = edges_within(left, right, 450)
    if all(t < v and u < w for (t, u), (v, w) in zip(edges, edges[1:])):
        pairs = edges
    else:
        pairs, _ = nearest_assignment(edges)
    t, u = np.array(pairs, dtype=np.int64).T
    # With ordered clocks, an index can move iff it is in a feasible adjacent swap.
    adjacent = (abs(t[1:] - u[:-1]) <= 900) & (abs(t[:-1] - u[1:]) <= 900)
    return int((np.r_[False, adjacent] | np.r_[adjacent, False]).sum())


def rounded(value):
    return round(float(value), 8)


def summarize(groups, threshold, primary):
    included = [[r for r in rows if r[0] >= threshold] for rows in groups]
    counts = [{"days": len(rows), "pairs": sum(r[0] for r in rows)} for rows in included]
    out = {
        "participants": sum(bool(rows) for rows in included),
        "days": sum(r["days"] for r in counts),
        "pairs": sum(r["pairs"] for r in counts),
        "coverage_in_source_id_order": counts,
    }
    by_person = [
        [mean(Fraction(row[k], row[0]) for row in rows) for k in (3, 4, 5)]
        for rows in included if rows
    ]
    if not by_person:
        return out
    costs = [mean(x) for x in zip(*by_person)]
    out["mean_mmol_l"] = {name: rounded(x / 10) for name, x in zip(FIELDS, costs)}
    out["mean_mg_dl"] = {name: rounded(18 * x / 10) for name, x in zip(FIELDS, costs)}
    out["fraction_remaining"] = {FIELDS[k]: rounded(costs[k] / costs[0]) for k in (1, 2)}
    out["days_with_timing_ties"] = sum(r[2] for rows in included for r in rows)
    if primary and len(by_person) > 1:
        out["leave_one_out_fraction_range"] = {}
        for k in (1, 2):
            n = len(by_person)
            ratios = [(n * costs[k] - p[k]) / (n * costs[0] - p[0]) for p in by_person]
            out["leave_one_out_fraction_range"][FIELDS[k]] = [rounded(min(ratios)), rounded(max(ratios))]
    return out


def analyze(directory):
    groups = {t: [] for t in TOLERANCES}
    coverage = []
    controls = []
    mobility = Counter()
    for person in SOURCE["bilateral_ids"] + SOURCE["clock_control_ids"]:
        control = person in SOURCE["clock_control_ids"]
        left, left_origin, left_days, left_stats = read_sensor(directory, person, 1, control)
        right, right_origin, right_days, right_stats = read_sensor(directory, person, 2, control)
        assert left_origin == right_origin, "the device day origins disagree"
        days = sorted(left_days | right_days)
        info = {
            "source_id": person, "sensor_1": left_stats, "sensor_2": right_stats,
            "same_weekday_origin": True, "days_either": len(days), "days_both": len(left_days & right_days),
        }
        if control:
            controls.append(info)
            continue
        coverage.append(info)
        for tolerance in TOLERANCES:
            rows = []
            for day in days:
                x, y = left[day], right[day]
                row = compare_day(x, y, tolerance)
                rows.append(row)
                if tolerance == 450 and row[0] >= 48:
                    movable = primary_mobility(x, y)
                    assert row[4] == row[3] or movable
                    mobility.update(
                        days=1, pairs=row[0], days_with_alternative=int(movable > 0),
                        pairs_with_alternative=movable, days_strictly_improved=int(row[4] < row[3]),
                    )
            groups[tolerance].append(rows)
    return {
        "source_commit": SOURCE["commit"],
        "conventional_mg_dl_per_mmol_l": 18,
        "bilateral_coverage": coverage,
        "extra_suffix_clock_controls": controls,
        "day_cell_hashes": {str(t): digest(rows) for t, rows in groups.items()},
        "scenarios": {
            f"{t}s_minimum_{m}": summarize(groups[t], m, (t, m) == SCENARIOS[0]) for t, m in SCENARIOS
        },
        "primary_15_minute_mobility": dict(mobility),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    print(json.dumps(analyze(parser.parse_args().directory), indent=2))
