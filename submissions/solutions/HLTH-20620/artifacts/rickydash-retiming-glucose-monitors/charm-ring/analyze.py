"""Retiming bounds on the common published CHARM and CGM observations."""

import argparse
from collections import Counter
from datetime import time
from decimal import Decimal
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from openpyxl import load_workbook
from openpyxl.utils import column_index_from_string

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fixed_window import fixed_cost


SOURCE_SHA256 = "c3fb19aed296d3515055f18efe2aff54d2d3f3eb7fa0a0636bb248e5bb9f55e0"
SCALE = 100_000  # integer units per mg/dL
RADII = (0, 5, 10, 15, 30, 60)
PANELS = (
    ("Fig. 5", "Fig. 5a i", "T1D", "A B D"),
    ("Fig. 5", "Fig. 5a ii", "T1D", "H I K"),
    ("Fig. 5", "Fig. 5b", "T1D", "O P R"),
    ("Fig. 5", "Fig. 5c", "T1D", "Z AA AC"),
    ("Fig. 6", "Fig. 6a i", "healthy", "A B D"),
    ("Fig. 6", "Fig. 6 a ii", "healthy", "L M O"),
    ("Fig. 6", "Fig. 6 a iii", "healthy", "W X Z"),
)
HEADERS = ["Time (Hr)", "Sweat Glucose (mg/dL)", "CGM Glucose (mg/dL)"]
FLAGGED = ("Fig. 5b", 16)  # workbook CGM cell R16


def load_panels(path):
    with path.open("rb") as source:
        assert hashlib.file_digest(source, "sha256").hexdigest() == SOURCE_SHA256
    book = load_workbook(path, read_only=True, data_only=True)
    panels = {}
    for sheet_name, panel, person, columns in PANELS:
        sheet = book[sheet_name]
        indices = [column_index_from_string(c) - 1 for c in columns.split()]
        rows = iter(sheet.rows)
        assert next(rows)[indices[0]].value == panel
        headers = next(rows)
        assert [headers[i].value for i in indices] == HEADERS
        paired, missing = [], 0
        for source_row, row in enumerate(rows, 3):
            clock, ring, cgm = [row[i].value for i in indices]
            if clock is None:
                assert ring is None and cgm is None
                continue
            assert isinstance(clock, time) and clock.second == clock.microsecond == 0
            assert isinstance(ring, (int, float))
            if cgm is None:
                missing += 1
                continue
            assert isinstance(cgm, (int, float))
            values = [Decimal(str(v)) * SCALE for v in (ring, cgm)]
            assert all(v == int(v) for v in values)
            paired.append((source_row, clock.hour * 60 + clock.minute, *map(int, values)))
        assert all(a[1] < b[1] for a, b in zip(paired, paired[1:]))
        panels[panel] = (person, missing, paired)
    book.close()
    return panels


def unrestricted(ring, cgm):
    return int(np.abs(np.sort(ring) - np.sort(cgm)).sum())


def analyze_panel(person, missing, rows):
    _, clock, ring, cgm = np.asarray(rows, dtype=np.int64).T
    lag = np.abs(clock[:, None] - clock)
    cost = np.abs(ring[:, None] - cgm)
    unbounded = unrestricted(ring, cgm)
    certified = {r: fixed_cost(cost, lag, r) for r in RADII}
    # The allowable graph changes only at these observed separations.
    gaps = np.unique(lag)
    left, right = 0, len(gaps) - 1
    while left < right:
        mid = (left + right) // 2
        if fixed_cost(cost, lag, gaps[mid])["cost_sum"] == unbounded:
            right = mid
        else:
            left = mid + 1
    assert fixed_cost(cost, lag, gaps[left])["cost_sum"] == unbounded
    assert left == 0 or fixed_cost(cost, lag, gaps[left - 1])["cost_sum"] > unbounded
    return {
        "participant": person,
        "pairs": len(rows),
        "ring_only_rows": missing,
        "first_and_last_minute_of_day": [int(clock[0]), int(clock[-1])],
        "successive_gaps_minutes": dict(sorted(Counter(map(int, np.diff(clock))).items())),
        "bounded_sum_units": {str(r): int(certified[r]["cost_sum"]) for r in RADII},
        "allowed_edges": {str(r): int(certified[r]["allowed_edges"]) for r in RADII},
        "rows_with_an_alternative_at_15_min": int(((lag <= 15).sum(axis=1) > 1).sum()),
        "unrestricted_sum_units": unbounded,
        "least_radius_for_unrestricted_minutes": int(gaps[left]),
    }


def raw_means(panel_results):
    by_person = {}
    for panel in panel_results.values():
        sums = dict(panel["bounded_sum_units"], unrestricted=panel["unrestricted_sum_units"])
        means = {k: Fraction(v, SCALE * panel["pairs"]) for k, v in sums.items()}
        by_person.setdefault(panel["participant"], []).append(means)
    def mean_dicts(items):
        return {k: sum(row[k] for row in items) / len(items) for k in items[0]}
    averages = {person: mean_dicts(panels) for person, panels in by_person.items()}
    averages["equal_participant"] = mean_dicts(list(averages.values()))
    return averages


def display(value):
    return round(float(value), 9)


def summary(panel_results):
    rows = {}
    for person, means in raw_means(panel_results).items():
        rows[person] = {
            "mean_absolute_difference_mg_dl": {k: display(v) for k, v in means.items()},
            "fraction_of_synchronous": {k: display(v / means["0"]) for k, v in means.items()},
        }
    return rows


def correction_range(panels, panel_results):
    # For this panel, 15 minutes permits only identical-time matches.
    name, flagged_row = FLAGGED
    result = panel_results[name]
    assert result["allowed_edges"]["15"] == result["pairs"]
    person, _, rows = panels[name]
    row_ids, _, ring, cgm = np.asarray(rows, dtype=np.int64).T
    idx = int(np.flatnonzero(row_ids == flagged_row).item())
    assert cgm[idx] == 6 * SCALE
    low, high = 40 * SCALE, 400 * SCALE
    knots = {low, high} | {int(x) for x in [*ring, *np.delete(cgm, idx)] if low <= x <= high}
    averages = raw_means(panel_results)
    overall = averages["equal_participant"]
    sessions = sum(v["participant"] == person for v in panel_results.values())
    unit_weight = Fraction(1, (len(averages) - 1) * sessions * len(rows) * SCALE)
    baseline = result["bounded_sum_units"]["0"]
    candidates = {"15": [], "unrestricted": []}
    for x in sorted(knots):
        alternative = cgm.copy()
        alternative[idx] = x
        sync_delta = (int(np.abs(ring - alternative).sum()) - baseline) * unit_weight
        any_delta = (unrestricted(ring, alternative) - result["unrestricted_sum_units"]) * unit_weight
        denominator = overall["0"] + sync_delta
        candidates["15"].append(((overall["15"] + sync_delta) / denominator, x))
        candidates["unrestricted"].append(((overall["unrestricted"] + any_delta) / denominator, x))
    return {
        "replacement_band_mg_dl": [40, 400],
        "breakpoints_checked": len(knots),
        "fraction_ranges": {k: [display(min(v)[0]), display(max(v)[0])] for k, v in candidates.items()},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbook", type=Path)
    args = parser.parse_args()
    panels = load_panels(args.workbook)
    primary = {name: analyze_panel(*data) for name, data in panels.items()}
    name, flagged_row = FLAGGED
    person, missing, rows = panels[name]
    kept = [r for r in rows if r[0] != flagged_row]
    assert len(kept) == len(rows) - 1
    omitted = dict(primary)
    omitted[name] = analyze_panel(person, missing, kept)
    report = {
        "source_sha256": SOURCE_SHA256,
        "glucose_integer_units_per_mg_dl": SCALE,
        "clock": "published whole minutes of day (Excel h:mm), within each panel",
        "paired_rows": sum(p["pairs"] for p in primary.values()),
        "ring_only_rows": sum(p["ring_only_rows"] for p in primary.values()),
        "panels": primary,
        "summary": summary(primary),
        "omit_Fig5_R16": {"recomputed_panel": omitted[name], "summary": summary(omitted)},
        "vary_Fig5_R16": correction_range(panels, primary),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
