"""Independent XML extraction, empirical-CDF and assignment-solver verification."""

import argparse
import hashlib
import json
import posixpath
import re
from collections import Counter, defaultdict
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

import numpy as np
from scipy.optimize import linear_sum_assignment


SCALE = 100_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def column(letters):
    index = 0
    for char in letters:
        index = 26 * index + ord(char) - ord("A") + 1
    return index


def xml_sheets(path):
    with ZipFile(path) as archive:
        strings = ["".join(z.itertext()) for z in ET.fromstring(archive.read("xl/sharedStrings.xml"))]
        book = ET.fromstring(archive.read("xl/workbook.xml"))
        relationships = {rel.get("Id"): rel.get("Target") for rel in
                         ET.fromstring(archive.read("xl/_rels/workbook.xml.rels"))}
        out = {}
        for desc in book.findall(".//{*}sheet"):
            name = desc.get("name")
            if name not in {"Figure 5", "Figure 6"}:
                continue
            target = relationships[next(v for k, v in desc.attrib.items() if k.endswith("}id"))]
            root = ET.fromstring(archive.read(posixpath.join("xl", target)))
            data = defaultdict(dict)
            for cell in root.findall(".//{*}c"):
                value = cell.findtext("{*}v")
                if value is None:
                    continue
                letters, line = re.fullmatch(r"([A-Z]+)([0-9]+)", cell.get("r")).groups()
                data[column(letters)][int(line)] = strings[int(value)] if cell.get("t") == "s" else Decimal(value)
            out[name] = data
        return out


def read_series(sheet, start_columns):
    groups = {}
    prefix = 0
    max_rounding = Decimal(0)
    for col in start_columns:
        headers = [sheet[col + k][3] for k in range(4)]
        require(headers == ["Time", "Reference", "General NI-CGM", "Adaptive NI-CGM"], "Source headings")
        person = sheet[col][2]
        require(person not in groups, "Duplicate participant")
        rows = []
        for line in sorted(k for k in sheet[col] if k >= 4):
            vals = [sheet[col + offset].get(line) for offset in range(4)]
            if vals[2:] == [None, None]:
                require(not rows and vals[1] is not None, "Unexpected reference-only row")
                prefix += 1
                continue
            require(all(isinstance(v, Decimal) for v in vals), "Incomplete test row")
            ints = tuple(round(x * SCALE) for x in vals)
            max_rounding = max(max_rounding, *(abs(a - Decimal(b) / SCALE) for a, b in zip(vals, ints)))
            require(not rows or ints[0] > rows[-1][0], "Unexpected duplicate or out-of-order test time")
            rows.append(ints)
        groups[person] = rows
    require(max_rounding < Decimal("0.0000000001"), "Source precision changed")
    return groups, prefix, max_rounding


def assignment(ref, est):
    # Integrating the difference of the *counts* gives the minimum total cost.
    delta = Counter(ref)
    delta.subtract(est)
    balance = area = 0
    previous = min(delta)
    for x in sorted(delta):
        area += (x - previous) * abs(balance)
        balance += delta[x]
        previous = x
    matrix = np.abs(np.subtract.outer(np.asarray(ref, dtype=np.int64), np.asarray(est, dtype=np.int64)))
    a, b = linear_sum_assignment(matrix)
    require(balance == 0 and int(matrix[a, b].sum()) == area, "CDF and assignment solver disagree")
    return area


def subject_totals(data, col):
    same = sum(abs(r[1] - r[col]) for r in data)
    best = assignment([r[1] for r in data], [r[col] for r in data])
    by_day = defaultdict(list)
    for row in data:
        by_day[row[0] // 144_000_000].append(row)
    daily = sum(assignment([r[1] for r in d], [r[col] for r in d]) for d in by_day.values())
    return (len(data), same, best, daily), len(by_day)


def compare_number(obtained, reported):
    require(abs(float(obtained) - reported) <= 5.1e-10, f"Expected {obtained}, received {reported}")


def check_group(subjects, result):
    ns, observed, best, daily = zip(*subjects)
    require(sum(ns) == result["paired_rows"] and len(ns) == result["participants"], "Denominators")
    for vec, key in zip([observed, best, daily], ["observed", "minimum", "within_study_day"]):
        require(sum(vec) == result["sum_abs_in_units_of_1e_minus_5_mg_dl"][key], "Total loss")
    means = [[Fraction(x, n * SCALE) for x, n in zip(vec, ns)] for vec in (observed, best, daily)]
    for obj, values in ((result["equal_participant"], [sum(q) / len(ns) for q in means]),
                        (result["equal_observation"], [Fraction(sum(q), sum(ns) * SCALE) for q in (observed, best, daily)])):
        for val, key in zip(values, ("observed_mad_mg_dl", "minimum_mad_mg_dl", "within_study_day_minimum_mad_mg_dl")):
            compare_number(val, obj[key])
        compare_number(values[1] / values[0], obj["fraction_remaining"])
        compare_number(values[2] / values[0], obj["within_study_day_fraction_remaining"])
    ratios = [Fraction(b, o) for b, o in zip(best, observed) if o]
    dist = result["participant_fractions"]
    require((len(ratios), sum(q >= Fraction(1, 2) for q in ratios), sum(q >= Fraction(9, 10) for q in ratios)) ==
            (dist["nonzero_denominators"], dist["at_least_50_percent"], dist["at_least_90_percent"]), "Ratio counts")
    for q, target in zip(np.quantile([float(v) for v in ratios], [0, .25, .5, .75, 1]), dist["min_q1_median_q3_max"]):
        compare_number(q, target)
    if "participant_bootstrap_95_percentile_interval" in result["equal_participant"]:
        size = len(ns)
        rng = np.random.Generator(np.random.PCG64(20261202))
        draws = rng.integers(size, size=(20_000, size))
        counts = np.bincount((size * np.arange(20_000)[:, None] + draws).ravel(),
                             minlength=20_000 * size).reshape(-1, size)
        q = (counts @ np.asarray(means[1], float)) / (counts @ np.asarray(means[0], float))
        require(len(q) == result["equal_participant"]["valid_bootstrap_draws"], "Bootstrap denominators")
        for actual, expected in zip(np.quantile(q, [.025, .975]), result["equal_participant"]["participant_bootstrap_95_percentile_interval"]):
            compare_number(actual, expected)


def groups(values, result):
    for name, prefix in (("all", ""), ("healthy", "HP"), ("diabetes", "DP")):
        check_group([values[s] for s in sorted(values) if s.startswith(prefix)], result[name])


def check_scatter(sheet, name, col, first, subjects):
    actual = Counter(tuple(round(sheet[col + k][i] * SCALE) for k in range(3))
                     for i in sheet[col] if i >= first)
    series = Counter(r[1:] for rows in subjects.values() for r in rows)
    matches = sum((actual & series).values())
    require(sum(actual.values()) == sum(series.values()), "Scatter size")
    swaps = []
    if actual != series:
        for s, rows in subjects.items():
            original = Counter(r[1:] for r in rows)
            exchanged = Counter((r[1], r[3], r[2]) for r in rows)
            if series - original + exchanged == actual:
                swaps.append(s)
    return {"panel": name, "triples": sum(actual.values()), "multiset_matches_as_labeled": matches,
            "single_participant_swaps_reconciling_all_triples": swaps}


def panel_audit(sheets, first, repeat):
    fig5, fig6 = sheets["Figure 5"], sheets["Figure 6"]
    scatter = [check_scatter(fig5, name, column(col), 3, {s: v for s, v in first.items() if s.startswith(prefix)})
               for name, col, prefix in (("5c", "BW", "DP"), ("5d", "CA", "HP"))]
    scatter.append(check_scatter(fig6, "6g", column("ET"), 4, repeat))
    require([s["single_participant_swaps_reconciling_all_triples"] for s in scatter] == [["DP#3"], [], []], "Scatter audit")
    require(all(s["triples"] == s["multiset_matches_as_labeled"] for s in scatter[1:]), "Other scatter panels")
    # Figure 6a publishes separate errors in participant order, independently identifying the labels in use there.
    out_of_tolerance = [0, 0]
    maximum_after = Decimal(0)
    cells = 0
    for s, rows in first.items():
        j = next(j for j in range(1, 54) if fig6[j].get(2) == s)
        require([fig6[j + k][3] for k in (0, 1)] == ["Adaptive NI-CGM", "General NI-CGM"], "Error-panel labels")
        lines = sorted(i for i in fig6[j] if i >= 4)
        require(len(lines) == len(rows), "Error-panel length")
        for row, i in zip(rows, lines):
            ref = row[1]
            for k, label_col in enumerate((3, 2)):
                for scenario, model in enumerate((label_col, 5 - label_col if s == "DP#3" else label_col)):
                    percent = Decimal(100 * abs(ref - row[model])) / ref
                    diff = abs(percent - fig6[j + k][i])
                    out_of_tolerance[scenario] += int(diff > Decimal("0.00002"))
                    if scenario == 1:
                        maximum_after = max(maximum_after, diff)
                cells += 1
    require(out_of_tolerance[0] == 2 * len(first["DP#3"]) and out_of_tolerance[1] == 0, "Error-panel consistency")
    return {"scatter": scatter, "figure_6a_error_cells": cells, "tolerance_percentage_points": .00002,
            "cells_outside_tolerance_as_labeled": out_of_tolerance[0],
            "cells_outside_tolerance_after_DP3_exchange": out_of_tolerance[1],
            "max_difference_after_exchange_percentage_points": float(maximum_after)}


def verify(source, results):
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    require(digest == results["source_sha256"] == "74983a276866d59c88297fb2464b5b960355300641ea58fd17a3daafd43dd9c6", "Source digest")
    sheets = xml_sheets(source)
    exact = []
    tables = []
    day_checks = 0
    max_residual = Decimal(0)
    for r, starts in [(1, [*range(1, 34, 4), *range(38, 71, 4)]), (2, list(range(125, 146, 4)))]:
        data, prefix, rounding = read_series(sheets[f"Figure {r+4}"], starts)
        tables.append(data)
        max_residual = max(max_residual, rounding)
        out = results["rounds"][str(r)]
        raw = out["source_rows"]
        require(prefix == raw["reference_only_prefix_rows"] and len(data) == raw["participants"], "Source population")
        require(raw["duplicate_identical_extra_rows"] == 0 and raw["conflicting_time_rows_removed"] == 0, "Source times")
        nums = [len(v) for v in data.values()]
        times = [row[0] for v in data.values() for row in v]
        gaps = [b[0]-a[0] for rows in data.values() for a,b in zip(rows, rows[1:])]
        require(sum(nums) == raw["paired_rows"] and [min(nums), max(nums)] == raw["pairs_per_participant_range"], "Source counts")
        for values, key in [(times, "native_test_time_range_minutes"), (gaps, "adjacent_gap_range_minutes_including_overnight")]:
            require([min(values)/SCALE, max(values)/SCALE] == raw[key], "Time range")
        labels = {}
        for m, col in [("general", 2), ("adaptive", 3)]:
            current = {}
            days = 0
            for s, rows in data.items():
                current[s], n_days = subject_totals(rows, col)
                days += n_days
                exact.append([r, s, m, *current[s]])
            require(days == raw["participant_days"], "Study-day grouping")
            outside = sum(min(row[1], row[col]) < 40*SCALE or max(row[1], row[col]) > 400*SCALE
                          for rows in data.values() for row in rows)
            require(outside == raw["pairs_outside_40_to_400_mg_dl"][m], "Range counts")
            day_checks += days
            groups(current, out["models_as_labeled_in_time_series"][m])
            labels[m] = current
        if r == 1:
            for m, alt in out["post_hoc_label_sensitivity"].items():
                v = labels[m]
                other = labels["general" if m == "adaptive" else "adaptive"]
                groups({**v, "DP#3": other["DP#3"]}, alt["figure_5c_and_6a_labels"])
                check_group([v[s] for s in sorted(v) if s != "DP#3"], alt["omitting_DP3"])
    fingerprint = hashlib.sha256(json.dumps(sorted(exact), separators=(",", ":")).encode()).hexdigest()
    require(fingerprint == results["participant_costs_sha256"], "Exact individual totals differ")
    return {"source_sha256": digest, "participant_costs_sha256": fingerprint,
            "participant_round_model_CDF_and_assignment_matches": len(exact),
            "participant_day_model_CDF_and_assignment_matches": day_checks,
            "max_XML_test_cell_rounding_in_native_units": str(max_residual),
            "cross_panel_source_audit": panel_audit(sheets, *tables)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.source, json.loads(args.results.read_text())), indent=2))
