#!/usr/bin/env python3
"""Exact sensitivity of tetrapod density reversals to shared census years."""

import argparse
from collections import Counter, defaultdict
import csv
from decimal import Decimal, InvalidOperation
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path
import re
import tempfile
from urllib.request import urlretrieve

COMMIT = "cfa9c059009ca5433d863b1a74d67bd1db1c047d"
URL = f"https://raw.githubusercontent.com/andrewzamp/TetraDENSITY/{COMMIT}/data/TetraDENSITY_v2.6_Database.csv"
HASH = "2edc5921d91a71d836a116bc26a043635c35b4e03a53391c65d0a30940ec02aa"
FIELD_NAMES = (
    "Class", "Ref_N", "Species_COL", "Species_rep", "Subspecies_rep", "Country",
    "Site", "X", "Y", "Method", "Method2", "Density_unit",
)
DETAILS = ("Sampling_area", "Sampling_area_unit", "Season", "Notes_method")
MISSING = {"", "NA", "N/A", "NaN", "nan", "NULL", "null", "<NA>", "#N/A", "None"}
METRICS = ("adjacent_net", "disjoint_net", "net_contrast", "raw_reversal_contrast")
DENOMINATORS = (2, 1, 2, 2)


def number(text):
    try:
        value = Decimal(text)
        return value if value.is_finite() else None
    except InvalidOperation:
        return None


def source_rows(path):
    with path.open("rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == HASH
    rows = []
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream)
        for row in reader:
            rows.append({field: value if value not in MISSING else None for field, value in row.items()})
    assert len(rows) == 54338
    return rows


def groups(rows, detailed):
    result = defaultdict(lambda: defaultdict(set))
    for row in rows:
        if row["Native"] != "TRUE" or not re.fullmatch(r"[0-9]{4}", row["Year"] or ""):
            continue
        if any(not row[key] for key in ("Species_COL", "Ref_N", "Site", "X", "Y", "Method", "Density_unit")):
            continue
        row = row.copy()
        for key in ("X", "Y", "Sampling_area"):
            if row[key] is not None:
                parsed = number(row[key])
                if parsed is not None:
                    row[key] = parsed
        if not isinstance(row["X"], Decimal) or not isinstance(row["Y"], Decimal):
            continue
        density = number(row["Density"] or "")
        if density is None or density <= 0:
            continue
        key = tuple(row[k] for k in FIELD_NAMES + (DETAILS if detailed else ()))
        result[key][int(row["Year"])].add(density)
    return result


def consecutive_blocks(choices, single):
    run = []
    for year, values in sorted(choices.items()):
        if single and len(values) != 1:
            continue
        if run and run[-1][0] + 1 != year:
            if len(run) >= 4:
                yield [tuple(sorted(densities)) for _, densities in run]
            run = []
        run.append((year, values))
    if len(run) >= 4:
        yield [tuple(sorted(densities)) for _, densities in run]


def direction(start, end):
    return (end > start) - (end < start)


def contributions(a, b, c):
    first, second, outer = -a*b, -b*c, -a*c
    adjacent = first + second
    return (
        adjacent, outer, adjacent - 2*outer,
        (first == 1) + (second == 1) - 2*(outer == 1),
    )


def extreme_paths(run):
    zeros = (0,) * (2 * len(METRICS))
    possible = {(x, 0, 0): zeros for x in run[0]}
    for i, allowed in enumerate(run[1:], 1):
        following = {}
        for (last, a, b), scores in possible.items():
            for current in allowed:
                c = direction(last, current)
                if i >= 3:
                    increments = contributions(a, b, c)
                    changes = increments + tuple(-x for x in increments)
                    update = tuple(x+y for x, y in zip(scores, changes, strict=True))
                else:
                    update = scores
                key = (current, b, c)
                old = following.get(key)
                following[key] = update if old is None else tuple(map(min, old, update))
        possible = following
    best = tuple(map(min, zip(*possible.values(), strict=True)))
    width = len(METRICS)
    return [(best[j], -best[j+width]) for j in range(width)]


def brute_paths(run):
    scores = []
    for sequence in product(*run):
        differences = [direction(x, y) for x, y in zip(sequence[:-1], sequence[1:], strict=True)]
        by_quartet = [
            contributions(*differences[i:i+3]) for i in range(len(differences)-2)
        ]
        scores.append(tuple(map(sum, zip(*by_quartet, strict=True))))
    return [(min(column), max(column)) for column in zip(*scores, strict=True)]


def encode(x):
    return {"fraction": str(x), "decimal": float(x)}


def calculate(rows):
    outcome = {"source_commit": COMMIT, "sha256": HASH, "raw_rows": len(rows), "cases": {}}
    for detailed in (True, False):
        by_key = groups(rows, detailed)
        extent = "protocol_matched" if detailed else "basic_match"
        for single in (True, False):
            dataset = {}
            references = defaultdict(lambda: [0] + [[0, 0] for _ in METRICS])
            by_class = Counter()
            runs = series = brute_runs = 0
            max_candidates = 1
            for key, values in by_key.items():
                eligible = list(consecutive_blocks(values, single))
                if not eligible:
                    continue
                series += 1
                taxon_class, paper = key[0:2]
                summary = references[paper]
                for run in eligible:
                    runs += 1
                    n = len(run)-3
                    by_class[taxon_class] += n
                    summary[0] += n
                    extremes = extreme_paths(run)
                    # Reversal swaps and negates the growth signs and keeps all scores.
                    assert extremes == extreme_paths(run[::-1])
                    if prod(map(len, run)) <= 4096:
                        assert extremes == brute_paths(run)
                        brute_runs += 1
                    max_candidates = max(max_candidates, max(map(len, run)))
                    for i, (low, high) in enumerate(extremes, 1):
                        summary[i][0] += low
                        summary[i][1] += high

            count = len(references)
            total = sum(summary[0] for summary in references.values())
            for i, (name, scale) in enumerate(zip(METRICS, DENOMINATORS, strict=True), 1):
                per_ref = [
                    [Fraction(summary[i][j], scale * summary[0]) for j in range(2)]
                    for summary in references.values()
                ]
                summed = list(map(sum, zip(*per_ref, strict=True)))
                low_trim = min((summed[0] - result[0]) / (count-1) for result in per_ref)
                high_trim = max((summed[1] - result[1]) / (count-1) for result in per_ref)
                dataset[name] = {
                    "equal_reference_bounds": [encode(s / count) for s in summed],
                    "pooled_quartet_bounds": [
                        encode(Fraction(sum(s[i][j] for s in references.values()), scale*total))
                        for j in range(2)
                    ],
                    "equal_reference_bounds_drop_any_one": [encode(low_trim), encode(high_trim)],
                    "references_forced_positive": sum(x[0] > 0 for x in per_ref),
                    "references_forced_negative": sum(x[1] < 0 for x in per_ref),
                }
            outcome["cases"][extent + ("_single_values" if single else "_all_choices")] = {
                "quartets": total, "quartets_by_class": dict(sorted(by_class.items())),
                "protocol_series": series, "references": count, "consecutive_runs": runs,
                "runs_verified_by_brute_force": brute_runs, "largest_candidate_count": max_candidates,
                "metrics": dataset,
            }
    return outcome


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path)
    parser.add_argument("--write-results", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        path = args.csv or Path(folder) / "density.csv"
        if not args.csv:
            urlretrieve(URL, path)
        result = calculate(source_rows(path))
    serialized = json.dumps(result, indent=2) + "\n"
    if args.write_results:
        args.write_results.write_text(serialized)
    else:
        assert serialized == Path(__file__).with_name("results.json").read_text()
        print("PASS: exact chronological and reverse dynamic programs and small-run brute force")


if __name__ == "__main__":
    main()
