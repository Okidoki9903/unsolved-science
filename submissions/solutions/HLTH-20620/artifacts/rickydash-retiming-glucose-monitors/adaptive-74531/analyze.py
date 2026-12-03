"""Retiming bounds for the forward tests in Yao et al., Figures 5a/b and 6f."""

import argparse
import hashlib
import json
from collections import defaultdict
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path

import numpy as np
from openpyxl import load_workbook


SOURCE_SHA256 = "74983a276866d59c88297fb2464b5b960355300641ea58fd17a3daafd43dd9c6"
SCALE = 100_000
DAY = 1440 * SCALE
SEED = 20261202
HEADERS = ("Time", "Reference", "General NI-CGM", "Adaptive NI-CGM")
MODELS = {"adaptive": 3, "general": 2}


def units(value):
    scaled = Decimal(str(value)) * SCALE
    nearest = scaled.to_integral_value()
    if not scaled.is_finite() or abs(scaled - nearest) > Decimal("0.00001"):
        raise ValueError("Unexpected precision in the time-series source")
    return int(nearest)


def panel_columns(rows, label, expected):
    start = rows[0].index(label)
    stop = next((j for j in range(start + 1, len(rows[0])) if rows[0][j]), len(rows[0]))
    blocks = {}
    for j in range(start, stop):
        if rows[2][j] != "Time":
            continue
        subject = rows[1][j]
        if rows[2][j:j + 4] != HEADERS or subject in blocks:
            raise ValueError(f"Unexpected block at {label}, column {j + 1}")
        blocks[subject] = j
    if set(blocks) != set(expected):
        raise ValueError(f"Unexpected participant list in {label}")
    return blocks


def extract(rows, j):
    prefix = 0
    by_time = defaultdict(list)
    previous = None
    for row in rows[3:]:
        values = row[j:j + 4]
        if all(v is None for v in values):
            continue
        if values[0] is None or values[1] is None:
            raise ValueError("Unpaired source time or reference")
        t = units(values[0])
        if previous is not None and t < previous:
            raise ValueError("Times decrease within a published series")
        previous = t
        if values[2:] == (None, None) and not by_time:
            prefix += 1
            continue
        if any(v is None for v in values[2:]):
            raise ValueError("Unexpected missing model output inside test support")
        by_time[t].append(tuple(units(v) for v in values[1:]))

    kept = []
    identical = conflicting = 0
    for t, triples in by_time.items():
        if len(set(triples)) > 1:
            conflicting += len(triples)
            continue
        identical += len(triples) - 1
        kept.append((t, *triples[0]))
    if len(kept) < 2:
        raise ValueError("Insufficient test pairs")
    return kept, (prefix, identical, conflicting)


def read_round(workbook, round_number):
    figure = 5 if round_number == 1 else 6
    rows = list(workbook[f"Figure {figure}"].values)
    dp = [f"DP#{i}" for i in range(1, 10 if round_number == 1 else 4)]
    hp = [s.replace("DP", "HP") for s in dp]
    panels = [("Figure 5a", dp), ("Figure 5b", hp)] if round_number == 1 else [("Figure 6f", dp + hp)]
    observed = {}
    bookkeeping = []
    for label, subjects in panels:
        for subject, j in panel_columns(rows, label, subjects).items():
            observed[subject], info = extract(rows, j)
            bookkeeping.append(info)
    times = [r[0] for values in observed.values() for r in values]
    gaps = [b[0] - a[0] for values in observed.values() for a, b in zip(values, values[1:])]
    days = [len({row[0] // DAY for row in values}) for values in observed.values()]
    audit = {
        "participants": len(observed),
        "paired_rows": len(times),
        "pairs_per_participant_range": [min(map(len, observed.values())), max(map(len, observed.values()))],
        "participant_days": sum(days),
        "reference_only_prefix_rows": sum(item[0] for item in bookkeeping),
        "duplicate_identical_extra_rows": sum(item[1] for item in bookkeeping),
        "conflicting_time_rows_removed": sum(item[2] for item in bookkeeping),
        "native_test_time_range_minutes": [min(times) / SCALE, max(times) / SCALE],
        "adjacent_gap_range_minutes_including_overnight": [min(gaps) / SCALE, max(gaps) / SCALE],
        "pairs_outside_40_to_400_mg_dl": {
            model: sum(any(x < 40 * SCALE or x > 400 * SCALE for x in (row[1], row[j]))
                       for values in observed.values() for row in values)
            for model, j in MODELS.items()
        },
    }
    return observed, audit


def sorted_sum(pairs):
    ref = sorted(a for a, _ in pairs)
    est = sorted(b for _, b in pairs)
    return sum(abs(a - b) for a, b in zip(ref, est))


@dataclass(frozen=True)
class Costs:
    n: int
    observed: int
    best: int
    within_day: int


def costs(rows, column):
    pairs = [(row[1], row[column]) for row in rows]
    days = defaultdict(list)
    for row, pair in zip(rows, pairs):
        days[row[0] // DAY].append(pair)
    same = sum(abs(a - b) for a, b in pairs)
    best = sorted_sum(pairs)
    daily = sum(sorted_sum(v) for v in days.values())
    if not 0 <= best <= daily <= same:
        raise ArithmeticError("Retiming bounds out of order")
    return Costs(len(pairs), same, best, daily)


def number(value):
    return round(float(value), 9)


def estimates(means):
    original, best, day = means
    return {
        "observed_mad_mg_dl": number(original),
        "minimum_mad_mg_dl": number(best),
        "within_study_day_minimum_mad_mg_dl": number(day),
        "fraction_remaining": number(best / original) if original else None,
        "within_study_day_fraction_remaining": number(day / original) if original else None,
    }


def aggregate(sample, bootstrap=False):
    n = np.array([c.n for c in sample])
    sums = np.array([[c.observed, c.best, c.within_day] for c in sample], dtype=np.int64)
    subject_means = sums / n[:, None] / SCALE
    ratios = [c.best / c.observed for c in sample if c.observed]
    result = {
        "participants": len(sample),
        "paired_rows": int(n.sum()),
        "equal_participant": estimates(subject_means.mean(axis=0)),
        "equal_observation": estimates(sums.sum(axis=0) / n.sum() / SCALE),
        "sum_abs_in_units_of_1e_minus_5_mg_dl": {
            k: int(v) for k, v in zip(("observed", "minimum", "within_study_day"), sums.sum(axis=0))
        },
        "participant_fractions": {
            "nonzero_denominators": len(ratios),
            "min_q1_median_q3_max": [number(v) for v in np.quantile(ratios, [0, .25, .5, .75, 1])] if ratios else [],
            "at_least_50_percent": sum(2 * c.best >= c.observed for c in sample if c.observed),
            "at_least_90_percent": sum(10 * c.best >= 9 * c.observed for c in sample if c.observed),
        },
    }
    if bootstrap:
        rng = np.random.Generator(np.random.PCG64(SEED))
        draws = rng.integers(0, len(sample), size=(20_000, len(sample)))
        means = subject_means[draws, :2].mean(axis=1)
        valid = means[:, 0] > 0
        bounds = np.quantile(means[valid, 1] / means[valid, 0], [.025, .975]) if valid.any() else []
        result["equal_participant"]["participant_bootstrap_95_percentile_interval"] = [number(q) for q in bounds]
        result["equal_participant"]["valid_bootstrap_draws"] = int(valid.sum())
    return result


def summaries(values):
    return {
        group: aggregate([v for s, v in sorted(values.items()) if s.startswith(prefix)], bootstrap=(group == "all"))
        for group, prefix in (("all", ""), ("diabetes", "DP#"), ("healthy", "HP#"))
    }


def analyze(source):
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != SOURCE_SHA256:
        raise ValueError(f"Source checksum mismatch: {digest}")
    wb = load_workbook(source, read_only=True, data_only=True)
    result = {"source_sha256": digest, "bootstrap_seed": SEED, "rounds": {}}
    exact = []
    for r in (1, 2):
        observed, audit = read_round(wb, r)
        by_model = {m: {s: costs(v, j) for s, v in observed.items()} for m, j in MODELS.items()}
        summary = {"source_rows": audit, "models_as_labeled_in_time_series": {}}
        for m, v in by_model.items():
            summary["models_as_labeled_in_time_series"][m] = summaries(v)
            for s, c in v.items():
                exact.append([r, s, m, c.n, c.observed, c.best, c.within_day])
        if r == 1:
            alternative = {}
            for m, other in (("adaptive", "general"), ("general", "adaptive")):
                swapped = {**by_model[m], "DP#3": by_model[other]["DP#3"]}
                alternative[m] = {
                    "figure_5c_and_6a_labels": summaries(swapped),
                    "omitting_DP3": aggregate([c for s, c in sorted(by_model[m].items()) if s != "DP#3"], True),
                }
            summary["post_hoc_label_sensitivity"] = alternative
        result["rounds"][str(r)] = summary
    wb.close()
    payload = json.dumps(sorted(exact), separators=(",", ":")).encode()
    result["participant_costs_sha256"] = hashlib.sha256(payload).hexdigest()
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    print(json.dumps(analyze(args.source), indent=2, ensure_ascii=False, allow_nan=False))
