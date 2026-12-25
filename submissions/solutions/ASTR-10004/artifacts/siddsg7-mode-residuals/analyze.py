#!/usr/bin/env python3
"""Evaluate matched residuals and invariants of additive pattern-speed shifts."""
import argparse
from collections import defaultdict
import json
import math
from pathlib import Path
from statistics import mean

FIGS = ("fig2", "fig9", "fig15")
DIGITIZATION_BUDGET = 0.02


def rms(values):
    return math.sqrt(mean(x*x for x in values))


def audit(rows):
    high = [row for row in rows if row["m"] >= 6]
    assert all(row["mode"] == "f" for row in high)
    assert all(row[fig] is not None for row in high for fig in FIGS)
    fitted = [row for row in high if row["fitted"]]
    posthoc = [row for row in high if not row["fitted"]]
    assert (len(high), len(fitted), len(posthoc)) == (24, 10, 14)
    models = {}
    for fig in FIGS:
        fitted_shift = mean(row[fig] for row in fitted)
        by_m = defaultdict(list)
        for row in high:
            by_m[row["m"]].append(row)
        multiplets = []
        for m, group in sorted(by_m.items()):
            if len(group) < 2:
                continue
            low = min(group, key=lambda row: row[fig])
            high_point = max(group, key=lambda row: row[fig])
            gap = high_point[fig] - low[fig]
            multiplets.append({
                "m": m, "n": len(group), "lowest_wave": low["wave"],
                "highest_wave": high_point["wave"], "spread": gap,
                "sharp_minimax_residual_after_additive_shift": gap / 2,
                "lower_bound_after_digitization_margin": max(0, gap / 2 - DIGITIZATION_BUDGET),
                "residuals_after_centering": [row[fig] - mean(r[fig] for r in group)
                                              for row in group],
            })
        models[fig] = {
            "raw_rms_fitted": rms(row[fig] for row in fitted),
            "raw_rms_posthoc": rms(row[fig] for row in posthoc),
            "fitted_sample_mean_shift": fitted_shift,
            "posthoc_rms_after_fitted_sample_mean_shift": rms(row[fig] - fitted_shift for row in posthoc),
            "raw_rms_all_modes": rms(row[fig] for row in high),
            "min_rms_after_separate_shift_per_m_for_all_modes": math.sqrt(
                sum(x*x for item in multiplets for x in item["residuals_after_centering"]) / len(high)
            ),
            "minimax_by_m": [
                {k: v for k, v in item.items() if k != "residuals_after_centering"}
                for item in multiplets
            ],
        }
    comparisons = {}
    for fig in FIGS[1:]:
        differences = [abs(row[fig]) - abs(row["fig2"]) for row in posthoc]
        comparisons[fig] = {
            "posthoc_improved_centrally": sum(d < 0 for d in differences),
            "posthoc_improved_robust_to_digitization": sum(d < -2 * DIGITIZATION_BUDGET for d in differences),
            "posthoc_worsened_robust_to_digitization": sum(d > 2 * DIGITIZATION_BUDGET for d in differences),
        }
    return {"matched_high_degree_counts": [len(high), len(fitted), len(posthoc)],
            "models": models, "comparisons_with_rigid": comparisons}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("residuals", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = json.dumps(audit(json.loads(args.residuals.read_text())), indent=2) + "\n"
    if args.output:
        args.output.write_text(report)
    else:
        print(report, end="")


if __name__ == "__main__":
    main()
