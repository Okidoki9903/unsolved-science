#!/usr/bin/env python3
"""Descriptive contrasts among already prespecified decoder conditions."""

from pathlib import Path
import argparse, csv, json
import numpy as np


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--scores",
        type=Path,
        default=Path(__file__).parent / "results/scores_by_participant.csv",
    )
    ap.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).parent / "results/secondary_contrasts.json",
    )
    a = ap.parse_args()
    rows = list(csv.DictReader(a.scores.open()))
    idx = {
        (int(r["subject"]), r["window"], r["model"]): float(r["accuracy"])
        for r in rows
        if r["cohort"] == "all"
    }
    pairs = [
        ("hybrid_minus_target_only_48", "transfer_plus_48", "target_only_48"),
        (
            "full_target_reference_minus_hybrid",
            "full_target_T_reference",
            "transfer_plus_48",
        ),
    ]
    out = {}
    for name, left, right in pairs:
        d = np.array(
            [
                100 * (idx[s, "imagery", left] - idx[s, "imagery", right])
                for s in range(1, 10)
            ]
        )
        rng = np.random.default_rng(20059)
        means = d[rng.integers(0, 9, size=(10000, 9))].mean(axis=1)
        out[name] = dict(
            mean_percentage_points=float(d.mean()),
            lower95=float(np.quantile(means, 0.025)),
            upper95=float(np.quantile(means, 0.975)),
            participant_differences=d.tolist(),
            interpretation="Secondary descriptive contrast among prespecified models; nine people, shared donor training, no clinical inference.",
        )
    a.out.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
