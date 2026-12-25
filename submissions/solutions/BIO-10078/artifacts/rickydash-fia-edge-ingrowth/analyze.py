"""Estimate within-plot associations from the archived microplot table."""
import argparse
import csv
import json
from collections import defaultdict
from pathlib import Path
from statistics import mean

import numpy as np

HERE = Path(__file__).resolve().parent
SEED = 10078
REPS = 20000
FACTOR = 4 * 2.47105


def summarize_plots(rows, strict=False):
    conds = defaultdict(lambda: defaultdict(list))
    for row in rows:
        if strict and row["type"] == "edge" and min(float(row[k]) for k in ("current_nonforest", "previous_nonforest")) < .10:
            continue
        key = (row["state"], row["plot_cn"], int(row["year"]), row["current_cond"], row["previous_cond"])
        conds[key][row["type"]].append(row)
    plots = defaultdict(list)
    for key, arms in sorted(conds.items()):
        if set(arms) != {"edge", "full"}:
            continue
        result = {}
        for label, arm in arms.items():
            result[f"{label}_rate"] = mean(float(r["recruit_tpa"]) * FACTOR / float(r["years"]) for r in arm)
            result[f"{label}_any"] = mean(int(r["recruits"]) > 0 for r in arm)
            result[f"{label}_baseline"] = mean(float(r["baseline_tpa"]) * FACTOR for r in arm)
        plots[key[:3]].append(result)
    return [dict(state=state, plot_cn=cn, year=year, **{k: mean(v[k] for v in values) for k in values[0]})
            for (state, cn, year), values in sorted(plots.items())]


def estimate(plots):
    if not plots:
        return {"plots": 0}
    out = {"plots": len(plots)}
    keys = ("rate", "any", "baseline")
    cols = np.array([[p["edge_" + k] - p["full_" + k] for k in keys] for p in plots])
    for key in keys:
        for arm in ("edge", "full"):
            out[arm + "_" + key] = mean(p[arm + "_" + key] for p in plots)
    rng = np.random.default_rng(SEED)
    sampled = np.zeros((REPS, len(keys)))
    for state in sorted({p["state"] for p in plots}):
        block = cols[[p["state"] == state for p in plots]]
        n = len(block)
        for lo in range(0, REPS, 250):
            hi = min(lo + 250, REPS)
            indices = rng.integers(n, size=(hi - lo, n))
            sampled[lo:hi] += block[indices].sum(axis=1)
    intervals = np.quantile(sampled / len(plots), [.025, .975], axis=0)
    for i, key in enumerate(keys):
        out["difference_" + key] = cols[:, i].mean().item()
        out["ci_" + key] = intervals[:, i].tolist()
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=HERE / "microplots.csv")
    parser.add_argument("--out-dir", type=Path, default=Path.cwd())
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    with args.data.open() as f:
        rows = list(csv.DictReader(f))
    plots = summarize_plots(rows)
    states = sorted({p["state"] for p in plots})
    result = {"primary": estimate(plots), "boundary_at_least_10_percent": estimate(summarize_plots(rows, True)),
              "endpoints_2019_2023": estimate([p for p in plots if p["year"] <= 2023]),
              "endpoints_2024_2025": estimate([p for p in plots if p["year"] >= 2024]),
              "by_state": {s: estimate([p for p in plots if p["state"] == s]) for s in states},
              "omit_state": {s: estimate([p for p in plots if p["state"] != s]) for s in states},
              "raw_counts": {s: {"microplots": sum(r["type"] == s for r in rows),
                                 "recruits": sum(int(r["recruits"]) for r in rows if r["type"] == s),
                                 "microplots_with_recruits": sum(int(r["recruits"]) > 0 for r in rows if r["type"] == s)}
                             for s in ("edge", "full")},
              "interval_years": [min(float(r["years"]) for r in rows), max(float(r["years"]) for r in rows)]}
    with (args.out_dir / "plots.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, list(plots[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(plots)
    (args.out_dir / "metrics.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["primary"], indent=2))


if __name__ == "__main__":
    main()
