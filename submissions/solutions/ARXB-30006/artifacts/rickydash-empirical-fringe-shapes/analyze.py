"""Compare observed phylogenetic fringe shapes to finite beta-splitting predictions."""

from argparse import ArgumentParser
from collections import Counter
import csv
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize_scalar

from data import ARCHIVES, count_tree, newicks, sampled_mammals
from fetch import authenticate
from shapes import (
    BY_SIZE,
    IDS,
    LABEL,
    SIZE,
    conditional_shapes,
    critical_limit,
    critical_visits,
    predicted_shares,
)

SIX = [i for i, k in enumerate(IDS) if SIZE[k] == 6]


def describe(arrays):
    return {
        "mean": arrays.mean(axis=0).tolist(),
        "median": np.median(arrays, axis=0).tolist(),
        "q025": np.quantile(arrays, 0.025, axis=0).tolist(),
        "q975": np.quantile(arrays, 0.975, axis=0).tolist(),
    }


def bits(dist, beta):
    pred = conditional_shapes(beta)[SIX]
    return -(dist @ np.log2(pred))


def fit(dist):
    opt = minimize_scalar(
        lambda beta: bits(dist, beta),
        bounds=(-1.95, 4),
        method="bounded",
        options={"xatol": 1e-10},
    )
    if not opt.success:
        raise ArithmeticError(opt.message)
    return float(min([float(opt.x), -1.95, 4.0], key=lambda b: bits(dist, b)))


def read_panels(folder):
    allowed = sampled_mammals(folder)
    all_results = {}
    for panel in ARCHIVES:
        outcomes = []
        for key, line in newicks(folder, panel):
            counts = count_tree(line, allowed if panel.startswith("mammal") else None)
            outcomes.append(dict(draw=key, **counts))
        if len({r["name_hash"] for r in outcomes}) != 1:
            raise ValueError("Varying taxa within " + panel)
        if len(outcomes) != (1 if panel.startswith("plant") else 100):
            raise ValueError("Wrong draw count")
        all_results[panel] = outcomes
    return all_results


def summarize(rows, visits):
    n = rows[0]["tips"]
    counts = np.array([r["counts"] for r in rows], dtype=int)
    shares = counts * np.array([SIZE[k] for k in IDS]) / n
    critical = predicted_shares(n, visits, -1)
    yule = predicted_shares(n, visits, 0)
    six = counts[:, SIX]
    dist = six / six.sum(axis=1)[:, None]
    means = shares.mean(axis=0)
    dif = means - critical
    largest = int(abs(dif).argmax())
    out = {
        "tips": n,
        "raw_tip_count_min_max": [
            min(r["raw_tips"] for r in rows),
            max(r["raw_tips"] for r in rows),
        ],
        "tip_set_sha256": rows[0]["name_hash"],
        "draws": len(rows),
        "proportions": describe(shares),
        "finite_critical": critical.tolist(),
        "finite_yule": yule.tolist(),
        "mean_absolute_critical_gap_pp": float(100 * abs(dif).mean()),
        "mean_absolute_yule_gap_pp": float(100 * abs(means - yule).mean()),
        "largest_critical_gap": {
            "shape": LABEL[IDS[largest]],
            "signed_pp": float(100 * dif[largest]),
        },
        "upper_bound_added_leaf_share_pp_by_size": {
            m: 100 * m * max(r["extra_bounds"][m] for r in rows) / n
            for m in range(2, 7)
        },
        "maximum_finite_vs_limiting_critical_gap_pp": float(
            100 * abs(critical - critical_limit()).max()
        ),
        "six_tip_clade_count": describe(six.sum(axis=1)),
        "six_tip_distribution": describe(dist),
        "first_draw_degrees": rows[0]["degrees"],
        "first_draw_exclusions": rows[0]["excluded"],
    }
    return out, dist


def cross_test(names, dist):
    out = {}
    for name in names:
        others = [n for n in names if n != name]
        fit_distribution = np.mean([dist[n].mean(axis=0) for n in others], axis=0)
        beta = fit(fit_distribution)
        data = dist[name]
        fitted = bits(data, beta)
        c = bits(data, -1)
        y = bits(data, 0)
        within = fit(data.mean(axis=0))
        out[name] = {
            "trained_on": others,
            "held_out_beta": beta,
            "within_group_beta": within,
            "test_logloss_critical_bits": float(np.mean(c)),
            "test_logloss_yule_bits": float(np.mean(y)),
            "test_logloss_fitted_bits": float(np.mean(fitted)),
            "gain_over_critical_bits": describe(c - fitted),
            "gain_over_yule_bits": describe(y - fitted),
        }
    return out


def run(folder, dest):
    authenticate(folder)
    results = read_panels(folder)
    n = max(r[0]["tips"] for r in results.values())
    visits = critical_visits(n)
    panels = {}
    dist = {}
    for panel, r in results.items():
        panels[panel], dist[panel] = summarize(r, visits)
    test = {
        "primary": cross_test(["bird_hackett", "mammal_fbd", "plant_mb"], dist),
        "alternate": cross_test(["bird_ericson", "mammal_nd", "plant_otb"], dist),
    }
    out = {
        "shape_order": [{"id": k, "leaves": SIZE[k], "newick": LABEL[k]} for k in IDS],
        "panels": panels,
        "six_tip_transfer": test,
    }
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "summary.json").write_text(json.dumps(out, indent=2) + "\n")
    with (dest / "per-tree-counts.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(
            [
                "panel",
                "tree_index",
                "retained_leaves",
                "raw_leaves",
                *[f"shape_{k}" for k in IDS],
                *[f"max_additional_clades_size_{m}" for m in range(2, 7)],
            ]
        )
        for panel, records in results.items():
            for r in records:
                w.writerow(
                    [
                        panel,
                        r["draw"],
                        r["tips"],
                        r["raw_tips"],
                        *r["counts"],
                        *[r["extra_bounds"][m] for m in range(2, 7)],
                    ]
                )
    return out


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("source_dir", type=Path)
    p.add_argument("results", type=Path)
    args = p.parse_args()
    x = run(args.source_dir, args.results)
    print(
        [
            (
                k,
                v["tips"],
                round(v["mean_absolute_critical_gap_pp"], 3),
                round(v["mean_absolute_yule_gap_pp"], 3),
            )
            for k, v in x["panels"].items()
        ]
    )
