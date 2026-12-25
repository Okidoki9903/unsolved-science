#!/usr/bin/env python3
"""Independent standard-library check of fits, scoring, split, and saved forecasts.

Uses a separately implemented normal-equation solver rather than NumPy lstsq.
It checks numerical reproducibility, not scientific truth or catalog completion.
"""

import argparse
import csv
import hashlib
import json
import math
from pathlib import Path


def solve(a, b):
    aug = [list(row) + [float(v)] for row, v in zip(a, b)]
    n = len(b)
    for i in range(n):
        j = max(range(i, n), key=lambda j: abs(aug[j][i]))
        aug[i], aug[j] = aug[j], aug[i]
        assert abs(aug[i][i]) > 1e-10
        z = aug[i][i]
        aug[i] = [x / z for x in aug[i]]
        for j in range(n):
            if j == i:
                continue
            z = aug[j][i]
            aug[j] = [x - z * y for x, y in zip(aug[j], aug[i])]
    return [row[-1] for row in aug]


def feat(r, rich):
    x = [1.0, r["lag"]] + [float(r["block"] == b) for b in ["B2", "B3", "B4"]]
    return x + [math.log2(r["sowndiv"])] if rich else x


def ols(rows, rich):
    xs = [feat(r, rich) for r in rows]
    n = len(xs[0])
    return solve(
        [[math.fsum(x[i] * x[j] for x in xs) for j in range(n)] for i in range(n)],
        [math.fsum(x[i] * r["target"] for x, r in zip(xs, rows)) for i in range(n)],
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--data",
        type=Path,
        default=Path(__file__).with_name("Wagg_SpeciesBiomass_2003to2019.csv"),
    )
    ap.add_argument("--results", type=Path, default=Path(__file__).with_name("results"))
    ap.add_argument("--receipt", type=Path)
    a = ap.parse_args()
    assert (
        hashlib.sha256(a.data.read_bytes()).hexdigest()
        == "12dbc3e8d143430bdb714bdaa799a97a4c0147d573b614d9486911d59d470b2c"
    )
    raw = list(csv.DictReader(a.data.open()))
    assert len(raw) == 1292
    by = {}
    for r in raw:
        p = r["plotcode"]
        y = int(r["year"])
        target = (
            float(r["BM_Target"]) if r["BM_Target"] not in ["", "NA", "NaN"] else None
        )
        assert (p, y) not in by
        by[p, y] = dict(
            plotcode=p,
            year=y,
            target=target,
            block=r["block"],
            sowndiv=int(r["sowndiv"]),
        )
    plots = sorted({p for p, y in by})
    complete = {
        p
        for p in plots
        if all(by[p, y]["target"] is not None for y in range(2010, 2020))
    }
    assert len(plots) == 76 and len(complete) == 69
    rows = []
    for (p, y), r in by.items():
        if y == 2003:
            continue
        prev = by[p, y - 1]["target"]
        if r["target"] is not None and prev is not None:
            rows.append(dict(r, lag=prev))
    summary = json.load((a.results / "summary.json").open())
    predictions = list(csv.DictReader((a.results / "predictions.csv").open()))
    cases = {
        "primary": list(range(2011, 2015)),
        "omit_2013_training_flood": [2011, 2012, 2014],
        "cross_regime_2004_2014": list(range(2004, 2015)),
        "available_cases_all_76_plots": list(range(2011, 2015)),
    }
    model_names = [
        "persistence",
        "historical_plot_mean",
        "lag_block",
        "lag_block_richness",
    ]
    max_pred_diff = 0.0
    max_coefficient_diff = 0.0
    checked = 0
    for case, years in cases.items():
        frame = [
            r
            for r in rows
            if case == "available_cases_all_76_plots" or r["plotcode"] in complete
        ]
        train = [r for r in frame if r["year"] in years]
        test = [r for r in frame if 2015 <= r["year"] <= 2019]
        stored = {
            (r["plotcode"], int(r["year"])): r for r in predictions if r["case"] == case
        }
        assert set(stored) == {(r["plotcode"], r["year"]) for r in test}
        assert (
            len(train) == summary[case]["n_train"]
            and len(test) == summary[case]["n_test"]
        )
        assert set((r["plotcode"], r["year"]) for r in train).isdisjoint(stored)
        assert max(r["year"] for r in train) == 2014
        betas = {"lag_block": ols(train, False), "lag_block_richness": ols(train, True)}
        for model, beta in betas.items():
            expected = list(summary[case]["fit"][model]["coefficients"].values())
            max_coefficient_diff = max(
                max_coefficient_diff, max(abs(x - y) for x, y in zip(beta, expected))
            )
        err = {m: [] for m in model_names}
        for r in test:
            p, y = r["plotcode"], r["year"]
            z = stored[p, y]
            assert abs(float(z["observed"]) - r["target"]) < 1e-7
            assert abs(float(z["lag"]) - by[p, y - 1]["target"]) < 1e-7
            own_train = [x["target"] for x in train if x["plotcode"] == p]
            pred = {
                "persistence": r["lag"],
                "historical_plot_mean": math.fsum(own_train) / len(own_train),
            }
            for model, beta in betas.items():
                pred[model] = max(
                    0.0,
                    math.fsum(
                        x * b for x, b in zip(feat(r, model.endswith("richness")), beta)
                    ),
                )
            for model, v in pred.items():
                max_pred_diff = max(max_pred_diff, abs(v - float(z[model])))
                err[model].append(v - r["target"])
            checked += 1
        for model in model_names:
            ss = next(x for x in summary[case]["models"] if x["model"] == model)
            rmse = math.sqrt(math.fsum(v * v for v in err[model]) / len(test))
            mae = math.fsum(abs(v) for v in err[model]) / len(test)
            assert abs(rmse - ss["rmse"]) < 1e-7
            assert abs(mae - ss["mae"]) < 1e-7
    assert max_pred_diff < 1e-7 and max_coefficient_diff < 1e-7
    receipt = {
        "status": "PASS",
        "independent_implementation": "Python standard library CSV parsing, Gaussian elimination of normal equations, independent RMSE/MAE and lag reconstruction",
        "cases_checked": list(cases),
        "test_predictions_checked": checked,
        "maximum_prediction_difference": max_pred_diff,
        "maximum_coefficient_difference": max_coefficient_diff,
        "checks": [
            "official input SHA256",
            "76 raw plots and 69 complete plots",
            "same target/lag cohort per case",
            "four fixed training windows with response years <=2014",
            "no overlapping response plot-years between fit and evaluation",
            "all saved forecasts independently refitted",
            "pooled RMSE/MAE independently recalculated",
        ],
        "scope": "Numerical and split-integrity verification only; bootstrap design and scientific interpretation require review.",
    }
    if a.receipt:
        a.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
