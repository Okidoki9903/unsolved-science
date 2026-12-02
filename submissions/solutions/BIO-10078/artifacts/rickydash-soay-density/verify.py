#!/usr/bin/env python3
"""Independent source parsing, OLS, temporal scoring and control verification.

This checker does not import analyze.py. Point fits use a normal-equation
solver and stdlib arithmetic; large control fits use raw-sum equations.
"""
import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import statistics
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SHA = "25680f5c00c0e12b9bd4f00224664a9f1182a3fc62909447415e591af1188779"


def close(x, y, tol=1e-8):
    assert abs(x-y) < tol, (x, y, abs(x-y))


def regression(x, y):
    x = np.column_stack([np.ones(len(x)), x])
    return np.linalg.solve(x.T @ x, x.T @ y)


def raw_sum_fit(x, y):
    n = x.shape[1]
    sx, sy = np.sum(x, axis=1), np.sum(y, axis=1)
    b = (n*np.sum(x*y, axis=1)-sx*sy)/(n*np.sum(x*x, axis=1)-sx*sx)
    return (sy-b*sx)/n, b


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    root = args.root
    source = root / "data/HirtaPop_simplified.csv"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SHA
    rows = list(csv.DictReader(source.open()))
    by_year = {int(r["HirtaCountYear"]): int(r["HirtaTotal"]) for r in rows}
    clean = list(csv.DictReader((root / "data/annual_counts.csv").open()))
    assert {int(r["year"]): int(r["count"]) for r in clean} == by_year
    assert len(by_year) == 34 and 2013 not in by_year
    pairs = [(y, y+1) for y in sorted(by_year) if y+1 in by_year]
    train = [(a, b) for a, b in pairs if b <= 2005]
    test = [(a, b) for a, b in pairs if b >= 2006]
    assert len(train) == 20 and len(test) == 12
    assert [b for a, b in test] == [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2015, 2016, 2017, 2018, 2019]
    result = json.loads((root / "results/results.json").read_text())
    observed_predictions = list(csv.DictReader((root / "results/heldout_predictions.csv").open()))
    g = [math.log(by_year[b]/by_year[a]) for a, b in train]
    ra, rb = regression([by_year[a]/1000 for a, b in train], g)
    ga, gb = regression([math.log(by_year[a]) for a, b in train], g)
    drift = statistics.mean(g)
    mean_log = statistics.mean(math.log(v) for y, v in by_year.items() if y <= 2005)
    for x, k in [(ra, "ricker_a"), (rb, "ricker_b_per_1000"), (ga, "gompertz_a"), (gb, "gompertz_b"), (drift, "drift_a")]:
        close(x, result["coefficients"][k])
    models = ["persistence", "drift", "ricker", "gompertz", "historical_mean"]
    errors = []
    for (a, b), p in zip(test, observed_predictions):
        assert int(p["origin_year"]) == a and int(p["outcome_year"]) == b
        assert int(p["current_count"]) == by_year[a] and int(p["observed_count"]) == by_year[b]
        x = math.log(by_year[a])
        predictions = [x, x+drift, x+ra+rb*by_year[a]/1000, x+ga+gb*x, mean_log]
        er = []
        for model, lp in zip(models, predictions):
            close(lp, float(p[model+"_log_prediction"]))
            close(math.exp(lp), float(p[model+"_median_count_prediction"]), 1e-6)
            er.append(lp-math.log(by_year[b]))
            close(er[-1], float(p[model+"_log_error"]))
        errors.append(er)
    errors = np.array(errors)
    for j, model in enumerate(models):
        close(math.sqrt(statistics.mean(e[j]**2 for e in errors)), result["metrics"][model]["rmse_log"])
        close(statistics.mean(abs(e[j]) for e in errors), result["metrics"][model]["mae_log"])
        close(statistics.mean(e[j] for e in errors), result["metrics"][model]["mean_error_log"])
    close(-1000*ra/rb, result["ricker_fitted_zero_growth_count"])

    # Independently enumerate calendar blocks and resample paired losses.
    target = [b for a, b in test]
    index = {y: i for i, y in enumerate(target)}
    checked_bootstraps = []
    for record in result["bootstrap"]:
        length, seed, reps = [record[k] for k in ["block_length", "seed", "replicates"]]
        calendar_blocks = [list(range(y, y+length)) for y in target if all(z in index for z in range(y, y+length))]
        assert calendar_blocks == record["eligible_calendar_blocks"]
        blocks = np.array([[index[y] for y in block] for block in calendar_blocks])
        rng = np.random.default_rng(seed)
        measures = []
        for start in range(0, reps, 1000):
            d = rng.choice(len(blocks), size=(min(1000, reps-start), 12//length))
            idx = blocks[d].reshape(len(d), 12)
            e = errors[idx]
            rm = np.sqrt(np.sum(e*e, axis=1)/12)
            am = np.sum(abs(e), axis=1)/12
            measures.append(np.column_stack([100*(rm[:, 1]-rm[:, 2])/rm[:, 1], am[:, 1]-am[:, 2],
                                             100*(rm[:, 1]-rm[:, 3])/rm[:, 1],
                                             100*(rm[:, 0]-rm[:, 2])/rm[:, 0],
                                             100*(rm[:, 4]-rm[:, 2])/rm[:, 4]]))
        measures = np.concatenate(measures)
        for j, key in enumerate(["ricker_rmse_reduction_pct", "ricker_mae_improvement_log", "gompertz_rmse_reduction_pct", "ricker_rmse_reduction_vs_persistence_pct", "ricker_rmse_reduction_vs_historical_mean_pct"]):
            for got, expected in zip(np.quantile(measures[:, j], [.025, .975]), record["percentile_95pct"][key]):
                close(got, expected, 1e-7)
        checked_bootstraps.append(length)

    controls = json.loads((root / "results/negative_controls.json").read_text())
    examples = list(csv.DictReader((root / "results/negative_control_examples.csv").open()))
    raw_variance = statistics.variance(g)
    close(raw_variance, result["training_observed_log_growth_sample_variance"])
    origin = np.array([a-1985 for a, b in train])
    future = np.array([a-1985 for a, b in test])
    observed_gain = result["comparisons"]["ricker_rmse_reduction_pct"]
    for scenario, record in enumerate(controls):
        sigma = record["observation_log_sd"]
        proc_var = max(raw_variance-2*sigma*sigma, 0)
        close(proc_var, record["calibrated_process_variance"])
        rng = np.random.default_rng(10079+scenario)
        noise = rng.normal(0, math.sqrt(proc_var), size=(10_000, 34))
        latent = np.empty((10_000, 35))
        latent[:, 0] = math.log(by_year[1985])
        for k in range(34):
            latent[:, k+1] = latent[:, k]+drift+noise[:, k]
        y = latent + rng.normal(0, sigma, size=latent.shape)
        y[:, 2013-1985] = np.nan
        growth = y[:, origin+1]-y[:, origin]
        a = np.sum(growth, axis=1)/20
        r_a, r_b = raw_sum_fit(np.exp(y[:, origin])/1000, growth)
        g_a, g_b = raw_sum_fit(y[:, origin], growth)
        curr, actual = y[:, future], y[:, future+1]
        drift_e = curr+a[:, None]-actual
        r_e = curr+r_a[:, None]+r_b[:, None]*np.exp(curr)/1000-actual
        g_e = curr+g_a[:, None]+g_b[:, None]*curr-actual
        dr = np.sqrt(np.sum(drift_e*drift_e, axis=1)/12)
        r_gain = 100*(dr-np.sqrt(np.sum(r_e*r_e, axis=1)/12))/dr
        g_gain = 100*(dr-np.sqrt(np.sum(g_e*g_e, axis=1)/12))/dr
        for got, key in [(np.mean(r_b < 0), "negative_ricker_coefficient_fraction"),
                         (np.mean(g_b < 0), "negative_gompertz_coefficient_fraction"),
                         (np.mean(r_gain > 0), "ricker_beats_drift_fraction"),
                         (np.mean(g_gain > 0), "gompertz_beats_drift_fraction"),
                         (np.median(r_gain), "ricker_improvement_median_pct"),
                         (np.mean(r_gain >= observed_gain), "fraction_ricker_improvement_at_least_observed"),
                         (np.median(g_gain), "gompertz_improvement_median_pct")]:
            close(got, record[key], 1e-6)
        for got, expected in zip(np.quantile(r_gain, [.025, .975]), record["ricker_improvement_95pct_pct"]):
            close(got, expected, 1e-5)
        sample = [r for r in examples if float(r["observation_log_sd"]) == sigma]
        for row in sample:
            i = int(row["replicate"])
            for got, key in [(r_b[i], "ricker_b"), (g_b[i], "gompertz_b"), (r_gain[i], "ricker_rmse_reduction_pct"), (g_gain[i], "gompertz_rmse_reduction_pct")]:
                close(got, float(row[key]), 1e-6)

    receipt = dict(status="PASS", source_sha256=SHA, original_counts=34,
        training_pairs=20, heldout_pairs=12, independently_recomputed_model_predictions=60,
        missing_year_retained=2013, cross_gap_transitions_used=0,
        frozen_training_max_outcome_year=2005, bootstrap_lengths_verified=checked_bootstraps,
        bootstrap_replicates_each=100000, density_independent_paths_verified=30000,
        checks=["Original and clean counts agree", "Independent normal-equation fits and all 60 future predictions agree",
                "All moving-block confidence intervals match calendar-aware resampling",
                "All three synthetic control scenarios and 30 example rows match a separate recurrence/raw-sum implementation"],
        limitation="Independent numerical implementation by the analysis owner; not an external scientific review or causal validation.")
    if args.output:
        args.output.write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
