#!/usr/bin/env python3
"""Frozen forward-time forecasts of one population's annual summer census."""
from __future__ import annotations
import argparse
import csv
import hashlib
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
MODELS = ["persistence", "drift", "ricker", "gompertz", "historical_mean"]
SOURCE_SHA = "25680f5c00c0e12b9bd4f00224664a9f1182a3fc62909447415e591af1188779"


def write_csv(path, rows):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def line_fit(x, y):
    xc, yc = x - x.mean(axis=-1, keepdims=True), y - y.mean(axis=-1, keepdims=True)
    slope = np.sum(xc * yc, axis=-1) / np.sum(xc * xc, axis=-1)
    intercept = y.mean(axis=-1) - slope * x.mean(axis=-1)
    return intercept, slope


def fit_predict(log_counts, train_origin, test_origin, training_counts):
    """Works for a single series or a matrix of independently simulated paths."""
    y = np.atleast_2d(log_counts)
    g = y[:, train_origin+1] - y[:, train_origin]
    a = g.mean(axis=1)
    ra, rb = line_fit(np.exp(y[:, train_origin]) / 1000, g)
    ga, gb = line_fit(y[:, train_origin], g)
    current = y[:, test_origin]
    pred = np.stack([current, current + a[:, None],
                     current + ra[:, None] + rb[:, None] * np.exp(current) / 1000,
                     current + ga[:, None] + gb[:, None] * current,
                     np.broadcast_to(y[:, training_counts].mean(axis=1)[:, None], current.shape)], axis=-1)
    coeff = dict(drift_a=a, ricker_a=ra, ricker_b_per_1000=rb, gompertz_a=ga, gompertz_b=gb)
    return pred, coeff


def metric(loss):
    return dict(rmse_log=float(np.sqrt(np.mean(loss**2))), mae_log=float(np.mean(np.abs(loss))),
                mean_error_log=float(np.mean(loss)))


def primary_difference(loss, idx=None):
    if idx is not None:
        loss = loss[idx]
    rmse = np.sqrt(np.mean(loss**2, axis=-2))
    mae = np.mean(np.abs(loss), axis=-2)
    return dict(ricker_rmse_reduction_pct=100*(1-rmse[..., 2]/rmse[..., 1]),
                ricker_mae_improvement_log=mae[..., 1]-mae[..., 2],
                gompertz_rmse_reduction_pct=100*(1-rmse[..., 3]/rmse[..., 1]),
                ricker_rmse_reduction_vs_persistence_pct=100*(1-rmse[..., 2]/rmse[..., 0]),
                ricker_rmse_reduction_vs_historical_mean_pct=100*(1-rmse[..., 2]/rmse[..., 4]))


def interval(a):
    return np.quantile(a, [.025, .975]).tolist()


def bootstrap_losses(loss, target_years, length, reps, seed):
    n = len(target_years)
    blocks = [list(range(i, i+length)) for i in range(n-length+1)
              if target_years[i+length-1]-target_years[i] == length-1]
    assert n % length == 0
    rng = np.random.default_rng(seed)
    draw = rng.integers(len(blocks), size=(reps, n//length))
    idx = np.array(blocks)[draw].reshape(reps, n)
    d = primary_difference(loss[idx])
    return dict(block_length=length, replicates=reps, seed=seed,
                eligible_calendar_blocks=[[int(target_years[j]) for j in b] for b in blocks],
                percentile_95pct={k: interval(v) for k, v in d.items()})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=ROOT)
    args = ap.parse_args()
    root = args.root
    source = root / "data/HirtaPop_simplified.csv"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    source_rows = list(csv.DictReader(source.open()))
    counts = {int(r["HirtaCountYear"]): int(r["HirtaTotal"]) for r in source_rows}
    assert len(counts) == len(source_rows) == 34
    assert all(v > 0 for v in counts.values())
    years = np.arange(1985, 2020)
    n = np.array([counts.get(int(y), np.nan) for y in years])
    assert np.flatnonzero(~np.isfinite(n)).tolist() == [2013-1985]
    logn = np.log(n)
    available_pair = np.isfinite(n[:-1]) & np.isfinite(n[1:])
    train_origin = np.flatnonzero(available_pair & (years[1:] <= 2005))
    test_origin = np.flatnonzero(available_pair & (years[1:] >= 2006))
    training_counts = np.flatnonzero((years <= 2005) & np.isfinite(n))
    assert len(train_origin) == 20 and len(test_origin) == 12 and len(training_counts) == 21
    assert max(years[train_origin+1]) < min(years[test_origin+1])
    pred, coef = fit_predict(logn, train_origin, test_origin, training_counts)
    pred = pred[0]
    coef = {k: float(v[0]) for k, v in coef.items()}
    observed = logn[test_origin+1]
    loss = pred - observed[:, None]
    target_years = years[test_origin+1]
    metrics = {name: metric(loss[:, j]) for j, name in enumerate(MODELS)}
    difference = {k: float(v) for k, v in primary_difference(loss).items()}
    bootstrap = [bootstrap_losses(loss, target_years, l, 100_000, 10078 if l == 3 else 10080+l) for l in [3, 1, 2]]
    for p in [root / "results", root / "figures"]:
        p.mkdir(exist_ok=True)
    predictions = []
    for k, i in enumerate(test_origin):
        r = dict(origin_year=int(years[i]), outcome_year=int(years[i+1]), current_count=int(n[i]), observed_count=int(n[i+1]))
        for j, name in enumerate(MODELS):
            r[name+"_log_prediction"] = float(pred[k, j])
            r[name+"_median_count_prediction"] = float(np.exp(pred[k, j]))
            r[name+"_log_error"] = float(loss[k, j])
        predictions.append(r)
    write_csv(root / "results/heldout_predictions.csv", predictions)
    write_csv(root / "results/model_scores.csv", [dict(model=k, **v) for k, v in metrics.items()])
    write_csv(root / "results/training_transitions.csv", [dict(origin_year=int(years[i]), outcome_year=int(years[i+1]),
               current_count=int(n[i]), next_count=int(n[i+1]), log_growth=float(logn[i+1]-logn[i])) for i in train_origin])
    # Original delta is never used for fitting or scoring. Check it only where
    # its stated next-year observation is also present in this frozen release.
    delta_audit = []
    for r in source_rows:
        y = int(r["HirtaCountYear"])
        if y+1 in counts and r["delta"] not in ["", "NA"]:
            delta_audit.append(dict(year=y, source_delta=float(r["delta"]),
                recalculated_delta=float(np.log(counts[y+1]/counts[y])),
                discrepancy=float(float(r["delta"])-np.log(counts[y+1]/counts[y]))))
    write_csv(root / "results/source_delta_audit.csv", delta_audit)

    # Synthetic negative controls have no latent density feedback.
    drift = coef["drift_a"]
    observed_growth_variance = float(np.var(np.diff(logn[training_counts]), ddof=1))
    controls = []
    examples = []
    for scenario, sigma in enumerate([0., .1, .2]):
        rng = np.random.default_rng(10079+scenario)
        process_variance = max(observed_growth_variance - 2*sigma**2, 0.)
        innovations = rng.normal(0, np.sqrt(process_variance), size=(10_000, len(years)-1))
        latent = np.column_stack([np.full(10_000, logn[0]), logn[0]+np.cumsum(drift+innovations, axis=1)])
        observed_sim = latent + rng.normal(0, sigma, size=latent.shape)
        # Match the archive's omitted year; never bridge the gap.
        observed_sim[:, 2013-1985] = np.nan
        cp, cc = fit_predict(observed_sim, train_origin, test_origin, training_counts)
        closs = cp - observed_sim[:, test_origin+1, None]
        cd = primary_difference(closs)
        controls.append(dict(observation_log_sd=sigma, assumed_observation_cv=float(np.sqrt(np.expm1(sigma**2))),
            seed=10079+scenario, simulated_paths=10_000, latent_feedback=0,
            calibrated_process_variance=process_variance,
            negative_ricker_coefficient_fraction=float(np.mean(cc["ricker_b_per_1000"] < 0)),
            negative_gompertz_coefficient_fraction=float(np.mean(cc["gompertz_b"] < 0)),
            ricker_beats_drift_fraction=float(np.mean(cd["ricker_rmse_reduction_pct"] > 0)),
            gompertz_beats_drift_fraction=float(np.mean(cd["gompertz_rmse_reduction_pct"] > 0)),
            ricker_improvement_median_pct=float(np.median(cd["ricker_rmse_reduction_pct"])),
            ricker_improvement_95pct_pct=interval(cd["ricker_rmse_reduction_pct"]),
            fraction_ricker_improvement_at_least_observed=float(np.mean(cd["ricker_rmse_reduction_pct"] >= difference["ricker_rmse_reduction_pct"])),
            gompertz_improvement_median_pct=float(np.median(cd["gompertz_rmse_reduction_pct"]))))
        for rep in range(10):
            examples.append(dict(observation_log_sd=sigma, replicate=rep,
                ricker_b=float(cc["ricker_b_per_1000"][rep]), gompertz_b=float(cc["gompertz_b"][rep]),
                ricker_rmse_reduction_pct=float(cd["ricker_rmse_reduction_pct"][rep]),
                gompertz_rmse_reduction_pct=float(cd["gompertz_rmse_reduction_pct"][rep])))
    write_csv(root / "results/negative_control_examples.csv", examples)
    (root / "results/negative_controls.json").write_text(json.dumps(controls, indent=2, allow_nan=False)+"\n")
    result = dict(source_sha256=SOURCE_SHA, source_counts=34, missing_years=[2013],
        training_count_years=[1985, 2005], training_count_observations=21, training_transitions=20,
        test_outcome_years=target_years.tolist(), test_transitions=12,
        excluded_test_outcomes={"2013": "Outcome absent in this release", "2014": "Previous year's count absent"},
        coefficients=coef, metrics=metrics, comparisons=difference, bootstrap=bootstrap,
        ricker_fitted_zero_growth_count=float(-1000*coef["ricker_a"]/coef["ricker_b_per_1000"]),
        training_observed_log_growth_sample_variance=observed_growth_variance,
        source_delta_audit=dict(comparable_rows=len(delta_audit), maximum_absolute_discrepancy=max(abs(r["discrepancy"]) for r in delta_audit),
                               supplied_delta_used_for_fitting_or_scoring=False),
        interpretation="One population, frozen historical archive, forward-time one-step forecasts; predictive feedback is not an identified causal regulation mechanism.")
    (root / "results/results.json").write_text(json.dumps(result, indent=2, allow_nan=False)+"\n")
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False})
    fig, ax = plt.subplots(1, 3, figsize=(13, 4.2), constrained_layout=True)
    ax[0].plot(years, n, color="#526474", marker="o", ms=3)
    ax[0].axvline(2005.5, ls="--", color="gray")
    ax[0].scatter(target_years, n[test_origin+1], facecolors="none", edgecolors="#137e8a", s=65, label="Scored outcomes")
    ax[0].set(xlabel="Summer census year", ylabel="Whole-island sheep count", title="A  Original counts and fixed cutoff")
    ax[0].legend(frameon=False, loc="upper left", fontsize=8)
    ax[0].text(2013, np.nanmin(n)*1.05, "2013 omitted", ha="center", fontsize=8)
    labels = ["Drift", "Persistence", "Ricker", "Gompertz", "Past mean"]
    order = [1, 0, 2, 3, 4]
    vals = [metrics[MODELS[j]]["rmse_log"] for j in order]
    ax[1].bar(np.arange(5), vals, color=["#89929a", "#bec4c8", "#167e8b", "#85b5ba", "#b6a392"])
    ax[1].set_xticks(np.arange(5), labels, rotation=30, ha="right")
    ax[1].set(ylabel="Held-out RMSE of log count", title="B  Twelve future annual outcomes")
    for i, v in enumerate(vals):
        ax[1].text(i, v+.005, f"{v:.3f}", ha="center", fontsize=9)
    ax[1].set_ylim(0, max(vals)*1.18)
    x = np.arange(3)
    ax[2].plot(x, [r["negative_ricker_coefficient_fraction"]*100 for r in controls], marker="o", color="#bc683f", label="Negative fitted coefficient")
    ax[2].plot(x, [r["ricker_beats_drift_fraction"]*100 for r in controls], marker="s", color="#167e8b", label="Feedback improves forecast")
    ax[2].set_xticks(x, ["0", "0.1", "0.2"])
    ax[2].set(xlabel="Assumed observation log SD", ylabel="Fraction of synthetic paths (%)", ylim=(0, 100),
              title="C  Density-independent latent controls")
    ax[2].legend(frameon=False, fontsize=8)
    fig.savefig(root / "figures/density_feedback.png", dpi=180)
    fig.savefig(root / "figures/density_feedback.pdf")
    plt.close(fig)
    print(json.dumps(dict(coefficients=coef, scores=metrics, comparisons=difference,
                         primary_bootstrap=bootstrap[0], controls=controls), indent=2))


if __name__ == "__main__":
    main()
