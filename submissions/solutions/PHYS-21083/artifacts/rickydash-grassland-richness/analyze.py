#!/usr/bin/env python3
"""Retrospective, temporally held-out Jena biomass forecasting benchmark.

No random row split, target-year information, tuning, or residual exclusions.
Run with Python 3.13 and requirements.txt. All data remain local.
"""

from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
import pandas as pd

EXPECTED_SHA256 = "12dbc3e8d143430bdb714bdaa799a97a4c0147d573b614d9486911d59d470b2c"
SEED = 21083
N_BOOT = 10000
TEST_YEARS = list(range(2015, 2020))
MODEL_COLS = ["persistence", "historical_plot_mean", "lag_block", "lag_block_richness"]


def matrix(d: pd.DataFrame, rich: bool) -> tuple[np.ndarray, list[str]]:
    cols = [np.ones(len(d)), d["lag"].to_numpy()]
    names = ["intercept", "lag_biomass"]
    for b in ["B2", "B3", "B4"]:
        cols.append((d["block"] == b).to_numpy(dtype=float))
        names.append(f"block_{b}")
    if rich:
        cols.append(np.log2(d["sowndiv"].to_numpy()))
        names.append("log2_sown_richness")
    return np.column_stack(cols), names


def scores(d: pd.DataFrame) -> list[dict]:
    y = d["observed"].to_numpy()
    return [
        dict(
            model=m,
            n=len(y),
            rmse=float(np.sqrt(np.mean((d[m].to_numpy() - y) ** 2))),
            mae=float(np.mean(np.abs(d[m].to_numpy() - y))),
            bias=float(np.mean(d[m].to_numpy() - y)),
        )
        for m in MODEL_COLS
    ]


def improvement(e0, e1) -> float:
    return float(100 * (1 - np.sqrt(np.mean(e1) / np.mean(e0))))


def bootstraps(p: pd.DataFrame, seed: int = SEED) -> dict:
    """Paired intervals, fitted models fixed. Resample whole clusters only."""
    plot_ids = sorted(p["plotcode"].unique())
    years = sorted(p["year"].unique())
    err0 = (
        p.assign(e=(p["lag_block"] - p["observed"]) ** 2)
        .pivot(index="plotcode", columns="year", values="e")
        .reindex(index=plot_ids, columns=years)
        .to_numpy()
    )
    err1 = (
        p.assign(e=(p["lag_block_richness"] - p["observed"]) ** 2)
        .pivot(index="plotcode", columns="year", values="e")
        .reindex(index=plot_ids, columns=years)
        .to_numpy()
    )
    assert np.isfinite(err0).all() and np.isfinite(err1).all(), (
        "Bootstrap requires balanced complete plots"
    )
    meta = (
        p[["plotcode", "block"]]
        .drop_duplicates()
        .set_index("plotcode")
        .reindex(plot_ids)
    )
    block_indexes = [
        np.flatnonzero(meta["block"].to_numpy() == b)
        for b in sorted(meta["block"].unique())
    ]
    rng = np.random.default_rng(seed)
    draws = {
        k: np.empty(N_BOOT)
        for k in ["plot_stratified_by_block", "year", "crossed_plot_year"]
    }
    for i in range(N_BOOT):
        ps = np.concatenate(
            [rng.choice(v, size=len(v), replace=True) for v in block_indexes]
        )
        ys = rng.integers(0, len(years), size=len(years))
        draws["plot_stratified_by_block"][i] = improvement(err0[ps, :], err1[ps, :])
        draws["year"][i] = improvement(err0[:, ys], err1[:, ys])
        draws["crossed_plot_year"][i] = improvement(
            err0[ps[:, None], ys], err1[ps[:, None], ys]
        )
    ans = {
        "statistic": "percent reduction in RMSE: 100*(1-richness_RMSE/baseline_RMSE)",
        "point": improvement(err0, err1),
        "seed": seed,
        "replicates": N_BOOT,
        "interpretation": "Percentile intervals conditional on the fitted training models. Plot intervals condition on five observed years; year/crossed intervals resample only five weather years and are descriptive, not reliable asymptotic population inference.",
    }
    for k, v in draws.items():
        ans[k] = {
            "lower_95": float(np.quantile(v, 0.025)),
            "upper_95": float(np.quantile(v, 0.975)),
            "fraction_positive": float(np.mean(v > 0)),
        }
    return ans


def fit_case(
    d: pd.DataFrame, name: str, train_years: list[int]
) -> tuple[pd.DataFrame, dict]:
    train = (
        d.loc[d["year"].isin(train_years)].dropna(subset=["BM_Target", "lag"]).copy()
    )
    test = d.loc[d["year"].isin(TEST_YEARS)].dropna(subset=["BM_Target", "lag"]).copy()
    assert train["year"].max() < test["year"].min()
    assert (train["lag_year"] < train["year"]).all() and (
        test["lag_year"] < test["year"]
    ).all()
    assert set(test["plotcode"]) <= set(train["plotcode"])
    p = (
        test[["plotcode", "block", "year", "sowndiv", "BM_Target", "lag"]]
        .rename(columns={"BM_Target": "observed"})
        .copy()
    )
    p["persistence"] = p["lag"]
    means = train.groupby("plotcode")["BM_Target"].mean()
    p["historical_plot_mean"] = p["plotcode"].map(means)
    fit_info = {}
    for rich, model in [(False, "lag_block"), (True, "lag_block_richness")]:
        x, names = matrix(train, rich)
        beta, resid, rank, sing = np.linalg.lstsq(
            x, train["BM_Target"].to_numpy(), rcond=None
        )
        assert rank == len(names)
        raw_pred = matrix(test, rich)[0] @ beta
        p[model] = np.maximum(0, raw_pred)
        fit_info[model] = {
            "coefficients": dict(zip(names, [float(b) for b in beta])),
            "rank": int(rank),
            "negative_test_predictions_truncated": int(np.sum(raw_pred < 0)),
            "training_rmse": float(
                np.sqrt(np.mean((x @ beta - train["BM_Target"].to_numpy()) ** 2))
            ),
        }
    assert np.isfinite(p[MODEL_COLS].to_numpy()).all()
    s = {
        "name": name,
        "training_response_years": train_years,
        "n_train": len(train),
        "n_test": len(test),
        "n_plots": int(test["plotcode"].nunique()),
        "test_years": TEST_YEARS,
        "models": scores(p),
        "fit": fit_info,
    }
    score_map = {x["model"]: x for x in s["models"]}
    s["relative_rmse_improvement_percent"] = 100 * (
        1 - score_map["lag_block_richness"]["rmse"] / score_map["lag_block"]["rmse"]
    )
    s["relative_mae_improvement_percent"] = 100 * (
        1 - score_map["lag_block_richness"]["mae"] / score_map["lag_block"]["mae"]
    )
    p.insert(0, "case", name)
    return p, s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--data",
        type=Path,
        default=Path(__file__).with_name("Wagg_SpeciesBiomass_2003to2019.csv"),
    )
    ap.add_argument("--out", type=Path, default=Path(__file__).with_name("results"))
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    sha = hashlib.sha256(args.data.read_bytes()).hexdigest()
    assert sha == EXPECTED_SHA256, f"Input checksum mismatch: {sha}"
    d = pd.read_csv(args.data).sort_values(["plotcode", "year"]).copy()
    assert d.shape == (1292, 128)
    assert not d.duplicated(["plotcode", "year"]).any()
    assert set(d["sowndiv"]) == {1, 2, 4, 8, 16}
    assert d["plotcode"].str.fullmatch(r"B[1-4]A\d\d").all()
    assert (d.groupby("plotcode")["sowndiv"].nunique() == 1).all()
    assert (d.groupby("plotcode")["block"].nunique() == 1).all()
    assert d.groupby("plotcode")["year"].nunique().eq(17).all()
    assert d.BM_Target.dropna().ge(0).all()
    assert (
        d.groupby("plotcode")["block"]
        .first()
        .index.to_series()
        .str[:2]
        .to_numpy()
        .tolist()
        == d.groupby("plotcode")["block"].first().tolist()
    )
    d["lag"] = d.groupby("plotcode")["BM_Target"].shift(1)
    d["lag_year"] = d.groupby("plotcode")["year"].shift(1)
    assert (
        d.loc[d.lag_year.notna(), "year"]
        .sub(d.loc[d.lag_year.notna(), "lag_year"])
        .eq(1)
        .all()
    )
    needed = d.loc[d["year"].between(2010, 2019)]
    good = needed.groupby("plotcode")["BM_Target"].apply(lambda x: x.notna().all())
    complete = d.loc[d["plotcode"].isin(good.index[good])].copy()
    assert complete["plotcode"].nunique() == 69
    cases = [
        ("primary", complete, list(range(2011, 2015))),
        ("omit_2013_training_flood", complete, [2011, 2012, 2014]),
        ("cross_regime_2004_2014", complete, list(range(2004, 2015))),
        ("available_cases_all_76_plots", d, list(range(2011, 2015))),
    ]
    predictions = []
    summaries = {}
    for name, frame, years in cases:
        p, s = fit_case(frame, name, years)
        predictions.append(p)
        summaries[name] = s
        if name != "available_cases_all_76_plots":
            s["bootstrap"] = bootstraps(p)
    primary = predictions[0]
    assert len(primary) == 345 and summaries["primary"]["n_train"] == 276
    assert primary.groupby("year").size().eq(69).all()
    yearly = []
    richness = []
    for year, g in primary.groupby("year"):
        sm = {x["model"]: x for x in scores(g)}
        yearly += [dict(year=int(year), **x) for x in sm.values()]
    for rich, g in primary.groupby("sowndiv"):
        richness += [dict(sowndiv=int(rich), **x) for x in scores(g)]
    allp = pd.concat(predictions, ignore_index=True)
    allp.to_csv(args.out / "predictions.csv", index=False, float_format="%.12g")
    pd.DataFrame(yearly).to_csv(
        args.out / "scores_by_test_year.csv", index=False, float_format="%.12g"
    )
    pd.DataFrame(richness).to_csv(
        args.out / "scores_by_richness.csv", index=False, float_format="%.12g"
    )
    pd.DataFrame(
        [dict(case=name, **row) for name, s in summaries.items() for row in s["models"]]
    ).to_csv(args.out / "scores.csv", index=False, float_format="%.12g")
    # Summaries expose retained/excluded plot identities and all metadata used.
    retained = (
        complete[["plotcode", "block", "sowndiv"]]
        .drop_duplicates()
        .sort_values("plotcode")
    )
    retained.to_csv(args.out / "retained_plots.csv", index=False)
    excluded = d.loc[
        ~d["plotcode"].isin(retained["plotcode"]),
        ["plotcode", "year", "sowndiv", "BM_Target"],
    ]
    excluded.loc[excluded["BM_Target"].isna(), ["plotcode", "year", "sowndiv"]].to_csv(
        args.out / "missing_targets.csv", index=False
    )
    summaries["_provenance"] = {
        "data_sha256": sha,
        "data_doi": "10.6084/m9.figshare.21512352.v1",
        "raw_plot_count": 76,
        "complete_plot_count": 69,
        "richness_plot_counts_complete": {
            str(k): int(v)
            for k, v in retained["sowndiv"].value_counts().sort_index().items()
        },
        "test_target_mean": float(primary["observed"].mean()),
        "primary_split": "2011–2014 fit; 2015–2019 one-step-ahead temporal holdout; prior-year observed outcomes used as lag predictors.",
        "status": "Retrospective empirical benchmark; not a formal solution, causal estimate, or novel ecological discovery.",
        "requirements": {
            "python": "3.13",
            "numpy": np.__version__,
            "pandas": pd.__version__,
        },
    }
    (args.out / "summary.json").write_text(
        json.dumps(summaries, indent=2, allow_nan=False) + "\n"
    )
    # Plot two complementary views; no visual inference is used to select models.
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )
    fig, axs = plt.subplots(1, 2, figsize=(11, 4.3), layout="constrained")
    colors = {
        "persistence": "#8a95a5",
        "historical_plot_mean": "#c79849",
        "lag_block": "#516278",
        "lag_block_richness": "#178578",
    }
    labels = {
        "persistence": "Last year",
        "historical_plot_mean": "Plot mean (2011–14)",
        "lag_block": "Lag + block",
        "lag_block_richness": "Lag + block + richness",
    }
    ys = pd.DataFrame(yearly)
    for m in MODEL_COLS:
        a = ys.loc[ys.model == m]
        axs[0].plot(
            a.year, a.rmse, marker="o", color=colors[m], label=labels[m], linewidth=1.7
        )
    axs[0].set(
        xlabel="Held-out target year",
        ylabel="Forecast RMSE (g dry mass/m²/year)",
        xticks=TEST_YEARS,
        title="One year ahead, 69 continuing plots",
    )
    axs[0].legend(frameon=False, fontsize=8)
    rm = np.array([x["rmse"] for x in summaries["primary"]["models"]])
    axs[1].barh(range(len(MODEL_COLS)), rm, color=[colors[m] for m in MODEL_COLS])
    axs[1].set_yticks(range(len(MODEL_COLS)), [labels[m] for m in MODEL_COLS])
    axs[1].invert_yaxis()
    axs[1].set(
        xlabel="Pooled holdout RMSE (g dry mass/m²/year)",
        title="All 345 held-out plot-years",
    )
    for i, v in enumerate(rm):
        axs[1].text(v + 3, i, f"{v:.1f}", va="center", fontsize=9)
    axs[1].set_xlim(0, float(rm.max()) * 1.18)
    fig.suptitle(
        "Does richness improve forecasts beyond previous biomass?", fontsize=13
    )
    fig.savefig(args.out / "forecast_comparison.png", dpi=180)
    fig.savefig(args.out / "forecast_comparison.svg")
    plt.close(fig)
    print(
        json.dumps(
            {
                k: {
                    q: v
                    for q, v in s.items()
                    if q
                    in [
                        "n_train",
                        "n_test",
                        "models",
                        "relative_rmse_improvement_percent",
                        "relative_mae_improvement_percent",
                        "bootstrap",
                    ]
                }
                for k, s in summaries.items()
                if not k.startswith("_")
            },
            indent=2,
            allow_nan=False,
        )
    )


if __name__ == "__main__":
    main()
