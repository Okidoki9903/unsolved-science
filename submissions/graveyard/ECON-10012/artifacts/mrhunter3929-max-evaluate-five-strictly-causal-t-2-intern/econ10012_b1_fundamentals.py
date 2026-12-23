#!/usr/bin/env python3
"""
ECON-10012-B1: Reproducible evaluation of classic strictly-causal t-2
macroeconomic fundamentals on the frozen real exchange-rate disconnect benchmark.

Zero external dependencies (Python 3.10+ standard library only).

Benchmark (verbatim from ECON-10012-B1 spec audit):
  - Target: y_{i,t} = 100 * (log(E_{i,t}/E_{i,t-1}) + log(CPI_{US,t}/CPI_{US,t-1})
                             - log(CPI_{i,t}/CPI_{i,t-1}))
  - Development set:          AUS, CAN, GBR, JPN, target years 1998-2010 (n = 52)
  - Temporal holdout:         AUS, CAN, GBR, JPN, target years 2011-2024 (n = 56)
  - Geographic+time holdout:  CHE, NOR, NZL, SWE, target years 2011-2024 (n = 56)
  - Strict t-2 origin: every feature for target year t uses only data dated <= t-2.
  - Co-primary pass bar: BOTH RMSE and MAE <= 95% of the lower of {no_change,
    lagged_relative_gdp} separately in BOTH 56-cell holdouts.

Models evaluated (all fitted strictly on development n = 52, frozen for holdouts):
  0. no_change                    : y_hat = 0
  1. lagged_relative_gdp          : OLS on GDP_growth_{i,t-2} - GDP_growth_{US,t-2}
  2. lagged_inflation_diff        : OLS on pi_{i,t-2} - pi_{US,t-2}  (log CPI pct)
  3. lagged_current_account_diff  : OLS on CA/GDP_{i,t-2} - CA/GDP_{US,t-2}
  4. lagged_ppp_reversion_5y      : OLS on q_{i,t-2} - mean(q_{i,t-6..t-2})
  5. lagged_reer_momentum_2y      : OLS on q_{i,t-2} - q_{i,t-4}
  6. pooled_ridge_all_t2          : Ridge regression on standardized
                                    [gdp_diff, pi_diff, ca_diff, ppp_5y, mom_2y],
                                    with lambda chosen by leave-one-year-out CV
                                    strictly inside development years 1998-2010.

Also performs an adversarial origin-leakage check: corrupting all inputs dated
>= t-1 leaves every t-2 feature vector and prediction identically unchanged.

Usage:
  python econ10012_b1_fundamentals.py
"""
from __future__ import annotations

import hashlib
import json
import math
from statistics import mean, pstdev
from typing import Any
from urllib.request import urlopen

FX = "PA.NUS.FCRF"
CPI = "FP.CPI.TOTL"
GDP = "NY.GDP.MKTP.KD.ZG"
CA = "BN.CAB.XOKA.GD.ZS"
TRD = "NE.TRD.GNFS.ZS"

DEV = ("AUS", "CAN", "GBR", "JPN")
GEOGRAPHY = ("CHE", "NOR", "NZL", "SWE")
COUNTRIES = (*DEV, *GEOGRAPHY, "USA")


def fetch_indicator(code: str, start: int = 1992, end: int = 2024) -> tuple[str, dict[tuple[str, int, str], float]]:
    url = (
        f"https://api.worldbank.org/v2/country/{';'.join(COUNTRIES)}"
        f"/indicator/{code}?source=2&date={start}:{end}&format=json&per_page=1000&page=1"
    )
    panel: dict[tuple[str, int, str], float] = {}
    vintage = ""
    page = 1
    while True:
        purl = url.replace("page=1", f"page={page}")
        with urlopen(purl, timeout=45) as resp:
            meta, records = json.load(resp)
        vintage = meta.get("lastupdated", vintage)
        for row in records or []:
            val = row["value"]
            if val is None:
                continue
            key = (row["countryiso3code"], int(row["date"]), row["indicator"]["id"])
            if key in panel or not math.isfinite(val):
                raise ValueError(f"Invalid or duplicate WDI value: {key}")
            panel[key] = float(val)
        if page >= int(meta["pages"]):
            break
        page += 1
    return vintage, panel


def load_all_panels() -> tuple[dict[str, str], dict[tuple[str, int, str], float]]:
    vintages: dict[str, str] = {}
    merged: dict[tuple[str, int, str], float] = {}
    for code in (FX, CPI, GDP, CA, TRD):
        v, p = fetch_indicator(code, 1992, 2024)
        vintages[code] = v
        merged.update(p)
    return vintages, merged


def log_real_fx_level(panel: dict[tuple[str, int, str], float], country: str, year: int) -> float:
    """Cumulative log real exchange rate q_{i,s} = 100*(log E_{i,s} + log CPI_{US,s} - log CPI_{i,s})."""
    return 100.0 * (
        math.log(panel[country, year, FX])
        + math.log(panel["USA", year, CPI])
        - math.log(panel[country, year, CPI])
    )


def log_change(panel: dict[tuple[str, int, str], float], code: str, country: str, year: int) -> float:
    return 100.0 * math.log(panel[country, year, code] / panel[country, year - 1, code])


def build_features(
    panel: dict[tuple[str, int, str], float],
    countries: tuple[str, ...],
    first: int,
    last: int,
) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for c in countries:
        for t in range(first, last + 1):
            y = log_change(panel, FX, c, t) + log_change(panel, CPI, "USA", t) - log_change(panel, CPI, c, t)
            gdp_diff = panel[c, t - 2, GDP] - panel["USA", t - 2, GDP]
            pi_diff = log_change(panel, CPI, c, t - 2) - log_change(panel, CPI, "USA", t - 2)
            ca_diff = panel[c, t - 2, CA] - panel["USA", t - 2, CA]
            q_m2 = log_real_fx_level(panel, c, t - 2)
            q_bar_5y = mean(log_real_fx_level(panel, c, s) for s in range(t - 6, t - 1))
            ppp_5y = q_m2 - q_bar_5y
            mom_2y = q_m2 - log_real_fx_level(panel, c, t - 4)
            rows.append({
                "country": c,
                "year": t,
                "y": y,
                "gdp_diff": gdp_diff,
                "pi_diff": pi_diff,
                "ca_diff": ca_diff,
                "ppp_5y": ppp_5y,
                "mom_2y": mom_2y,
            })
    return rows


def fit_ols_1d(rows: list[dict[str, Any]], feat: str) -> tuple[float, float]:
    xs = [r[feat] for r in rows]
    ys = [r["y"] for r in rows]
    mx, my = mean(xs), mean(ys)
    denom = sum((x - mx) ** 2 for x in xs)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / denom
    return my - slope * mx, slope


def solve_linear_system(A: list[list[float]], b: list[float]) -> list[float]:
    """Gaussian elimination with partial pivoting (stdlib only)."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        if abs(M[col][col]) < 1e-14:
            raise ValueError("Singular linear system")
        div = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= div
        for r in range(n):
            if r != col:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def fit_ridge(
    rows: list[dict[str, Any]],
    feats: list[str],
    lam: float,
) -> tuple[float, list[float], list[float], list[float]]:
    p = len(feats)
    means = [mean(r[f] for r in rows) for f in feats]
    sds = [max(1e-9, pstdev(r[f] for r in rows)) for f in feats]
    y_mean = mean(r["y"] for r in rows)
    X = [[(r[f] - means[j]) / sds[j] for j, f in enumerate(feats)] for r in rows]
    yc = [r["y"] - y_mean for r in rows]
    XtX = [[sum(X[i][a] * X[i][b] for i in range(len(rows))) + (lam if a == b else 0.0) for b in range(p)] for a in range(p)]
    Xty = [sum(X[i][a] * yc[i] for i in range(len(rows))) for a in range(p)]
    beta = solve_linear_system(XtX, Xty)
    return y_mean, beta, means, sds


def predict_ridge(row: dict[str, Any], feats: list[str], model: tuple[float, list[float], list[float], list[float]]) -> float:
    y_mean, beta, means, sds = model
    return y_mean + sum(beta[j] * (row[feats[j]] - means[j]) / sds[j] for j in range(len(feats)))


def select_ridge_lambda_loyo(dev_rows: list[dict[str, Any]], feats: list[str]) -> tuple[float, dict[str, float]]:
    """Leave-one-year-out cross-validation strictly inside dev years 1998-2010."""
    years = sorted({r["year"] for r in dev_rows})
    grid = [0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 25.0, 50.0, 100.0, 250.0, 500.0, 1000.0]
    cv_rmse: dict[str, float] = {}
    best_lam = grid[0]
    best_err = float("inf")
    for lam in grid:
        sq = []
        for yr in years:
            tr = [r for r in dev_rows if r["year"] != yr]
            va = [r for r in dev_rows if r["year"] == yr]
            m = fit_ridge(tr, feats, lam)
            for r in va:
                sq.append((r["y"] - predict_ridge(r, feats, m)) ** 2)
        rmse = math.sqrt(mean(sq))
        cv_rmse[str(lam)] = round(rmse, 6)
        if rmse < best_err:
            best_err = rmse
            best_lam = lam
    return best_lam, cv_rmse


def score_errors(errors: list[float]) -> dict[str, Any]:
    return {
        "n": len(errors),
        "rmse_log_pct": round(math.sqrt(mean(e * e for e in errors)), 6),
        "mae_log_pct": round(mean(abs(e) for e in errors), 6),
    }


def origin_causality_test(panel: dict[tuple[str, int, str], float]) -> bool:
    """Corrupt all inputs dated >= t-1 and verify all t-2 features for target t are unchanged."""
    for c in ("AUS", "CHE"):
        t = 2018
        clean = build_features(panel, (c,), t, t)[0]
        corrupt = dict(panel)
        for (cc, yr, ind) in list(corrupt.keys()):
            if yr >= t - 1:
                corrupt[(cc, yr, ind)] = corrupt[(cc, yr, ind)] * 3.7 + 123.45
        # Only check feature keys (not target y)
        feat_keys = ("gdp_diff", "pi_diff", "ca_diff", "ppp_5y", "mom_2y")
        bad = build_features(corrupt, (c,), t, t)[0]
        for fk in feat_keys:
            if abs(clean[fk] - bad[fk]) != 0.0:
                raise AssertionError(f"Origin leak on {fk}: {clean[fk]} vs {bad[fk]}")
    return True


def main() -> int:
    vintages, panel = load_all_panels()
    assert origin_causality_test(panel)

    groups = {
        "development": build_features(panel, DEV, 1998, 2010),
        "time_holdout": build_features(panel, DEV, 2011, 2024),
        "country_and_time_holdout": build_features(panel, GEOGRAPHY, 2011, 2024),
    }
    assert len(groups["development"]) == 52
    assert len(groups["time_holdout"]) == 56
    assert len(groups["country_and_time_holdout"]) == 56

    dev = groups["development"]
    one_d_feats = {
        "lagged_relative_gdp": "gdp_diff",
        "lagged_inflation_diff": "pi_diff",
        "lagged_current_account_diff": "ca_diff",
        "lagged_ppp_reversion_5y": "ppp_5y",
        "lagged_reer_momentum_2y": "mom_2y",
    }
    fits_1d = {name: fit_ols_1d(dev, fk) for name, fk in one_d_feats.items()}

    all_feats = ["gdp_diff", "pi_diff", "ca_diff", "ppp_5y", "mom_2y"]
    best_lam, cv_rmse = select_ridge_lambda_loyo(dev, all_feats)
    ridge_model = fit_ridge(dev, all_feats, best_lam)

    def predict_all(row: dict[str, Any]) -> dict[str, float]:
        out = {"no_change": 0.0}
        for name, fk in one_d_feats.items():
            a, b = fits_1d[name]
            out[name] = a + b * row[fk]
        out["pooled_ridge_all_t2"] = predict_ridge(row, all_feats, ridge_model)
        return out

    model_names = ["no_change", *one_d_feats.keys(), "pooled_ridge_all_t2"]
    results: dict[str, Any] = {}
    pass_flags: dict[str, dict[str, Any]] = {}

    for gname, rows in groups.items():
        g_res = {}
        for mn in model_names:
            errs = [r["y"] - predict_all(r)[mn] for r in rows]
            g_res[mn] = score_errors(errs)
        results[gname] = g_res

    # Evaluate strict ECON-10012-B1 co-primary pass bar (<= 0.95 of best baseline on BOTH holdouts)
    for mn in model_names:
        if mn in ("no_change", "lagged_relative_gdp"):
            continue
        ok_both = True
        detail = {}
        for hname in ("time_holdout", "country_and_time_holdout"):
            base_rmse = min(results[hname]["no_change"]["rmse_log_pct"], results[hname]["lagged_relative_gdp"]["rmse_log_pct"])
            base_mae = min(results[hname]["no_change"]["mae_log_pct"], results[hname]["lagged_relative_gdp"]["mae_log_pct"])
            rr = results[hname][mn]["rmse_log_pct"] / base_rmse
            rm = results[hname][mn]["mae_log_pct"] / base_mae
            passed = (rr <= 0.95) and (rm <= 0.95)
            ok_both = ok_both and passed
            detail[hname] = {"rel_rmse_vs_best_baseline": round(rr, 4), "rel_mae_vs_best_baseline": round(rm, 4), "passes_95pct": passed}
        pass_flags[mn] = {"passes_both_holdouts": ok_both, "detail": detail}

    # Per-country breakdown for best-performing candidate (pooled_ridge_all_t2) and no_change
    per_country = {}
    for hname in ("time_holdout", "country_and_time_holdout"):
        c_out = {}
        cs = sorted({r["country"] for r in groups[hname]})
        for cc in cs:
            sub = [r for r in groups[hname] if r["country"] == cc]
            nc = score_errors([r["y"] for r in sub])
            rg = score_errors([r["y"] - predict_all(r)["pooled_ridge_all_t2"] for r in sub])
            ca = score_errors([r["y"] - predict_all(r)["lagged_current_account_diff"] for r in sub])
            pp = score_errors([r["y"] - predict_all(r)["lagged_ppp_reversion_5y"] for r in sub])
            c_out[cc] = {"no_change": nc, "pooled_ridge_all_t2": rg, "ca_diff": ca, "ppp_5y": pp}
        per_country[hname] = c_out

    normalized = [[*k, v] for k, v in sorted(panel.items())]
    sha = hashlib.sha256(json.dumps(normalized, separators=(",", ":"), allow_nan=False).encode()).hexdigest()

    report = {
        "problem_id": "ECON-10012",
        "benchmark_id": "ECON-10012-B1",
        "origin_causality_test_passed": True,
        "wdi_lastupdated": vintages,
        "normalized_input_sha256": sha,
        "ols_fits_dev": {k: [round(v[0], 6), round(v[1], 6)] for k, v in fits_1d.items()},
        "ridge_loyo_selected_lambda": best_lam,
        "ridge_loyo_cv_rmse": cv_rmse,
        "ridge_beta_standardized": [round(b, 6) for b in ridge_model[1]],
        "metrics_by_split": results,
        "b1_pass_evaluation": pass_flags,
        "any_model_passes_b1": any(v["passes_both_holdouts"] for v in pass_flags.values()),
        "per_country_holdouts": per_country,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
