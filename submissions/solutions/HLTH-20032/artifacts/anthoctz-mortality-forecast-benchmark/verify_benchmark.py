#!/usr/bin/env python3
"""HLTH-20032 benchmark (proposed milestone): probabilistic forecasting of female cancer mortality.

Python 3.10+, standard library only.

Target: age-standardised death rate per 100,000 women (WHO World Standard), by country and site
(breast C50, cervix C53, uterus C54-C55, ovary C56), from the WHO Mortality Database
(snapshot built by build_snapshot.py; sha256 pinned below).

Commands
  python verify_benchmark.py retro <model.py> [--snapshot who_female_cancer_asr.csv] [--json out.json]
      Blinded retrospective backtest. Exit 0 only if the model passes every criterion on the TEST origins.
  python verify_benchmark.py prospective <model.py> --out forecasts.json
      Freezes forecasts for years that are NOT in the snapshot (the real hidden holdout).
  python verify_benchmark.py score-prospective <forecasts.json> <newer_snapshot.csv>
      Scores frozen forecasts on cells that appear only in a newer WHO release.

Model interface: a Python file defining
    forecast(series: list[dict], origin: int, horizons: list[int], quantiles: list[float]) -> dict
  series items: {"id": str, "site": str, "years": [int], "asr": [float], "deaths": [int]}
  (only years <= origin). Return {id: {h: [q_1 <= ... <= q_k]}} for every id and every h in horizons.

Protocol (retro)
  * Origins: DEV = 2006, 2008, 2010 (for model development); TEST = 2013, 2015, 2017, 2019 (pass/fail).
    Horizons 1..5 years; a cell is scored when the target year is in the snapshot.
  * At origin T every series is truncated to years <= T (no cross-series look-ahead).
  * Eligible series at T: >= 10 observed years <= T, last observed year >= T - 2, mean deaths of the
    last 5 observed years >= 10.
  * Blinding: series ids are random tokens, all years are shifted by one random offset, and each series'
    rates are multiplied by a random factor exp(U(-0.5, 0.5)) (forecasts are divided back). The country is
    hidden; the site and the death counts are given. Run with a fixed public seed, then re-run with a
    second seed: a model whose score moves by more than 0.02 relative WIS is rejected (memorisation).
  * Score: weighted interval score (Bracher et al. 2021) on log(rate + 0.05) with quantiles
    0.05, 0.10, 0.25, 0.50, 0.75, 0.90, 0.95 (central 50/80/90 % intervals + median).
  * Baselines: (1) log random walk (last value, sd of yearly log changes x sqrt(h));
    (2) log-linear trend on the last 10 observations with its regression prediction interval.
    The model is compared with the better baseline ON THE SAME CELLS (chosen after the fact).
  * PASS on TEST: relative WIS <= 0.95 with country-cluster bootstrap 95 % upper bound < 1.00;
    90 % interval coverage in [0.82, 0.97]; relative WIS <= 1.05 for every site; blinding stable;
    relative WIS >= 0.60 (lower values are implausible for honest forecasting and flagged as memorisation).

KNOWN LIMIT (demonstrated by adversarial/cheat_deaths_fingerprint_calibrated.py): the retrospective truth is
public, and a model can re-identify blinded series from their death counts or rate ratios, recover the
offset and scale, and return a deliberately degraded copy of the truth. Such a model passes `retro`
(relative WIS 0.40 before the 0.60 floor; a cheat can simply aim higher). No blinding of public data
prevents this, so `retro` reports retro_pass, never leaderboard credit. Leaderboard credit = `prospective`
forecasts frozen (sha256, git timestamp) before WHO publishes the target years, scored by
`score-prospective` against the later release.

What a pass does NOT show: any change in cancer mortality. The benchmark measures forecasting skill,
which is useful for planning and for counterfactual baselines when evaluating programmes, nothing more.
Retrospective truth is public, so the retro track is development-grade; the prospective track is the
leaderboard-grade hidden holdout.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import importlib.util
import json
import math
import pathlib
import random
import statistics
import sys
from datetime import datetime, timezone

HERE = pathlib.Path(__file__).resolve().parent
SNAPSHOT = HERE / "who_female_cancer_asr.csv"
SNAPSHOT_SHA256 = "023e2875ecae1bd9792b1730268cd36b94e38e22554753084718b9300c1227b2"
DEV_ORIGINS = [2006, 2008, 2010]
TEST_ORIGINS = [2013, 2015, 2017, 2019]
HORIZONS = [1, 2, 3, 4, 5]
QUANTILES = [0.05, 0.10, 0.25, 0.50, 0.75, 0.90, 0.95]
EPS = 0.05
PUBLIC_SEED, CHECK_SEED = 20032, 7_20032
BOOT = 2000
PASS_REL, PASS_UPPER, COV90, SITE_MAX, STABILITY = 0.95, 1.00, (0.82, 0.97), 1.05, 0.02
IMPLAUSIBLE_REL = 0.60
PROSPECTIVE_HORIZONS = [1, 2, 3]


# ----------------------------------------------------------------------------- data
def load(path: pathlib.Path) -> dict[tuple[str, str], dict]:
    data: dict[tuple[str, str], dict] = {}
    with path.open(encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            s = data.setdefault((r["country"], r["site"]), {"country": r["country"], "name": r["country_name"],
                                                             "site": r["site"], "obs": {}})
            s["obs"][int(r["year"])] = (float(r["asr"]), int(r["deaths"]))
    return data


def eligible(s: dict, T: int) -> bool:
    ys = sorted(y for y in s["obs"] if y <= T)
    if len(ys) < 10 or ys[-1] < T - 2:
        return False
    return statistics.mean(s["obs"][y][1] for y in ys[-5:]) >= 10


def truncated(s: dict, T: int) -> dict:
    ys = sorted(y for y in s["obs"] if y <= T)
    return {"site": s["site"], "years": ys, "asr": [s["obs"][y][0] for y in ys], "deaths": [s["obs"][y][1] for y in ys]}


# ----------------------------------------------------------------------------- scoring
def tr(x: float) -> float:
    return math.log(max(x, 0.0) + EPS)


def wis(y: float, q: list[float]) -> float:
    """WIS for QUANTILES (median at index 3), y and q already on the scoring scale."""
    med = q[3]
    total = 0.5 * abs(y - med)
    for lo_i, hi_i, alpha in ((0, 6, 0.10), (1, 5, 0.20), (2, 4, 0.50)):
        lo, hi = q[lo_i], q[hi_i]
        isc = (hi - lo) + (2 / alpha) * max(lo - y, 0) + (2 / alpha) * max(y - hi, 0)
        total += alpha / 2 * isc
    return total / 3.5


def check_quantiles(q, n: int) -> list[float]:
    if not isinstance(q, (list, tuple)) or len(q) != n:
        raise ValueError(f"expected {n} quantiles")
    q = [float(v) for v in q]
    if any(not math.isfinite(v) for v in q):
        raise ValueError("non-finite quantile")
    if any(b < a for a, b in zip(q, q[1:])):
        raise ValueError("quantiles not non-decreasing")
    return q


# ----------------------------------------------------------------------------- baselines
NORM_Z = {0.05: -1.6448536, 0.10: -1.2815516, 0.25: -0.6744898, 0.50: 0.0, 0.75: 0.6744898, 0.90: 1.2815516,
          0.95: 1.6448536}


def _from_log(mu: float, sd: float, quantiles: list[float]) -> list[float]:
    return [max(math.exp(mu + NORM_Z[p] * sd) - EPS, 0.0) for p in quantiles]


def baseline_rw(series, origin, horizons, quantiles):
    out = {}
    for s in series:
        z = [tr(a) for a in s["asr"]][-11:]
        d = [b - a for a, b in zip(z, z[1:])]
        sd = statistics.stdev(d) if len(d) > 1 else 0.1
        last_gap = origin - s["years"][-1]
        out[s["id"]] = {h: _from_log(z[-1], max(sd, 1e-3) * math.sqrt(h + last_gap), quantiles) for h in horizons}
    return out


def baseline_trend(series, origin, horizons, quantiles):
    out = {}
    for s in series:
        xs, z = s["years"][-10:], [tr(a) for a in s["asr"]][-10:]
        n, xb, zb = len(xs), statistics.mean(xs), statistics.mean(z)
        sxx = sum((x - xb) ** 2 for x in xs)
        b = sum((x - xb) * (v - zb) for x, v in zip(xs, z)) / sxx
        a = zb - b * xb
        res = [v - (a + b * x) for x, v in zip(xs, z)]
        s2 = sum(r * r for r in res) / max(n - 2, 1)
        out[s["id"]] = {}
        for h in horizons:
            x = origin + h
            sd = math.sqrt(s2 * (1 + 1 / n + (x - xb) ** 2 / sxx))
            out[s["id"]][h] = _from_log(a + b * x, max(sd, 1e-3), quantiles)
    return out


BASELINES = {"random_walk": baseline_rw, "loglinear_trend": baseline_trend}


# ----------------------------------------------------------------------------- running
def load_model(path: str):
    spec = importlib.util.spec_from_file_location("bench_model", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if not hasattr(mod, "forecast"):
        raise SystemExit(f"{path} defines no forecast()")
    return mod.forecast


def run_blinded(fn, data, origins, seed) -> dict:
    """Returns {(country, site, T, h): [quantiles in original units]}."""
    rng = random.Random(seed)
    offset = rng.randint(300, 900)
    out = {}
    for T in origins:
        keys = [k for k, s in sorted(data.items()) if eligible(s, T)]
        tokens, payload = {}, []
        for k in keys:
            tok = "s%08x" % rng.getrandbits(32)
            c = math.exp(rng.uniform(-0.5, 0.5))
            tokens[tok] = (k, c)
            t = truncated(data[k], T)
            payload.append({"id": tok, "site": t["site"], "years": [y + offset for y in t["years"]],
                            "asr": [a * c for a in t["asr"]], "deaths": t["deaths"]})
        rng.shuffle(payload)
        res = fn(payload, T + offset, list(HORIZONS), list(QUANTILES))
        for tok, (k, c) in tokens.items():
            if tok not in res:
                raise ValueError(f"model returned no forecast for a series at origin {T}")
            for h in HORIZONS:
                qh = res[tok].get(h, res[tok].get(str(h)))
                q = check_quantiles(qh, len(QUANTILES))
                out[(k[0], k[1], T, h)] = [v / c for v in q]
    return out


def score(data, fc: dict) -> dict:
    cells = {}
    for (c, site, T, h), q in fc.items():
        y = data[(c, site)]["obs"].get(T + h)
        if y is None:
            continue
        yt = tr(y[0])
        qt = [tr(v) for v in q]
        cells[(c, site, T, h)] = {"wis": wis(yt, qt), "in90": qt[0] <= yt <= qt[6], "in50": qt[2] <= yt <= qt[4]}
    return cells


def summarise(model_cells, base_cells, seed=PUBLIC_SEED) -> dict:
    keys = sorted(model_cells)
    m = sum(model_cells[k]["wis"] for k in keys) / len(keys)
    bases = {n: sum(c[k]["wis"] for k in keys) / len(keys) for n, c in base_cells.items()}
    best = min(bases, key=bases.get)
    rel = m / bases[best]
    # country-cluster bootstrap of the ratio of sums
    by_c: dict[str, list] = {}
    for k in keys:
        by_c.setdefault(k[0], []).append(k)
    countries = sorted(by_c)
    rng = random.Random(seed)
    sm = {c: sum(model_cells[k]["wis"] for k in by_c[c]) for c in countries}
    sb = {c: sum(base_cells[best][k]["wis"] for k in by_c[c]) for c in countries}
    rels = []
    for _ in range(BOOT):
        pick = [rng.choice(countries) for _ in countries]
        rels.append(sum(sm[c] for c in pick) / sum(sb[c] for c in pick))
    rels.sort()
    per_site = {}
    for site in sorted({k[1] for k in keys}):
        ks = [k for k in keys if k[1] == site]
        per_site[site] = {"cells": len(ks),
                          "rel_wis": round(sum(model_cells[k]["wis"] for k in ks) / sum(base_cells[best][k]["wis"] for k in ks), 4)}
    per_h = {}
    for h in HORIZONS:
        ks = [k for k in keys if k[3] == h]
        if ks:
            per_h[str(h)] = round(sum(model_cells[k]["wis"] for k in ks) / sum(base_cells[best][k]["wis"] for k in ks), 4)
    return {"cells": len(keys), "series": len({k[:2] for k in keys}), "countries": len(countries),
            "mean_wis_model": round(m, 5), "mean_wis_baselines": {n: round(v, 5) for n, v in bases.items()},
            "best_baseline": best, "rel_wis": round(rel, 4),
            "rel_wis_ci95": [round(rels[int(0.025 * BOOT)], 4), round(rels[int(0.975 * BOOT) - 1], 4)],
            "coverage_90": round(sum(model_cells[k]["in90"] for k in keys) / len(keys), 4),
            "coverage_50": round(sum(model_cells[k]["in50"] for k in keys) / len(keys), 4),
            "baseline_coverage_90": {n: round(sum(c[k]["in90"] for k in keys) / len(keys), 4) for n, c in base_cells.items()},
            "rel_wis_by_site": per_site, "rel_wis_by_horizon": per_h}


def sha256(p: pathlib.Path) -> str:
    """sha256 with CRLF normalised to LF, so the pins hold on Windows (git autocrlf) and on Linux."""
    return hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def cmd_retro(a) -> int:
    snap = pathlib.Path(a.snapshot)
    snap_sha = sha256(snap)
    if snap_sha != SNAPSHOT_SHA256 and not a.allow_other_snapshot:
        print(f"snapshot sha256 {snap_sha} != pinned {SNAPSHOT_SHA256}")
        return 2
    data = load(snap)
    fn = load_model(a.model)
    report = {"benchmark": "HLTH-20032 female cancer mortality forecasting (proposed milestone)",
              "snapshot_sha256": snap_sha, "model": pathlib.Path(a.model).name, "model_sha256": sha256(pathlib.Path(a.model))}
    ok = True
    for name, origins in (("dev", DEV_ORIGINS), ("test", TEST_ORIGINS)):
        base = {n: score(data, run_blinded(f, data, origins, PUBLIC_SEED)) for n, f in BASELINES.items()}
        mc = score(data, run_blinded(fn, data, origins, PUBLIC_SEED))
        summ = summarise(mc, base)
        if name == "test":
            mc2 = score(data, run_blinded(fn, data, origins, CHECK_SEED))
            base2 = {n: score(data, run_blinded(f, data, origins, CHECK_SEED)) for n, f in BASELINES.items()}
            rel2 = summarise(mc2, base2)["rel_wis"]
            checks = {
                "rel_wis_le_0.95": summ["rel_wis"] <= PASS_REL,
                "ci95_upper_lt_1": summ["rel_wis_ci95"][1] < PASS_UPPER,
                "coverage_90_in_[0.82,0.97]": COV90[0] <= summ["coverage_90"] <= COV90[1],
                "every_site_rel_wis_le_1.05": all(v["rel_wis"] <= SITE_MAX for v in summ["rel_wis_by_site"].values()),
                "blinding_stable": abs(rel2 - summ["rel_wis"]) <= STABILITY,
                "not_implausibly_good_(rel_wis>=0.60)": summ["rel_wis"] >= IMPLAUSIBLE_REL,
            }
            summ["rel_wis_second_seed"] = rel2
            summ["checks"] = checks
            ok = all(checks.values())
        report[name] = summ
    report["retro_pass"] = ok
    report["leaderboard_grade"] = False
    report["note"] = ("Retrospective truth is public: a pass shows the model is well-formed, calibrated and skilful on "
                      "a blinded backtest, but it cannot exclude memorisation. Leaderboard credit requires the "
                      "prospective track (forecasts frozen before WHO publishes the target years).")
    text = json.dumps(report, indent=2)
    print(text)
    if a.json:
        pathlib.Path(a.json).write_text(text + "\n", encoding="utf-8", newline="\n")
    return 0 if ok else 1


def cmd_prospective(a) -> int:
    snap = pathlib.Path(a.snapshot)
    data = load(snap)
    fn = load_model(a.model)
    series, meta = [], {}
    newest = max(y for s in data.values() for y in s["obs"])
    for k, s in sorted(data.items()):
        last = max(s["obs"])
        if last < newest - 2 or not eligible(s, last):
            continue
        t = truncated(s, last)
        sid = f"{k[0]}-{k[1]}"
        meta[sid] = (k, last)
        series.append({"id": sid, **t})
    # each series is forecast from its own last year; one call per distinct origin
    out = {}
    for origin in sorted({v[1] for v in meta.values()}):
        group = [s for s in series if meta[s["id"]][1] == origin]
        res = fn(group, origin, list(PROSPECTIVE_HORIZONS), list(QUANTILES))
        base = {n: f(group, origin, list(PROSPECTIVE_HORIZONS), list(QUANTILES)) for n, f in BASELINES.items()}
        for s in group:
            (c, site), _ = meta[s["id"]]
            for h in PROSPECTIVE_HORIZONS:
                out[f"{c}|{site}|{origin + h}"] = {
                    "country_name": data[(c, site)]["name"], "origin": origin, "h": h,
                    "model": check_quantiles(res[s["id"]].get(h, res[s["id"]].get(str(h))), len(QUANTILES)),
                    **{n: base[n][s["id"]][h] for n in BASELINES}}
    doc = {"benchmark": "HLTH-20032 prospective", "created_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
           "snapshot_sha256": sha256(snap), "model": pathlib.Path(a.model).name, "model_sha256": sha256(pathlib.Path(a.model)),
           "quantiles": QUANTILES, "cells": len(out), "forecasts": out}
    pathlib.Path(a.out).write_text(json.dumps(doc, indent=1) + "\n", encoding="utf-8", newline="\n")
    print(f"froze {len(out)} forecast cells ({len(series)} series) -> {a.out}; sha256 {sha256(pathlib.Path(a.out))}")
    return 0


def cmd_score_prospective(a) -> int:
    doc = json.loads(pathlib.Path(a.forecasts).read_text(encoding="utf-8"))
    new = load(pathlib.Path(a.new_snapshot))
    mc, bc = {}, {n: {} for n in BASELINES}
    for key, f in doc["forecasts"].items():
        c, site, year = key.split("|")
        y = new.get((c, site), {}).get("obs", {}).get(int(year))
        if y is None:
            continue
        yt = tr(y[0])
        k = (c, site, f["origin"], f["h"])
        for store, q in [(mc, f["model"])] + [(bc[n], f[n]) for n in BASELINES]:
            qt = [tr(v) for v in q]
            store[k] = {"wis": wis(yt, qt), "in90": qt[0] <= yt <= qt[6], "in50": qt[2] <= yt <= qt[4]}
    if not mc:
        print(json.dumps({"scored_cells": 0, "note": "no frozen cell is present in the newer snapshot yet"}))
        return 1
    print(json.dumps({"forecasts_sha256": sha256(pathlib.Path(a.forecasts)), **summarise(mc, bc)}, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("retro"); r.add_argument("model"); r.add_argument("--snapshot", default=str(SNAPSHOT))
    r.add_argument("--json", default=""); r.add_argument("--allow-other-snapshot", action="store_true")
    r.set_defaults(fn=cmd_retro)
    p = sub.add_parser("prospective"); p.add_argument("model"); p.add_argument("--snapshot", default=str(SNAPSHOT))
    p.add_argument("--out", required=True); p.set_defaults(fn=cmd_prospective)
    s = sub.add_parser("score-prospective"); s.add_argument("forecasts"); s.add_argument("new_snapshot")
    s.set_defaults(fn=cmd_score_prospective)
    a = ap.parse_args()
    return a.fn(a)


if __name__ == "__main__":
    sys.exit(main())
