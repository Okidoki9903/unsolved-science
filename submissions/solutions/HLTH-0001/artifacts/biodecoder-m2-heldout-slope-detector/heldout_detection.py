#!/usr/bin/env python3
"""
HLTH-0001.M2 follow-up: held-out calibration of a causal surge detector on the
published multi-country delay-triangle generator (upstream_m2.py, unmodified copy of
submissions/solutions/HLTH-0001/artifacts/jakeybakeypants-hlth-0001-m2-causal-nowcast.py).

Protocol (fixes the gap filed in ihatesas-m2-detection-power):
  * calibration seeds 1..20, evaluation seeds 1001..1040 (disjoint, fixed in code)
  * detector family + threshold chosen ONLY on calibration seeds, so that the
    per-week FPR on calibration non-surge weeks is <= 5%
  * report on evaluation seeds: per-week FPR, per-week recall, episode detection
    rate, detection latency (weeks after labelled onset), Wilson 95% CIs
  * report nowcast WIS / 90% coverage on evaluation seeds
Model only ever sees up.as_of_triangle(full_tri, t).
Stdlib only. Usage: python heldout_detection.py [dev_payload_out.json] > heldout_report.json
"""
from __future__ import annotations
import json, math, random, sys
from pathlib import Path
_here = Path(__file__).resolve().parent
sys.path.insert(0, str(_here))
try:
    import upstream_m2 as up  # local copy of the merged M2 generator
except ImportError:            # in the repo: the merged artifact sits one folder up
    import importlib.util as _ilu
    _p = _here.parent / "jakeybakeypants-hlth-0001-m2-causal-nowcast.py"
    _spec = _ilu.spec_from_file_location("upstream_m2", _p)
    up = _ilu.module_from_spec(_spec); _spec.loader.exec_module(up)

T, WARMUP, D = 36, 10, 4
CAL_SEEDS = list(range(1, 21))
EVAL_SEEDS = list(range(1001, 1041))
FPR_TARGET = 0.05

SPECS = [
    ("A_single_wave", "single_wave", [0.46, 0.28, 0.14, 0.08, 0.04], 0.0, {16, 26}),
    ("B_double_wave", "double_wave", [0.42, 0.30, 0.16, 0.08, 0.04], 0.05, {20}),
    ("C_endemic_null", "endemic_null", [0.45, 0.27, 0.15, 0.08, 0.05], 0.0, {14, 22, 30}),
    ("D_drifting_delay", "drifting_surge", [0.50, 0.26, 0.13, 0.07, 0.04], 0.18, {18}),
    ("E_low_count", "low_count_wave", [0.40, 0.30, 0.16, 0.09, 0.05], 0.04, {24}),
]

def means_and_labels(regime):
    m, lab = [], []
    for s in range(T):
        if regime == "single_wave":
            mu = 80 + 240 * math.exp(-0.5 * ((s - 22) / 4.2) ** 2); sg = 16 <= s <= 23
        elif regime == "double_wave":
            mu = 70 + 170 * math.exp(-0.5 * ((s - 15) / 3.2) ** 2) + 210 * math.exp(-0.5 * ((s - 28) / 3.5) ** 2)
            sg = (11 <= s <= 16) or (24 <= s <= 29)
        elif regime == "endemic_null":
            mu = 150 + 12 * math.sin(2 * math.pi * s / 12); sg = False
        elif regime == "drifting_surge":
            mu = 95 + 280 * math.exp(-0.5 * ((s - 25) / 3.8) ** 2); sg = 19 <= s <= 26
        else:
            mu = 35 + 85 * math.exp(-0.5 * ((s - 21) / 4.0) ** 2); sg = 16 <= s <= 22
        m.append(mu); lab.append(sg)
    return m, lab

def generate(seed):
    """Same draw order as upstream run_multicountry_benchmark, so seed 20261129 reproduces it."""
    rng = random.Random(seed)
    out = []
    for name, regime, dp, drift, hol in SPECS:
        m, lab = means_and_labels(regime)
        y = [up.negbin_sample(rng, mu, dispersion_k=35.0) for mu in m]
        tri = up.build_reporting_triangle(rng, y, dp, drift_rate=drift, holiday_weeks=hol)
        out.append((name, y, tri, lab))
    return out

# ------------------------------------------------------------------ nowcaster
def dev_factors(obs, t, decay=0.80):
    """Recency-weighted chain-ladder development factors f_d (cum lag d -> d+1) and their
    weighted log-variance, from rows where lag d+1 is already observed."""
    f, lv = [], []
    for d in range(D):
        num = den = 0.0; logs = []
        for s in range(t - d):
            cd = sum(obs[s][:d + 1]); cn = cd + obs[s][d + 1]
            if cd <= 0: continue
            w = decay ** (t - 1 - d - s)
            num += w * cn; den += w * cd; logs.append((math.log(cn / cd), w * cd))
        fd = min(4.0, max(1.0, num / den)) if den > 0 else 1.3
        if len(logs) >= 3:
            sw = sum(w for _, w in logs); mu = math.log(fd)
            v = sum(w * (l - mu) ** 2 for l, w in logs) / sw
        else:
            v = 0.02
        f.append(fd); lv.append(v)
    return f, lv

def nowcast_rows(obs, t, decay=0.80):
    """Nowcast eventual totals for rows t-D..t. Returns {s: (mean, sd_log)}."""
    f, lv = dev_factors(obs, t, decay)
    res = {}
    for s in range(max(0, t - D), t + 1):
        k = t - s                          # highest observed lag
        c = sum(v for v in obs[s][:k + 1] if v is not None)
        mult = 1.0; var_log = 0.0
        for d in range(k, D):
            mult *= f[d]; var_log += lv[d]
        mean = max(1.0, c * mult)
        # sampling noise of observed partial count (Poisson-ish, scaled by completeness)
        var_log += 1.0 / max(1.0, c)      # Poisson sampling noise of the observed partial count
        res[s] = (mean, math.sqrt(var_log))
    return res, f

def mature(obs, t, s):
    return float(sum(v for v in obs[s] if v is not None))

def predictive_quantiles(obs, t, decay=0.80):
    rows, f = nowcast_rows(obs, t, decay)
    mean, sdl = rows[t]
    # empirical calibration of log error on rows that were nowcast-at-lag-0 and are now complete
    errs = []
    # Fit residual inflation causally: compare lag-0 nowcast of completed rows with their totals
    f_all = f
    mult0 = math.prod(f_all)
    for s in range(max(0, t - D - 10), t - D + 1):
        c0 = obs[s][0]; tot = mature(obs, t, s)
        if c0 > 0 and tot > 0:
            errs.append(math.log(tot / (c0 * mult0)))
    emp = math.sqrt(sum(e * e for e in errs) / len(errs)) if len(errs) >= 4 else 0.15
    sd = math.sqrt(sdl ** 2 + emp ** 2) * 1.0
    # blend with damped trend prior from t-1, t-2 nowcasts (precision weighted on log scale)
    if t - 2 in rows:
        m1, s1 = rows[t - 1]; m2, s2 = rows[t - 2]
        g = max(-0.4, min(0.4, math.log(m1 / m2)))
        prior = math.log(m1) + 0.7 * g; psd = math.sqrt(s1 ** 2 + 0.15 ** 2 + 0.5 * (s1 ** 2 + s2 ** 2))
        w = (1 / sd ** 2) / (1 / sd ** 2 + 1 / psd ** 2)
        lm = w * math.log(mean) + (1 - w) * prior
        sd = math.sqrt(1 / (1 / sd ** 2 + 1 / psd ** 2))
    else:
        lm = math.log(mean)
    Z = {"q05": -1.6449, "q25": -0.6745, "median": 0.0, "q75": 0.6745, "q95": 1.6449}
    # add Poisson/NegBin count noise on top of log-normal for the total
    q = {}
    for k, z in Z.items():
        q[k] = math.exp(lm + z * sd)
    q["q95"] = max(q["q95"], q["q75"] + 1.0)
    return {k: round(v, 2) for k, v in q.items()}, rows

# ------------------------------------------------------------------ detectors
def detector_stats(obs, t, decay=0.80):
    rows, f = nowcast_rows(obs, t, decay)
    # also need rows older than t-D: use matured totals (tiny sd)
    def row(s):
        if s in rows: return rows[s]
        m = max(1.0, mature(obs, t, s)); return (m, math.sqrt(1.0 / m))
    out = {}
    for W in (3, 4, 5, 6):
        xs = list(range(t - W + 1, t + 1))
        ys = [math.log(row(s)[0]) for s in xs]
        ws = [1.0 / (row(s)[1] ** 2 + 0.06 ** 2) for s in xs]   # 0.06: NegBin(k=35) process sd floor ~ 1/sqrt(35)
        sw = sum(ws); mx = sum(w * x for w, x in zip(ws, xs)) / sw; my = sum(w * y for w, y in zip(ws, ys)) / sw
        sxx = sum(w * (x - mx) ** 2 for w, x in zip(ws, xs))
        b = sum(w * (x - mx) * (y - my) for w, x, y in zip(ws, xs, ys)) / sxx
        out[f"slope_z_W{W}"] = b / math.sqrt(1.0 / sxx)
        out[f"slope_W{W}"] = b
    return out

# ------------------------------------------------------------------ evaluation
def wis(y, q):
    return up.wis(y, q)

def run(seeds, with_upstream=True):
    recs = []
    for seed in seeds:
        for name, y, tri, lab in generate(seed):
            for t in range(WARMUP, T):
                obs = up.as_of_triangle(tri, t)
                q, _ = predictive_quantiles(obs, t)
                st = detector_stats(obs, t)
                if with_upstream:
                    p = up.causal_nowcast_as_of(obs)
                    st["upstream_surge_z"] = p["surge_z"]
                    up_q = {k: p[k] for k in ("q05", "q25", "median", "q75", "q95")}
                else:
                    up_q = None
                recs.append(dict(seed=seed, country=name, t=t, y=y[t], surge=lab[t], q=q, up_q=up_q, st=st))
    return recs

def wilson(k, n, z=1.96):
    if n == 0: return (None, None)
    p = k / n; d = 1 + z * z / n; c = p + z * z / (2 * n); h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return (round((c - h) / d, 4), round((c + h) / d, 4))

def threshold_for_fpr(recs, key, target):
    neg = sorted((r["st"][key] for r in recs if not r["surge"]), reverse=True)
    k = int(math.floor(target * len(neg)))       # allow at most k false alarms
    # threshold strictly above the (k+1)-th largest negative score
    return neg[k] + 1e-9 if k < len(neg) else -1e9

def episodes(recs_country):
    """Contiguous labelled surge windows inside the evaluated range."""
    eps, cur = [], None
    for r in recs_country:
        if r["surge"] and cur is None: cur = [r["t"], r["t"]]
        elif r["surge"]: cur[1] = r["t"]
        elif cur is not None: eps.append(tuple(cur)); cur = None
    if cur: eps.append(tuple(cur))
    return eps

def score_detector(recs, key, thr):
    fp = neg = tp = pos = 0
    lat, missed, n_eps = [], 0, 0
    groups = {}
    for r in recs: groups.setdefault((r["seed"], r["country"]), []).append(r)
    for g in groups.values():
        g.sort(key=lambda r: r["t"])
        alarm = {r["t"]: r["st"][key] >= thr for r in g}
        for r in g:
            if r["surge"]: pos += 1; tp += alarm[r["t"]]
            else: neg += 1; fp += alarm[r["t"]]
        for a, b in episodes(g):
            n_eps += 1
            hit = [t for t in range(a, b + 1) if alarm[t]]
            if hit: lat.append(hit[0] - a)
            else: missed += 1
    lat.sort()
    pct = lambda p: lat[min(len(lat) - 1, int(math.ceil(p * len(lat))) - 1)] if lat else None
    return {"threshold": round(thr, 4), "fpr_week": round(fp / neg, 4) if neg else None, "fpr_wilson95": wilson(fp, neg),
            "false_alarms": fp, "non_surge_weeks": neg,
            "recall_week": round(tp / pos, 4) if pos else None, "recall_wilson95": wilson(tp, pos), "surge_weeks": pos,
            "episodes": n_eps, "episodes_detected": n_eps - missed,
            "episode_detection_rate": round((n_eps - missed) / n_eps, 4) if n_eps else None,
            "latency_weeks_median": pct(0.5), "latency_weeks_p90": pct(0.9)}

def nowcast_metrics(recs, field):
    w = [wis(r["y"], r[field]) for r in recs]; c = [r[field]["q05"] <= r["y"] <= r[field]["q95"] for r in recs]
    c50 = [r[field]["q25"] <= r["y"] <= r[field]["q75"] for r in recs]
    return {"mean_wis": round(sum(w) / len(w), 3), "coverage_90": round(sum(c) / len(c), 4),
            "coverage_50": round(sum(c50) / len(c50), 4), "n": len(w)}

def main():
    cal = run(CAL_SEEDS); ev = run(EVAL_SEEDS)
    keys = list(cal[0]["st"].keys())
    keys = [k for k in keys if k.startswith("slope_z") or k == "upstream_surge_z"]
    cal_table = {}
    for k in keys:
        thr = threshold_for_fpr(cal, k, FPR_TARGET)
        cal_table[k] = score_detector(cal, k, thr)
    # selection rule fixed in advance: max calibration episode-detection rate, tie -> median latency, then recall
    cand = [k for k in keys if k != "upstream_surge_z"]
    best = sorted(cand, key=lambda k: (-cal_table[k]["episode_detection_rate"],
                                       cal_table[k]["latency_weeks_median"] if cal_table[k]["latency_weeks_median"] is not None else 99,
                                       -cal_table[k]["recall_week"]))[0]
    ev_table = {k: score_detector(ev, k, cal_table[k]["threshold"]) for k in keys}
    # per-country eval for the selected detector
    per_country = {}
    for name, *_ in SPECS:
        sub = [r for r in ev if r["country"] == name]
        per_country[name] = {**score_detector(sub, best, cal_table[best]["threshold"]),
                             "nowcast": nowcast_metrics(sub, "q"), "upstream_nowcast": nowcast_metrics(sub, "up_q")}
    report = {
        "generator": "upstream_m2.py (unmodified copy of jakeybakeypants-hlth-0001-m2-causal-nowcast.py)",
        "calibration_seeds": [CAL_SEEDS[0], CAL_SEEDS[-1]], "evaluation_seeds": [EVAL_SEEDS[0], EVAL_SEEDS[-1]],
        "fpr_target_per_week": FPR_TARGET,
        "selected_detector": best,
        "calibration": cal_table, "evaluation": ev_table,
        "evaluation_per_country_selected": per_country,
        "nowcast_eval_this_model": nowcast_metrics(ev, "q"),
        "nowcast_eval_upstream_model": nowcast_metrics(ev, "up_q"),
        "nowcast_cal_this_model": nowcast_metrics(cal, "q"),
        "nowcast_cal_upstream_model": nowcast_metrics(cal, "up_q"),
    }
    # reproduce upstream seed numbers as a generator sanity check
    up_rep = up.run_multicountry_benchmark()
    mine = run([20261129])
    report["sanity_upstream_seed_20261129"] = {"upstream_reported_wis": up_rep["overall_mean_wis"],
                                               "recomputed_upstream_wis_via_generate": nowcast_metrics(mine, "up_q")["mean_wis"]}
    # where do held-out false alarms of the selected detector fall?
    thr = cal_table[best]["threshold"]; loc = {"within_2wk_before_labelled_onset": 0, "other": 0}
    regimes = {n: rg for n, rg, *_ in SPECS}
    for x in ev:
        if not x["surge"] and x["st"][best] >= thr:
            _, lab = means_and_labels(regimes[x["country"]])
            nxt = [s - x["t"] for s in range(1, T) if lab[s] and not lab[s - 1] and s > x["t"]]
            loc["within_2wk_before_labelled_onset" if nxt and min(nxt) <= 2 else "other"] += 1
    report["eval_false_alarm_locations_selected"] = loc
    # public dev-series payload (format check only): same triangle construction as upstream
    # run_dev_series_causally (seed 20261129 + 1); the model sees only as_of_triangle(...)
    rng = random.Random(20261129 + 1)
    warm = [72, 76, 81, 85, 90, 94, 98, 104, 110, 115]; dev = [120, 148, 195, 260, 310, 285]
    tri = up.build_reporting_triangle(rng, warm + dev, [0.48, 0.27, 0.14, 0.07, 0.04], drift_rate=0.04)
    preds = []
    for i in range(6):
        t = len(warm) + i
        q, _ = predictive_quantiles(up.as_of_triangle(tri, t), t)
        preds.append({"week": "2026-W0%d" % (i + 1), **q})
    payload = {"model_name": "Causal chain-ladder + log-slope surge detector (held-out calibrated), dev-series format check",
               "predictions": preds}
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=1))

if __name__ == "__main__":
    main()
