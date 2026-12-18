#!/usr/bin/env python3
"""
HLTH-0001.M2 independent replication of the merged claim
(HLTH-0001/jakeybakeypants-hlth-0001-m2-causal-nowcast, PR #38).

What this verifies, and how (all stdlib only):

  (A) Direct re-run: executes the merged artifact's own code
      (submissions/solutions/HLTH-0001/artifacts/jakeybakeypants-hlth-0001-m2-causal-nowcast.py)
      and compares its multi-country report and dev payload against the
      merged artifacts. Deterministic given the fixed seed, so an exact
      match is expected; anything else is reported, not hidden.

  (B) Independent benchmark, fresh seeds: our own pre-registered
      multi-country delay-triangle benchmark (3 countries, 52 weeks,
      6 injected outbreaks; generator and detector frozen in this file,
      identical to the protocol of closed PR #13) evaluated on the
      original seed 20261129 AND on 8 fresh seeds, fixed here before
      any outcome was seen:
        FRESH_SEEDS = [11, 23, 37, 101, 20261201, 20261202, 20261203, 20261204]
      All seeds are reported; none are dropped. The detector is strictly
      causal (at analysis week T only reports with report week <= T are
      used) and its rule was frozen before any data were generated:
      alarm iff the delay-corrected nowcast's lower 90% bound exceeds
      1.4x a causal trailing baseline. Pass bars (pre-registered):
      FPR < 0.05, sensitivity >= 4/6 outbreaks detected within onset+2
      weeks, median detection lag <= 2 weeks.

  (C) Cross-test: the merged claim's own nowcaster (EW chain-ladder +
      surge_z >= 1.28, threshold UNCHANGED, no re-tuning) evaluated on
      OUR triangles, scored exactly as in their benchmark (mean WIS,
      90% coverage, FPR, surge recall). This tests whether their model
      generalises to triangles it never saw.

Honest caveats (stated, not buried):
  - Our benchmark's outbreaks are strong signals (multipliers 1.6x-2.8x),
    so detection is easier here than in noisier regimes; a pass shows the
    M2 criterion is satisfiable with detection power on unseen triangles,
    not that detection is hard.
  - The repo verifier only scores the 6-week public dev payload (a format
    check); the M2 evidence is this benchmark, not the dev payload.
  - The dev payload in the submission is the same third-rule format check
    as closed PR #13 (damped-growth rule, tuned on the public dev set
    through three documented versions); it certifies format/calibration
    only.

Run from anywhere inside the repo checkout:
  python3 replicate_hlth0001_m2.py [--out replication_results.json]
Writes the results JSON next to this script by default.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import math
import pathlib
import random
import sys

# --- (B) Our frozen protocol (identical to closed PR #13) -------------------
SEED_ORIGINAL = 20261129
FRESH_SEEDS = [11, 23, 37, 101, 20261201, 20261202, 20261203, 20261204]
WEEKS = 52
COUNTRIES = {
    "A": {"baseline": 100, "delay": [0.50, 0.35, 0.12, 0.03]},
    "B": {"baseline": 200, "delay": [0.25, 0.35, 0.25, 0.15]},
    "C": {"baseline": 60, "delay": [0.70, 0.25, 0.05, 0.00]},
}
OUTBREAK_ONSETS = {"A": [11, 33], "B": [19, 41], "C": [15, 37]}
OUTBREAK_MULT = [1.6, 2.2, 2.8, 2.0]
ALARM_FACTOR = 1.4
Z90 = 1.645
EVAL_START = 12


def poisson(rng: random.Random, lam: float) -> int:
    if lam <= 0:
        return 0
    L = math.exp(-lam)
    k = 0
    p = 1.0
    while True:
        p *= rng.random()
        if p <= L:
            return k
        k += 1


def generate(rng: random.Random):
    data = {}
    for name, cfg in COUNTRIES.items():
        base, delay = cfg["baseline"], cfg["delay"]
        true, cells = [], []
        for t in range(WEEKS):
            mult = 1.0
            for onset in OUTBREAK_ONSETS[name]:
                if 0 <= t - onset < len(OUTBREAK_MULT):
                    mult = OUTBREAK_MULT[t - onset]
            lam = base * (1 + 0.10 * math.sin(2 * math.pi * t / 52)) * mult
            n = poisson(rng, lam)
            true.append(n)
            cells.append([poisson(rng, n * p) for p in delay])
        data[name] = {"true": true, "cells": cells}
    return data


def observed(cells, t, T):
    return sum(cells[t][d] for d in range(min(3, T - t) + 1)) if t <= T else 0


def run_detector(data):
    per_country = {}
    total_eval = total_fp = 0
    detections = []
    for name, cfg in COUNTRIES.items():
        delay = cfg["delay"]
        F1 = delay[0] + delay[1]
        cells = data[name]["cells"]
        outbreaks = set()
        for o in OUTBREAK_ONSETS[name]:
            outbreaks.update(range(o, o + 4))
        alarms = {}
        for T in range(EVAL_START, WEEKS):
            s = T - 1
            ests = []
            for u in range(T - 12, T - 3):
                Fu = sum(delay[d] for d in range(min(3, T - u) + 1))
                ests.append(observed(cells, u, T) / Fu)
            baseline_hat = sum(ests) / len(ests)
            obs = observed(cells, s, T)
            nhat = obs / F1
            se = math.sqrt(max(nhat, 0.0) / F1)
            alarms[T] = (nhat - Z90 * se) > ALARM_FACTOR * baseline_hat
            if s not in outbreaks:
                total_eval += 1
                if alarms[T]:
                    total_fp += 1
        for o in OUTBREAK_ONSETS[name]:
            lag = None
            for T in range(o + 1, o + 4):
                if alarms.get(T):
                    lag = T - o
                    break
            detections.append({"country": name, "onset_week": o, "detected": lag is not None, "lag_weeks": lag})
        per_country[name] = {
            "evaluations": sum(1 for T in range(EVAL_START, WEEKS) if (T - 1) not in outbreaks),
            "false_alarms": sum(1 for T in range(EVAL_START, WEEKS) if (T - 1) not in outbreaks and alarms[T]),
        }
    fpr = total_fp / total_eval if total_eval else None
    detected = [d for d in detections if d["detected"]]
    lags = sorted(d["lag_weeks"] for d in detected)
    median_lag = lags[len(lags) // 2] if lags else None
    return {
        "total_evaluations_non_outbreak": total_eval,
        "total_false_alarms": total_fp,
        "fpr": fpr,
        "per_country": per_country,
        "detections": detections,
        "n_outbreaks": len(detections),
        "n_detected": len(detected),
        "sensitivity": len(detected) / len(detections) if detections else None,
        "median_detection_lag_weeks": median_lag,
        "pass_fpr_lt_0.05": fpr is not None and fpr < 0.05,
        "pass_sensitivity_ge_4_of_6": len(detected) >= 4,
        "pass_median_lag_le_2": median_lag is not None and median_lag <= 2,
    }


# --- repo discovery ---------------------------------------------------------
def find_repo_root() -> pathlib.Path | None:
    here = pathlib.Path(__file__).resolve()
    for parent in [here.parent] + list(here.parents):
        if (parent / "tools" / "unsolved.py").exists():
            return parent
    return None


def load_their_module(root: pathlib.Path):
    path = root / "submissions" / "solutions" / "HLTH-0001" / "artifacts" / "jakeybakeypants-hlth-0001-m2-causal-nowcast.py"
    if not path.exists():
        return None, path
    spec = importlib.util.spec_from_file_location("jakeybakeypants_m2", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, path


def their_model_on_our_triangles(mod, data):
    per_country = {}
    all_wis, all_cov = [], []
    tot_non_surge = tot_fp = tot_surge = tot_tp = 0
    for name in COUNTRIES:
        cells = data[name]["cells"]
        true = data[name]["true"]
        outbreaks = set()
        for o in OUTBREAK_ONSETS[name]:
            outbreaks.update(range(o, o + 4))
        c_wis, c_cov, c_fp, c_non, c_tp, c_surge = [], [], 0, 0, 0, 0
        for t in range(EVAL_START, WEEKS):
            obs = mod.as_of_triangle(cells, t)
            pred = mod.causal_nowcast_as_of(obs)
            y = float(true[t])
            c_wis.append(mod.wis(y, pred))
            c_cov.append(1 if pred["q05"] <= y <= pred["q95"] else 0)
            alert = pred["surge_z"] >= 1.28  # their threshold, unchanged
            if t in outbreaks:
                c_surge += 1
                if alert:
                    c_tp += 1
            else:
                c_non += 1
                if alert:
                    c_fp += 1
        all_wis.extend(c_wis)
        all_cov.extend(c_cov)
        tot_non_surge += c_non
        tot_fp += c_fp
        tot_surge += c_surge
        tot_tp += c_tp
        per_country[name] = {
            "mean_wis": round(sum(c_wis) / len(c_wis), 3),
            "coverage_90pct": round(sum(c_cov) / len(c_cov), 4),
            "non_surge_weeks": c_non,
            "false_positives": c_fp,
            "fpr": round(c_fp / max(1, c_non), 4),
            "surge_weeks": c_surge,
            "true_positives": c_tp,
        }
    return {
        "mean_wis": round(sum(all_wis) / len(all_wis), 3),
        "coverage_90pct": round(sum(all_cov) / len(all_cov), 4),
        "total_non_surge_weeks": tot_non_surge,
        "total_false_positives": tot_fp,
        "fpr": round(tot_fp / max(1, tot_non_surge), 4),
        "total_surge_weeks": tot_surge,
        "total_true_positives": tot_tp,
        "surge_recall": round(tot_tp / max(1, tot_surge), 4),
        "per_country": per_country,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None, help="results JSON path (default: next to this script)")
    args = ap.parse_args()
    root = find_repo_root()
    their_mod, their_path = (load_their_module(root) if root else (None, None))

    results: dict = {
        "replication_of": "HLTH-0001/jakeybakeypants-hlth-0001-m2-causal-nowcast",
        "original_seed": SEED_ORIGINAL,
        "fresh_seeds": FRESH_SEEDS,
        "part_a_direct_rerun": None,
        "per_seed": {},
    }

    # (A) Direct re-run of the merged code.
    if their_mod is not None and root is not None:
        mc = their_mod.run_multicountry_benchmark()
        dev = their_mod.run_dev_series_causally()
        art_dir = root / "submissions" / "solutions" / "HLTH-0001" / "artifacts"
        merged_mc = json.loads((art_dir / "jakeybakeypants-hlth-0001-m2-multicountry-report.json").read_text(encoding="utf-8"))
        merged_dev = json.loads((art_dir / "jakeybakeypants-hlth-0001-m2-payload.json").read_text(encoding="utf-8"))
        results["part_a_direct_rerun"] = {
            "report_identical_to_merged": mc == merged_mc,
            "dev_payload_identical_to_merged": dev == merged_dev,
            "merged_claim": {
                "overall_mean_wis": merged_mc["overall_mean_wis"],
                "overall_coverage_90pct": merged_mc["overall_coverage_90pct"],
                "overall_fpr": merged_mc["overall_fpr"],
                "overall_surge_recall": merged_mc["overall_surge_recall"],
            },
        }
    else:
        results["part_a_direct_rerun"] = {"skipped": f"merged artifact not found at {their_path}"}

    # (B) + (C) per seed.
    for seed in [SEED_ORIGINAL] + FRESH_SEEDS:
        data = generate(random.Random(seed))
        our_res = run_detector(data)
        entry = {
            "our_detector": {
                "fpr": our_res["fpr"],
                "false_alarms": our_res["total_false_alarms"],
                "non_outbreak_evaluations": our_res["total_evaluations_non_outbreak"],
                "sensitivity": our_res["sensitivity"],
                "n_detected": our_res["n_detected"],
                "n_outbreaks": our_res["n_outbreaks"],
                "median_detection_lag_weeks": our_res["median_detection_lag_weeks"],
                "detections": our_res["detections"],
                "m2_pass": bool(our_res["pass_fpr_lt_0.05"] and our_res["pass_sensitivity_ge_4_of_6"] and our_res["pass_median_lag_le_2"]),
            }
        }
        if their_mod is not None:
            entry["their_nowcaster_on_our_triangles"] = their_model_on_our_triangles(their_mod, data)
        results["per_seed"][str(seed)] = entry
        o = entry["our_detector"]
        t = entry.get("their_nowcaster_on_our_triangles", {})
        print(f"seed {seed}: OUR fpr={o['fpr']:.4f} sens={o['sensitivity']:.2f} lag={o['median_detection_lag_weeks']} pass={o['m2_pass']}"
              + (f" | THEIR wis={t['mean_wis']} cov={t['coverage_90pct']} fpr={t['fpr']:.4f} recall={t['surge_recall']:.3f}" if t else ""))

    fresh = [results["per_seed"][str(s)] for s in FRESH_SEEDS]
    results["fresh_seed_summary"] = {
        "n_seeds": len(FRESH_SEEDS),
        "our_detector": {
            "fpr_values": [r["our_detector"]["fpr"] for r in fresh],
            "mean_fpr": round(sum(r["our_detector"]["fpr"] for r in fresh) / len(fresh), 4),
            "max_fpr": round(max(r["our_detector"]["fpr"] for r in fresh), 4),
            "seeds_passing_fpr_lt_0.05": sum(1 for r in fresh if r["our_detector"]["fpr"] < 0.05),
            "sensitivities": [r["our_detector"]["sensitivity"] for r in fresh],
            "seeds_passing_m2": sum(1 for r in fresh if r["our_detector"]["m2_pass"]),
        },
        "their_nowcaster": {
            "fpr_values": [r["their_nowcaster_on_our_triangles"]["fpr"] for r in fresh],
            "mean_fpr": round(sum(r["their_nowcaster_on_our_triangles"]["fpr"] for r in fresh) / len(fresh), 4),
            "seeds_with_fpr_above_0.05": sum(1 for r in fresh if r["their_nowcaster_on_our_triangles"]["fpr"] > 0.05),
            "recalls": [r["their_nowcaster_on_our_triangles"]["surge_recall"] for r in fresh],
            "mean_wis": round(sum(r["their_nowcaster_on_our_triangles"]["mean_wis"] for r in fresh) / len(fresh), 3),
        },
    }
    out = pathlib.Path(args.out) if args.out else pathlib.Path(__file__).resolve().parent / "replication_results.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results["fresh_seed_summary"], indent=2))
    print("wrote", out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
