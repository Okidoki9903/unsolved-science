#!/usr/bin/env python3
"""Frozen evaluation of RM-W version 4 (rmw.py) against the three reference methods of the merged LIFE-20128
spec audit (da_audit.py), under the acceptance rule proposed in that audit.

Blocks
  A.  Audit grid on the audit's own seeds (master seed 20128; 8 cells x 400 seeds).
  A2. The same grid on seeds no version has seen.
  B.  No-signal controls (every discovery is false, except the dominant taxon when its load shifts).
  C.  17 settings outside the grid, D. 8 settings, E. 9 settings: all were run for earlier versions (other
      seeds), and failures in C and D shaped versions 2 and 3. They are NOT unseen settings for version 4.
  F.  10 settings that were never run before version 4 was frozen.
  For version 4 the untouched evidence is A2 and F. Earlier versions' results are kept next to this file
  (rmw_v1_eval_results.json, rmw_v2_eval_results.json, rmw_v3_eval_results.json).

Everything is synthetic. Parameters are design choices, not fitted to real arachnid data.
Requires numpy, scipy.

Run everything (about 2.5 hours on one core):   python rmw_eval.py
Or run blocks in parallel and merge:            python rmw_eval.py --part A   (A, A2, B, C1, C2, D, E, F)
                                                python rmw_eval.py --merge
Both routes give the same rmw_eval_results.json.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib
import platform
import sys

import numpy as np
import scipy

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # da_audit.py and rmw.py sit next to this file
import da_audit as DA  # noqa: E402
import rmw as RMW  # noqa: E402

ALPHA = 0.05
METHODS = ("TSS-W", "RAR-W", "CLR-W", "RM-W")
BASELINES = ("TSS-W", "RAR-W", "CLR-W")
HELDOUT_MASTER = 583021     # block C, fresh seeds for version 4 (v1 731205, v2 946137, v3 317733)
NEW_MASTER = 771650         # block D, fresh seeds for version 4 (v2 558203, v3 664409)
FINAL_MASTER = 409938       # block E, fresh seeds for version 4 (v3 120877)
V4NEW_MASTER = 905512       # block F: settings never run before version 4 was frozen
FRESH_GRID_MASTER = 262144  # block A2: audit grid on seeds no version has seen (v2 880011, v3 451903)
HELDOUT_REPS = 200

DEFAULTS = dict(p=200, n0=20, n1=20, dominant_share=0.90, n_da=20, log2fc=2.0, sigma_base=1.5, sigma_bio=0.5,
                depth_g0=20000, sigma_depth=0.3, load_fold=1.0, depth_ratio=1.0, direction="balanced")


def simulate_general(rng, p, n0, n1, dominant_share, n_da, log2fc, sigma_base, sigma_bio, depth_g0, sigma_depth,
                     load_fold, depth_ratio, direction):
    """Same generative model as da_audit.simulate, with every parameter explicit and unequal groups allowed.
    With DEFAULTS it consumes the random stream identically to da_audit.simulate."""
    base = np.exp(rng.normal(0.0, sigma_base, p - 1))
    base = base / base.sum() * (1.0 - dominant_share)
    mu1 = np.concatenate(([dominant_share], base))
    mu2 = mu1.copy()
    mu2[0] *= load_fold
    da = rng.choice(np.arange(1, p), size=n_da, replace=False)
    if direction == "balanced":
        signs = np.where(np.arange(n_da) % 2 == 0, 1.0, -1.0)
        rng.shuffle(signs)
    elif direction == "all_down":
        signs = -np.ones(n_da)
    else:
        signs = np.ones(n_da)
    mu2[da] *= 2.0 ** (log2fc * signs)
    truth = np.zeros(p, dtype=bool)
    truth[da] = True
    if load_fold != 1.0:
        truth[0] = True
    group = np.repeat([0, 1], [n0, n1])
    mu = np.where(group[:, None] == 0, mu1[None, :], mu2[None, :])
    absolute = mu * np.exp(rng.normal(0.0, sigma_bio, (n0 + n1, p)))
    prop = absolute / absolute.sum(axis=1, keepdims=True)
    med_depth = np.where(group == 0, depth_g0, depth_g0 / depth_ratio)
    depth = np.maximum(np.round(med_depth * np.exp(rng.normal(0.0, sigma_depth, n0 + n1))), 100).astype(np.int64)
    counts = np.vstack([rng.multinomial(int(d), pr) for d, pr in zip(depth, prop)])
    return counts, group, truth


def run_method(m, counts, group, rng):
    if m == "RM-W":
        return RMW.rmw_discoveries(counts, group, rng, alpha=ALPHA, prev_filter=DA.PREV_FILTER)
    return DA.discoveries(m, counts, group, rng)


def evaluate(make_data, seed_prefix, reps):
    """Returns {method: array reps x 5 = FDP, TPR, F1, n_discoveries, n_false_discoveries}."""
    per = {m: np.zeros((reps, 5)) for m in METHODS}
    for rep in range(reps):
        rng = np.random.default_rng(np.random.SeedSequence([*seed_prefix, rep]))
        counts, group, truth = make_data(rng)
        for mi, m in enumerate(METHODS):
            mrng = np.random.default_rng(np.random.SeedSequence([*seed_prefix, rep, 1000 + mi]))
            d = run_method(m, counts, group, mrng)
            fp = int((d & ~truth).sum())
            if truth.any():
                per[m][rep, :3] = DA.score(d, truth)
            else:
                per[m][rep, 0] = float(fp > 0)      # no true signal at all: record "any false discovery"
            per[m][rep, 3], per[m][rep, 4] = d.sum(), fp
    return per


def summarise(per, reps):
    out = {}
    for m, a in per.items():
        fdp, tpr = a[:, 0], a[:, 1]
        se = fdp.std(ddof=1) / np.sqrt(reps)
        out[m] = {"FDR_mean_FDP": round(float(fdp.mean()), 4), "FDR_lower95_one_sided": round(float(fdp.mean() - 1.645 * se), 4),
                  "FDR_upper95_one_sided": round(float(fdp.mean() + 1.645 * se), 4),
                  "FDR_violation_detected": bool(fdp.mean() - 1.645 * se > ALPHA),
                  "power_mean_TPR": round(float(tpr.mean()), 4), "F1_mean": round(float(a[:, 2].mean()), 4),
                  "mean_discoveries": round(float(a[:, 3].mean()), 3), "mean_false_discoveries": round(float(a[:, 4].mean()), 3)}
    return out


def paired_power(per, a, b, reps):
    d = per[a][:, 1] - per[b][:, 1]
    se = d.std(ddof=1) / np.sqrt(reps)
    return {"mean_diff": round(float(d.mean()), 4), "ci95": [round(float(d.mean() - 1.96 * se), 4), round(float(d.mean() + 1.96 * se), 4)]}


def part_a(master=None, tag="A"):
    master = DA.MASTER_SEED if master is None else master
    cells = []
    keys = list(DA.GRID)
    for ci, combo in enumerate(itertools.product(*(DA.GRID[k] for k in keys))):
        per = evaluate(lambda rng, c=combo: DA.simulate(rng, *c), (master, ci), DA.N_REPS)
        summ = summarise(per, DA.N_REPS)
        qual = [m for m in BASELINES if not summ[m]["FDR_violation_detected"]]
        best = max(qual, key=lambda k: summ[k]["power_mean_TPR"]) if qual else None
        cell = {"cell": ci, "dominant_load_fold_g2": combo[0], "depth_ratio_g1_over_g2": combo[1], "effect_direction": combo[2],
                "methods": summ, "qualifying_baselines": qual, "best_qualifying_baseline": best,
                "RM-W_power_vs_best_qualifying_baseline": paired_power(per, "RM-W", best, DA.N_REPS) if best else None,
                "RM-W_power_vs_each_baseline": {m: paired_power(per, "RM-W", m, DA.N_REPS) for m in BASELINES}}
        cells.append(cell)
        print(f"{tag} cell {ci} {combo}: " + " | ".join(f"{m} FDR {summ[m]['FDR_mean_FDP']:.3f} pow {summ[m]['power_mean_TPR']:.3f}" for m in METHODS), flush=True)
    return cells


def part_b():
    out = []
    for bi, (load, ratio) in enumerate(((1.0, 1.0), (1.0, 10.0), (10.0, 1.0), (10.0, 10.0))):
        per = evaluate(lambda rng, l=load, r=ratio: DA.simulate(rng, l, r, "balanced", n_da=0), (DA.MASTER_SEED, 9100 + bi), 200)
        row = {"dominant_load_fold_g2": load, "depth_ratio_g1_over_g2": ratio, "n_reps": 200, "methods": {}}
        for m in METHODS:
            a = per[m]
            row["methods"][m] = {"mean_false_discoveries_per_table": round(float(a[:, 4].mean()), 3),
                                 "frac_tables_with_any_false_discovery": round(float((a[:, 4] > 0).mean()), 4),
                                 "frac_tables_dominant_taxon_detected": round(float(a[:, 1].mean()), 4) if load != 1.0 else None}
        out.append(row)
        print(f"B load x{load:g} depth-ratio {ratio:g}: " + " | ".join(f"{m} {row['methods'][m]['mean_false_discoveries_per_table']:.2f}" for m in METHODS), flush=True)
    return out


HELDOUT = [
    ("n=10 per group, load x10", dict(n0=10, n1=10, load_fold=10.0)),
    ("n=40 per group, load x10", dict(n0=40, n1=40, load_fold=10.0)),
    ("unequal groups 12 vs 28, depth ratio 10", dict(n0=12, n1=28, depth_ratio=10.0)),
    ("unequal groups 28 vs 12, load x10", dict(n0=28, n1=12, load_fold=10.0)),
    ("dominant share 0.50, load x10", dict(dominant_share=0.50, load_fold=10.0)),
    ("dominant share 0.98, load x3", dict(dominant_share=0.98, load_fold=3.0)),
    ("load x0.1 (dominant taxon drops)", dict(load_fold=0.1)),
    ("depth ratio 0.1 (group 2 deeper), all up", dict(depth_ratio=0.1, direction="all_up")),
    ("depth ratio 3, load x3, all up", dict(depth_ratio=3.0, load_fold=3.0, direction="all_up")),
    ("weak effects log2FC 1, load x10", dict(log2fc=1.0, load_fold=10.0)),
    ("overdispersed sigma_bio 1.0, depth ratio 10", dict(sigma_bio=1.0, depth_ratio=10.0)),
    ("30% of taxa differential, all up", dict(n_da=60, direction="all_up")),
    ("30% of taxa differential, all up, load x10", dict(n_da=60, direction="all_up", load_fold=10.0)),
    ("45% of taxa differential, all up (near median breakdown)", dict(n_da=90, direction="all_up")),
    ("60 taxa, load x10", dict(p=60, n_da=6, load_fold=10.0)),
    ("1000 taxa, depth 100000, load x10, depth ratio 10", dict(p=1000, n_da=100, depth_g0=100000, load_fold=10.0, depth_ratio=10.0)),
    ("no dominant-like skew: sigma_base 0.5, dominant share 0.05, depth ratio 10", dict(sigma_base=0.5, dominant_share=0.05, depth_ratio=10.0)),
]


NEW = [
    ("40% of taxa differential, all up, load x10", dict(n_da=80, direction="all_up", load_fold=10.0)),
    ("30% of taxa differential, all down", dict(n_da=60, direction="all_down")),
    ("45% of taxa differential, all up, weak effects log2FC 1", dict(n_da=90, direction="all_up", log2fc=1.0)),
    ("30% of taxa differential, all up, n=10 per group", dict(n_da=60, direction="all_up", n0=10, n1=10)),
    ("20% of taxa differential, all up, depth ratio 10, load x3", dict(n_da=40, direction="all_up", depth_ratio=10.0, load_fold=3.0)),
    ("45% of taxa differential, all up, depth ratio 10", dict(n_da=90, direction="all_up", depth_ratio=10.0)),
    ("60 taxa, 30% differential, all up", dict(p=60, n_da=18, direction="all_up")),
    ("30% of taxa differential, all down, load x0.1", dict(n_da=60, direction="all_down", load_fold=0.1)),
]

FINAL = [
    ("40% of taxa differential, all up, depth ratio 10", dict(n_da=80, direction="all_up", depth_ratio=10.0)),
    ("35% of taxa differential, all up, load x10, depth ratio 3", dict(n_da=70, direction="all_up", load_fold=10.0, depth_ratio=3.0)),
    ("40% of taxa differential, all down, load x0.1", dict(n_da=80, direction="all_down", load_fold=0.1)),
    ("25% of taxa differential, all up, n=10 per group, load x10", dict(n_da=50, direction="all_up", n0=10, n1=10, load_fold=10.0)),
    ("60 taxa, 40% differential, all up", dict(p=60, n_da=24, direction="all_up")),
    ("35% of taxa differential, all up, weak effects log2FC 1", dict(n_da=70, direction="all_up", log2fc=1.0)),
    ("dominant share 0.98, 30% differential all up, load x3", dict(dominant_share=0.98, n_da=60, direction="all_up", load_fold=3.0)),
    ("45% of taxa differential, all up, load x10 (expected breakdown)", dict(n_da=90, direction="all_up", load_fold=10.0)),
    ("unequal groups 12 vs 28, 30% differential all up, depth ratio 10", dict(n0=12, n1=28, n_da=60, direction="all_up", depth_ratio=10.0)),
]

V4NEW = [
    ("n=8 per group, load x10", dict(n0=8, n1=8, load_fold=10.0)),
    ("unequal groups 10 vs 30, 15% all up, depth ratio 10 (small group is the deep one)", dict(n0=10, n1=30, n_da=30, direction="all_up", depth_ratio=10.0)),
    ("unequal groups 30 vs 10, 15% all up, depth ratio 10 (large group is the deep one)", dict(n0=30, n1=10, n_da=30, direction="all_up", depth_ratio=10.0)),
    ("very low depth 3000 reads, balanced", dict(depth_g0=3000)),
    ("depth ratio 30, balanced", dict(depth_ratio=30.0)),
    ("40% of taxa differential, all up, load x3, depth ratio 3", dict(n_da=80, direction="all_up", load_fold=3.0, depth_ratio=3.0)),
    ("dominant share 0.70, 25% all down, load x0.2", dict(dominant_share=0.70, n_da=50, direction="all_down", load_fold=0.2)),
    ("400 taxa, depth 50000, 35% all up, load x5", dict(p=400, n_da=140, depth_g0=50000, direction="all_up", load_fold=5.0)),
    ("overdispersed sigma_bio 1.0, load x10, all up", dict(sigma_bio=1.0, load_fold=10.0, direction="all_up")),
    ("45% of taxa differential, all up, load x10, depth ratio 3 (expected breakdown)", dict(n_da=90, direction="all_up", load_fold=10.0, depth_ratio=3.0)),
]


def part_c(scenarios=None, master=None, tag="C", offset=0):
    scenarios = HELDOUT if scenarios is None else scenarios
    master = HELDOUT_MASTER if master is None else master
    out = []
    for hi, (label, over) in enumerate(scenarios, start=offset):
        params = {**DEFAULTS, **over}
        per = evaluate(lambda rng, pr=params: simulate_general(rng, **pr), (master, hi), HELDOUT_REPS)
        summ = summarise(per, HELDOUT_REPS)
        qual = [m for m in BASELINES if not summ[m]["FDR_violation_detected"]]
        best = max(qual, key=lambda k: summ[k]["power_mean_TPR"]) if qual else None
        out.append({"scenario": hi, "label": label, "overrides": over, "methods": summ, "qualifying_baselines": qual,
                    "best_qualifying_baseline": best,
                    "RM-W_power_vs_best_qualifying_baseline": paired_power(per, "RM-W", best, HELDOUT_REPS) if best else None})
        print(f"{tag} {hi:2d} {label}: " + " | ".join(f"{m} FDR {summ[m]['FDR_mean_FDP']:.3f} pow {summ[m]['power_mean_TPR']:.3f}" for m in METHODS), flush=True)
    return out


def acceptance(cells):
    """The rule proposed in the merged audit (proposed_fix, items 4-5), applied literally to RM-W."""
    where = [c for c in cells if c["qualifying_baselines"]]
    qualifies = all(not c["methods"]["RM-W"]["FDR_violation_detected"] for c in where)
    worse = [c["cell"] for c in where if c["RM-W_power_vs_best_qualifying_baseline"]["ci95"][1] < 0]
    better = [c["cell"] for c in where if c["RM-W_power_vs_best_qualifying_baseline"]["ci95"][0] > 0]
    return {"cells_where_a_baseline_qualifies": [c["cell"] for c in where],
            "RM-W_qualifies_in_all_of_them": bool(qualifies),
            "RM-W_FDR_violation_cells_anywhere": [c["cell"] for c in cells if c["methods"]["RM-W"]["FDR_violation_detected"]],
            "cells_significantly_less_powerful_than_best_qualifying_baseline": worse,
            "cells_significantly_more_powerful_than_best_qualifying_baseline": better,
            "rule_satisfied": bool(qualifies and not worse and better)}


PARTS = {
    "A": lambda: part_a(),
    "A2": lambda: part_a(FRESH_GRID_MASTER, "A2"),
    "B": lambda: part_b(),
    "C1": lambda: part_c(HELDOUT[:9], HELDOUT_MASTER, "C"),
    "C2": lambda: part_c(HELDOUT[9:], HELDOUT_MASTER, "C", offset=9),
    "D": lambda: part_c(NEW, NEW_MASTER, "D"),
    "E": lambda: part_c(FINAL, FINAL_MASTER, "E"),
    "F": lambda: part_c(V4NEW, V4NEW_MASTER, "F"),
}


def check_generator() -> None:
    """simulate_general with DEFAULTS must reproduce da_audit.simulate exactly."""
    for combo in ((1.0, 1.0, "balanced"), (10.0, 10.0, "all_up")):
        a = DA.simulate(np.random.default_rng(5), *combo)
        b = simulate_general(np.random.default_rng(5), **{**DEFAULTS, "load_fold": combo[0], "depth_ratio": combo[1], "direction": combo[2]})
        assert all(np.array_equal(x, y) for x, y in zip(a, b)), "generator mismatch"


def part_path(name: str) -> pathlib.Path:
    return HERE / f"rmw_eval_part_{name}.json"


def merge() -> int:
    parts = {k: json.loads(part_path(k).read_text(encoding="utf-8")) for k in PARTS}
    cells, fresh = parts["A"], parts["A2"]
    result = {
        "problem_id": "LIFE-20128",
        "purpose": "frozen evaluation of RM-W version 4 under the acceptance rule of the merged spec audit; synthetic data only",
        "method_version": 4,
        "frozen_hyperparameters": {"REF_FRAC": RMW.REF_FRAC, "DOM_CAP": RMW.DOM_CAP, "MIN_REF_TAXA": RMW.MIN_REF_TAXA, "MIN_POOL": RMW.MIN_POOL,
                                   "BIAS_EST": RMW.BIAS_EST, "SYMMETRIC_ELIGIBILITY": RMW.SYMMETRIC_ELIGIBILITY,
                                   "TEST": RMW.TEST, "N_DRAWS": RMW.N_DRAWS},
        "environment": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__},
        "A_audit_grid_audit_seeds": cells,
        "A_acceptance_rule": acceptance(cells),
        "A2_audit_grid_fresh_seeds": fresh,
        "A2_acceptance_rule": acceptance(fresh),
        "B_no_signal_controls": parts["B"],
        "C_earlier_scenarios_fresh_seeds": parts["C1"] + parts["C2"],
        "D_scenarios_first_run_for_version_2_fresh_seeds": parts["D"],
        "E_scenarios_first_run_for_version_3_fresh_seeds": parts["E"],
        "F_new_scenarios_never_run_before": parts["F"],
    }
    body = json.dumps({k: v for k, v in result.items() if k != "environment"}, sort_keys=True).encode()
    result["results_sha256_excluding_environment"] = hashlib.sha256(body).hexdigest()
    with open(HERE / "rmw_eval_results.json", "w", encoding="utf-8", newline="\n") as fh:
        json.dump(result, fh, indent=1)
        fh.write("\n")
    print(json.dumps({"A": result["A_acceptance_rule"], "A2": result["A2_acceptance_rule"]}, indent=1))
    print("results sha256 (excluding environment):", result["results_sha256_excluding_environment"])
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=sorted(PARTS), help="run one block and write rmw_eval_part_<name>.json")
    ap.add_argument("--merge", action="store_true", help="combine the block files into rmw_eval_results.json")
    args = ap.parse_args()
    check_generator()
    todo = [args.part] if args.part else ([] if args.merge else list(PARTS))
    for name in todo:
        out = PARTS[name]()
        with open(part_path(name), "w", encoding="utf-8", newline="\n") as fh:
            json.dump(out, fh, indent=1)
            fh.write("\n")
    return merge() if (args.merge or not args.part) else 0


if __name__ == "__main__":
    sys.exit(main())
