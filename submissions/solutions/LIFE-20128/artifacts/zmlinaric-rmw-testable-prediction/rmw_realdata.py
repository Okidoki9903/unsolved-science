#!/usr/bin/env python3
"""Semi-synthetic test of RM-W (frozen version 4) on real Ixodes scapularis 16S data.

Data: per-tick ASV counts pooled from the DADA2 table of Paulson et al. 2023 (Microbiol. Spectr.,
doi:10.1128/spectrum.01404-23), repository github.com/damselflywingz/tick_microbiome (CC BY 4.0),
commit 380292189cf61c3bc915bbfb1e2792c2174cbce4, file 16S_microbiome/data/seqtab.nochim_sep5_job10.RDS.
Technical replicate libraries and tissues of the same tick were summed (28 ticks; 6 control libraries dropped).

Design (truth known by construction, real count structure preserved):
  * ticks are split into two groups of 14 AT RANDOM, so no taxon truly differs;
  * signal is added only by binomial thinning, which removes reads and never invents them:
      - a 4-fold difference for chosen taxa: thin them by 1/4 in one group;
      - a 10-fold higher load of the dominant taxon (the Rickettsia ASV) in group 1: thin every OTHER taxon
        in group 1 by 1/10 (same composition as a 10-fold higher dominant load);
      - depth confounding: thin all reads of group 1 by 1/10.
  The random splits reuse the same 28 ticks, so the spread across splits is permutation variability
  conditional on this one dataset, not sampling variability across studies.

The ten SCENARIOS were specified before RM-W version 3 was evaluated on them and were executed once for it.
That run showed FDR control but no power for ANY method (4-fold changes on randomly chosen sparse ASVs are
invisible at 14 ticks per group). POSTHOC_SCENARIOS were added afterwards, without changing the method,
to make the test informative about power: a 50-fold difference on taxa present in >= 75% of ticks.
Version 4 is evaluated here on exactly the same tables (same seeds). For version 4 this is therefore a
re-evaluation on data already seen, not a first look; version 3's results are in rmw_v3_realdata_results.json.
Requires numpy, scipy.
Run everything (about 1.5 hours on one core):  python rmw_realdata.py
Or in parallel:  python rmw_realdata.py --scenario main:0 ... main:9, posthoc:0 ... posthoc:4, then  python rmw_realdata.py --merge
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import pathlib
import platform
import sys

import numpy as np
import scipy

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import da_audit as DA  # noqa: E402
import rmw as RMW  # noqa: E402

MASTER = 90417
N_SPLITS = 200
ALPHA = 0.05
FOLD = 4.0
METHODS = ("TSS-W", "RAR-W", "CLR-W", "RM-W")
SCENARIOS = [
    ("no signal", dict(load=1.0, depth_ratio=1.0, frac_da=0.0, direction="balanced")),
    ("no signal, depth ratio 10", dict(load=1.0, depth_ratio=10.0, frac_da=0.0, direction="balanced")),
    ("no signal, dominant load x10", dict(load=10.0, depth_ratio=1.0, frac_da=0.0, direction="balanced")),
    ("no signal, dominant load x10, depth ratio 10", dict(load=10.0, depth_ratio=10.0, frac_da=0.0, direction="balanced")),
    ("10% of taxa 4-fold, balanced", dict(load=1.0, depth_ratio=1.0, frac_da=0.10, direction="balanced")),
    ("10% of taxa 4-fold, all up", dict(load=1.0, depth_ratio=1.0, frac_da=0.10, direction="all_up")),
    ("10% of taxa 4-fold, balanced, depth ratio 10", dict(load=1.0, depth_ratio=10.0, frac_da=0.10, direction="balanced")),
    ("10% of taxa 4-fold, all up, dominant load x10", dict(load=10.0, depth_ratio=1.0, frac_da=0.10, direction="all_up")),
    ("10% of taxa 4-fold, balanced, dominant load x10, depth ratio 10", dict(load=10.0, depth_ratio=10.0, frac_da=0.10, direction="balanced")),
    ("30% of taxa 4-fold, all up, dominant load x10", dict(load=10.0, depth_ratio=1.0, frac_da=0.30, direction="all_up")),
]


def load_counts():
    with open(HERE / "tick_counts_by_tick.csv", newline="", encoding="utf-8") as fh:
        rows = list(csv.reader(fh))
    return np.array([[int(v) for v in r[1:]] for r in rows[1:]], dtype=np.int64), [r[0] for r in rows[1:]], rows[0][1:]


def make_table(counts, rng, load, depth_ratio, frac_da, direction, cand_prev=None, fold=FOLD):
    n, p = counts.shape
    group = np.zeros(n, dtype=int)
    group[rng.permutation(n)[: n // 2]] = 1
    g0, g1 = group == 0, group == 1
    X = counts.copy()
    dom = int(np.argmax(counts.sum(axis=0)))
    cand = np.where(((counts > 0).mean(axis=0) >= (DA.PREV_FILTER if cand_prev is None else cand_prev)) & (np.arange(p) != dom))[0]
    truth = np.zeros(p, dtype=bool)
    n_da = int(round(frac_da * len(cand)))
    if n_da:
        da = rng.choice(cand, size=n_da, replace=False)
        up = np.ones(n_da, dtype=bool) if direction == "all_up" else (rng.permutation(n_da) % 2 == 0)
        for j, is_up in zip(da, up):                      # "up in group 1" = thinned in group 0
            rows = g0 if is_up else g1
            X[rows, j] = rng.binomial(X[rows, j], 1.0 / fold)
        truth[da] = True
    if load != 1.0:
        others = np.arange(p) != dom
        sub = X[np.ix_(g1, others)]
        X[np.ix_(g1, others)] = rng.binomial(sub, 1.0 / load)
        truth[dom] = True
    if depth_ratio != 1.0:
        X[g1] = rng.binomial(X[g1], 1.0 / depth_ratio)
    return X, group, truth


POSTHOC_MASTER = 90418
POSTHOC = dict(cand_prev=0.75, fold=50.0, frac_da=0.20)
POSTHOC_SCENARIOS = [
    ("post hoc: 20% of prevalent taxa 50-fold, balanced", dict(load=1.0, depth_ratio=1.0, direction="balanced", **POSTHOC)),
    ("post hoc: 20% of prevalent taxa 50-fold, all up", dict(load=1.0, depth_ratio=1.0, direction="all_up", **POSTHOC)),
    ("post hoc: 20% of prevalent taxa 50-fold, balanced, depth ratio 10", dict(load=1.0, depth_ratio=10.0, direction="balanced", **POSTHOC)),
    ("post hoc: 20% of prevalent taxa 50-fold, all up, dominant load x10", dict(load=10.0, depth_ratio=1.0, direction="all_up", **POSTHOC)),
    ("post hoc: 20% of prevalent taxa 50-fold, balanced, dominant load x10, depth ratio 10", dict(load=10.0, depth_ratio=10.0, direction="balanced", **POSTHOC)),
]


def run_block(counts, scenarios, master, only=None):
    out = []
    for si, (label, kw) in enumerate(scenarios):
        if only is not None and si != only:
            continue
        per = {m: np.zeros((N_SPLITS, 5)) for m in METHODS}
        zero_frac = np.zeros((N_SPLITS, 2))
        for rep in range(N_SPLITS):
            rng = np.random.default_rng(np.random.SeedSequence([master, si, rep]))
            X, group, truth = make_table(counts, rng, **kw)
            tested = (X > 0).mean(axis=0) >= DA.PREV_FILTER
            zero_frac[rep] = [(X[group == 0][:, tested] == 0).mean(), (X[group == 1][:, tested] == 0).mean()]
            for mi, m in enumerate(METHODS):
                mrng = np.random.default_rng(np.random.SeedSequence([master, si, rep, 1000 + mi]))
                d = RMW.rmw_discoveries(X, group, mrng, alpha=ALPHA, prev_filter=DA.PREV_FILTER) if m == "RM-W" else DA.discoveries(m, X, group, mrng)
                tp, fp = int((d & truth).sum()), int((d & ~truth).sum())
                tt = truth & tested                      # power is over truly differential taxa that are testable
                per[m][rep] = [fp / max(tp + fp, 1), (int((d & tt).sum()) / int(tt.sum())) if tt.any() else 0.0, float(fp > 0), tp + fp, fp]
        row = {"scenario": si, "label": label, **kw, "n_splits": N_SPLITS,
               "mean_zero_fraction_g0": round(float(zero_frac[:, 0].mean()), 3), "mean_zero_fraction_g1": round(float(zero_frac[:, 1].mean()), 3),
               "methods": {}}
        for m in METHODS:
            a = per[m]
            se = a[:, 0].std(ddof=1) / np.sqrt(N_SPLITS)
            row["methods"][m] = {"FDR_mean_FDP": round(float(a[:, 0].mean()), 4), "FDR_lower95_one_sided": round(float(a[:, 0].mean() - 1.645 * se), 4),
                                 "FDR_violation_detected": bool(a[:, 0].mean() - 1.645 * se > ALPHA),
                                 "power_mean_TPR": round(float(a[:, 1].mean()), 4),
                                 "frac_splits_with_any_false_discovery": round(float(a[:, 2].mean()), 4),
                                 "mean_discoveries": round(float(a[:, 3].mean()), 2), "mean_false_discoveries": round(float(a[:, 4].mean()), 2)}
        out.append(row)
        print(f"{si} {label}: " + " | ".join(f"{m} FDR {row['methods'][m]['FDR_mean_FDP']:.3f} pow {row['methods'][m]['power_mean_TPR']:.3f} falseD {row['methods'][m]['mean_false_discoveries']:.1f}" for m in METHODS), flush=True)
    return out


BLOCKS = {"main": (SCENARIOS, MASTER), "posthoc": (POSTHOC_SCENARIOS, POSTHOC_MASTER)}


def part_path(block: str, si: int) -> pathlib.Path:
    return HERE / f"rmw_realdata_part_{block}_{si}.json"


def run_one(counts, block: str, si: int) -> None:
    scenarios, master = BLOCKS[block]
    row = run_block(counts, scenarios, master, only=si)[0]
    with open(part_path(block, si), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(row, fh, indent=1)
        fh.write("\n")


def merge(counts, ticks, taxa) -> int:
    dom = int(np.argmax(counts.sum(axis=0)))
    rows = {b: [json.loads(part_path(b, si).read_text(encoding="utf-8")) for si in range(len(BLOCKS[b][0]))] for b in BLOCKS}
    result = {"problem_id": "LIFE-20128", "purpose": "semi-synthetic real-data test of RM-W version 4; truth by construction (random split + binomial thinning)",
              "method_version": 4,
              "data": {"n_ticks": len(ticks), "n_asv": len(taxa), "dominant_asv": taxa[dom],
                       "dominant_share_median": round(float(np.median(counts[:, dom] / counts.sum(axis=1))), 3),
                       "sha256_tick_counts_by_tick_csv": hashlib.sha256((HERE / "tick_counts_by_tick.csv").read_bytes()).hexdigest()},
              "config": {"master_seed": MASTER, "n_splits": N_SPLITS, "alpha": ALPHA, "fold": FOLD, "prevalence_filter": DA.PREV_FILTER,
                         "rmw": {"REF_FRAC": RMW.REF_FRAC, "DOM_CAP": RMW.DOM_CAP, "BIAS_EST": RMW.BIAS_EST, "SYMMETRIC_ELIGIBILITY": RMW.SYMMETRIC_ELIGIBILITY,
                                 "TEST": RMW.TEST, "N_DRAWS": RMW.N_DRAWS}},
              "environment": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__},
              "scenarios": rows["main"],
              "posthoc_power_scenarios": rows["posthoc"]}
    with open(HERE / "rmw_realdata_results.json", "w", encoding="utf-8", newline="\n") as fh:
        json.dump(result, fh, indent=1)
        fh.write("\n")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--scenario", help="run one scenario, e.g. main:3 or posthoc:1, and write its part file")
    ap.add_argument("--merge", action="store_true", help="combine the part files into rmw_realdata_results.json")
    args = ap.parse_args()
    counts, ticks, taxa = load_counts()
    if args.scenario:
        block, si = args.scenario.split(":")
        run_one(counts, block, int(si))
        return 0
    if not args.merge:
        for block in BLOCKS:
            for si in range(len(BLOCKS[block][0])):
                run_one(counts, block, si)
    return merge(counts, ticks, taxa)


if __name__ == "__main__":
    sys.exit(main())
