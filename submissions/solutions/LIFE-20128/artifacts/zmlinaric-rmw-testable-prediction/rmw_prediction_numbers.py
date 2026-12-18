#!/usr/bin/env python3
"""Numbers behind the single-experiment thresholds of the prediction card.

Real-data scenario "no signal, dominant load x10" of rmw_realdata.py (same seeds, same tables):
per random assignment, how many ASVs that did NOT change does each method report at BH 5%?
Run: python rmw_prediction_numbers.py -> rmw_prediction_numbers.json  (about 5 minutes)
"""
from __future__ import annotations

import json
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import da_audit as DA  # noqa: E402
import rmw as RMW  # noqa: E402
import rmw_realdata as RD  # noqa: E402

SI = 2
label, kw = RD.SCENARIOS[SI]
assert label == "no signal, dominant load x10"
counts, _, _ = RD.load_counts()
fd = {m: [] for m in RD.METHODS}
for rep in range(RD.N_SPLITS):
    rng = np.random.default_rng(np.random.SeedSequence([RD.MASTER, SI, rep]))
    X, group, truth = RD.make_table(counts, rng, **kw)
    for mi, m in enumerate(RD.METHODS):
        mrng = np.random.default_rng(np.random.SeedSequence([RD.MASTER, SI, rep, 1000 + mi]))
        d = RMW.rmw_discoveries(X, group, mrng, alpha=RD.ALPHA, prev_filter=DA.PREV_FILTER) if m == "RM-W" else DA.discoveries(m, X, group, mrng)
        fd[m].append(int((d & ~truth).sum()))
fd = {m: np.asarray(v) for m, v in fd.items()}
a = fd["RM-W"] <= 1
b = (fd["TSS-W"] >= 3) | (fd["CLR-W"] >= 3)
out = {"scenario": label, "n_assignments": RD.N_SPLITS,
       "false_discoveries_per_assignment": {m: {"mean": round(float(v.mean()), 3), "q05": float(np.quantile(v, 0.05)), "median": float(np.median(v)),
                                                "q95": float(np.quantile(v, 0.95)), "max": int(v.max()),
                                                "frac_ge_3": round(float((v >= 3).mean()), 4), "frac_le_1": round(float((v <= 1).mean()), 4)} for m, v in fd.items()},
       "frac_a_RMW_at_most_1": round(float(a.mean()), 4),
       "frac_b_TSS_or_CLR_at_least_3": round(float(b.mean()), 4),
       "frac_a_and_b": round(float((a & b).mean()), 4)}
with open(HERE / "rmw_prediction_numbers.json", "w", encoding="utf-8", newline="\n") as fh:
    fh.write(json.dumps(out, indent=1) + "\n")
print(json.dumps(out, indent=1))
