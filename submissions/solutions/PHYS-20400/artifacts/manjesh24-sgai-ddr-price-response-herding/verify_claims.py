#!/usr/bin/env python3
"""
Self-check for the SGAI-DDR results shipped with this submission.

It re-derives every headline number from the *per-scenario records* in
`results.json` (not from the pre-computed summary), and asserts the claims
made in the submission:

  1. the summary block agrees with a fresh computation over the raw records;
  2. the learned controllers beat the public baseline `tou_greedy` on every
     held-out scenario at every coupling level (paired win rate == 1);
  3. the learned controllers do not amplify the network peak (PAF <= 1);
  4. the price elasticity of the tariff-following rule grows like 1/eps while
     the learned controller's stays bounded.

Usage:  python verify_claims.py [results.json]
Exit code 0 = all claims reproduce.
"""
from __future__ import annotations

import json
import math
import sys


def mean_ci(values):
    n = len(values)
    m = sum(values) / n
    if n < 2:
        return m, 0.0
    sd = math.sqrt(sum((v - m) ** 2 for v in values) / (n - 1))
    return m, 1.96 * sd / math.sqrt(n)


def main() -> int:
    path = sys.argv[1] if len(sys.argv) > 1 else "results.json"
    d = json.load(open(path, encoding="utf-8"))
    by = d["by_lambda"]
    lams = d["config"]["lambdas"]
    failures = []

    # 1. summary agrees with the raw records  (summary is {lambda: {controller: stats}})
    for lam in lams:
        key = f"{lam:.2f}"
        for name, stats in d["summary"][key].items():
            rows = by[key][name]
            m, ci = mean_ci([r["cost"] for r in rows])
            if abs(m - stats["cost_mean"]) > 1e-6 or abs(ci - stats["cost_ci95"]) > 1e-6:
                failures.append(f"summary mismatch {name} {key}: {m} vs {stats['cost_mean']}")
    print(f"[1] summary block reproduces from raw records: "
          f"{'OK' if not failures else 'FAIL'}")

    # 2. learned controllers beat the public baseline on every scenario
    for name in ("learned_local", "learned_coordinated"):
        for lam in lams:
            key = f"{lam:.2f}"
            base = by[key]["tou_greedy"]
            other = by[key][name]
            wins = sum(1 for b, o in zip(base, other) if o["cost"] < b["cost"])
            if wins != len(base):
                failures.append(f"{name} at lambda={key} wins only {wins}/{len(base)}")
            print(f"[2] {name:22s} lambda={key}: cheaper than tou_greedy in "
                  f"{wins}/{len(base)} held-out scenarios")

    # 3. no peak amplification
    for name in ("learned_local", "learned_coordinated"):
        for lam in lams:
            key = f"{lam:.2f}"
            paf = max(r["paf"] for r in by[key][name])
            if paf > 1.0:
                failures.append(f"{name} at lambda={key} amplifies the peak (PAF {paf:.3f})")
    print("[3] learned controllers never amplify the peak (PAF <= 1): "
          f"{'OK' if not any('amplifies' in f for f in failures) else 'FAIL'}")

    # 4. elasticity scaling
    el = d["elasticity"]
    keys = sorted(el["naive_tou_greedy"], key=lambda x: float(x))   # smallest eps first
    naive = [el["naive_tou_greedy"][k] for k in keys]
    learned = [el["learned_local"][k] for k in keys]
    # the elasticity of the tariff-following rule must grow like 1/eps: check the
    # two smallest perturbations, where the asymptotic regime holds.
    ratio_eps = float(keys[1]) / float(keys[0])
    growth = naive[0] / naive[1]
    if growth < 0.5 * ratio_eps:
        failures.append(f"naive elasticity does not grow like 1/eps: {growth} < {ratio_eps}")
    # the learned controller's elasticity must stay bounded as eps -> 0
    if max(learned) / min(learned) > 10.0:
        failures.append(f"learned elasticity is not bounded: {max(learned)} vs {min(learned)}")
    rel = max(learned) / max(naive)
    if rel > 1e-3:
        failures.append(f"learned elasticity is not bounded relative to the naive rule: {rel}")
    print(f"[4] naive elasticity grows {growth:.3g}x when eps shrinks {ratio_eps:.3g}x "
          f"(1/eps); learned elasticity stays within {max(learned) / min(learned):.3g}x "
          f"(max learned / max naive = {rel:.2e}): {'OK' if not failures else 'FAIL'}")

    print()
    if failures:
        for f in failures:
            print("FAIL:", f)
        return 1
    print("all claims reproduce")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
