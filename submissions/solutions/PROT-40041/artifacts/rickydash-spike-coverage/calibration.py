"""Evaluate the prespecified complete-data version of the upstream decision rule."""
import argparse
import csv
import itertools
import math
import re
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.special import stdtr
from scipy.stats import false_discovery_control

from audit import STUDIES, TAGGED, dose, inputs, recipes, tsv


YEAST = re.compile(r"(?:sp|tr)\|([A-Z0-9]+(?:-\d+)?)\|[^|;]+_YEAST")


def run_totals(path, targets):
    features = defaultdict(list)
    runs = defaultdict(set)
    with path.open() as f:
        for row in csv.DictReader(f):
            level, run = dose(row["Condition"]), row["Reference"]
            runs[level].add(run)
            name = row["ProteinName"]
            spike, background = TAGGED.fullmatch(name), YEAST.fullmatch(name)
            if spike and spike[1] in targets:
                accession = spike[1]
            elif background:
                accession = background[1]
                assert accession not in targets
            else:
                continue
            value = float(row["Intensity"])
            if math.isfinite(value) and value > 0:
                features[accession, run].append(value)
    assert all(len(group) == 3 for group in runs.values())
    assert sum(map(len, runs.values())) == len(set.union(*runs.values()))
    return {key: math.log2(math.fsum(vals)) for key, vals in features.items()}, runs


def test(complete, center):
    values = complete - np.median(complete, axis=0) if center else complete
    lo, hi = values[:, :3], values[:, 3:]
    fc = hi.mean(axis=1) - lo.mean(axis=1)
    pooled = (lo.var(axis=1, ddof=1) + hi.var(axis=1, ddof=1)) / 2
    prior = np.sort(pooled)[len(pooled) // 2]
    variance = (6 * prior + 4 * pooled) / 10
    assert np.all(variance > 0)
    statistic = np.abs(fc) / np.sqrt(variance * 2 / 3)
    p = np.maximum(1e-15, 2 * stdtr(10, -statistic))
    return fc, false_discovery_control(p, method="bh")


def quantify(study, totals, runs, targets):
    summaries, target_rows = [], []
    accessions = sorted({name for name, _ in totals})
    for low, high in itertools.combinations(sorted(runs), 2):
        if high != 2 * low:
            continue
        files = sorted(runs[low]) + sorted(runs[high])
        ids = [p for p in accessions if all((p, r) in totals for r in files)]
        observed = np.array([[totals[p, r] for r in files] for p in ids])
        positive = np.array([p in targets for p in ids])
        for scale in ("deposited", "median_centered"):
            common = dict(study=study, low=low, high=high, scale=scale)
            fc, q = test(observed, scale == "median_centered")
            index = {p: i for i, p in enumerate(ids)}
            for target in sorted(targets):
                i = index.get(target)
                target_rows.append(dict(**common, accession=target, complete=int(i is not None),
                    log2fc="NA" if i is None else f"{fc[i]:.12g}",
                    q="NA" if i is None else f"{q[i]:.12g}"))
            for rule in ("BH", "BH_and_twofold"):
                calls = q <= 0.05
                if rule == "BH_and_twofold":
                    calls &= np.abs(fc) >= 1.0
                tp = int(np.sum(calls & positive))
                fp = int(np.sum(calls & ~positive))
                summaries.append(dict(**common, rule=rule, tested=len(ids),
                    eligible_spikes=int(positive.sum()), tp=tp, fp=fp,
                    reverse_spikes=int(np.sum(calls & positive & (fc < 0))),
                    sensitivity=f"{tp/len(targets):.8f}", fdp=f"{fp/max(1, tp+fp):.8f}",
                    both_thresholds=int(tp/len(targets) >= .65 and fp/max(1, tp+fp) <= .05)))
    return summaries, target_rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data-dir", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    inputs(args.data_dir)
    targets = recipes(args.data_dir / "ups1dat.pdf")["updated"]
    summaries, rows = [], []
    for study in STUDIES:
        totals, runs = run_totals(args.data_dir / (study + ".csv"), targets)
        results, target_rows = quantify(study, totals, runs, targets)
        summaries.extend(results)
        rows.extend(target_rows)
    args.out.mkdir(parents=True, exist_ok=True)
    tsv(args.out / "calibration.tsv", summaries, "study low high scale rule tested eligible_spikes tp fp reverse_spikes sensitivity fdp both_thresholds")
    tsv(args.out / "calibration_targets.tsv", rows, "study low high scale accession complete log2fc q")


if __name__ == "__main__":
    main()
