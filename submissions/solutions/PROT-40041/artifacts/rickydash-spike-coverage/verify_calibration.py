"""Check all archived target scores and decisions against the original t-tail and BH code."""
import argparse
import csv
import math
import runpy
import statistics
from pathlib import Path

import numpy as np
import pandas as pd

from audit import inputs


def read_tsv(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def matrix(path, standard):
    tab = pd.read_csv(path)
    assert not tab["Reference"].isna().any()
    tab["fmol"] = tab.Condition.str.extract(r"([\d.]+) (?:a|f)mol$")[0].astype(float)
    tab.loc[tab.Condition.str.endswith("amol"), "fmol"] /= 1000
    groups = tab.groupby("fmol").Reference.unique().to_dict()
    tag = tab.ProteinName.str.extract(r"^([A-Z0-9-]+)ups\|[^;|]+_HUMAN_UPS$")[0]
    yeast = tab.ProteinName.str.extract(r"^(?:sp|tr)\|([A-Z0-9-]+)\|[^;|]+_YEAST$")[0]
    tab["protein"] = tag.where(tag.isin(standard)).fillna(yeast)
    tab = tab[tab.protein.notna() & np.isfinite(tab.Intensity) & tab.Intensity.gt(0)]
    wide = tab.pivot_table(index="protein", columns="Reference", values="Intensity", aggfunc="sum")
    return np.log2(wide), groups


def check(args):
    inputs(args.cache)
    # inputs() verifies the immutable upstream source against the public SHA-256 before loading.
    original = runpy.run_path(str(args.cache / "prior_statistic.py"))
    artifact_dir = Path(__file__).resolve().parent
    truth = {r["accession"] for r in read_tsv(artifact_dir / "support.tsv") if r["updated"] == "1"}
    assert len(truth) == 48
    records = read_tsv(args.out / "calibration.tsv")
    targets = read_tsv(args.out / "calibration_targets.tsv")
    totals = 0
    for study in ("PXD001819", "PXD002099"):
        wide, groups = matrix(args.cache / (study + ".csv"), truth)
        for low in sorted(d for d in groups if d*2 in groups):
            cols = [*groups[low], *groups[low*2]]
            selected = wide[cols].dropna()
            for scale in ("deposited", "median_centered"):
                block = selected if scale == "deposited" else selected - selected.median()
                eff, var = [], []
                for values in block.itertuples(index=False, name=None):
                    lo, hi = values[:3], values[3:]
                    eff.append(statistics.mean(hi) - statistics.mean(lo))
                    var.append((statistics.variance(hi) + statistics.variance(lo)) / 2)
                prior = sorted(var)[len(var)//2]
                pvals = [original["t_cdf_two_sided_p"](abs(e) / math.sqrt((6*prior + 4*v)/10 * (2/3)), 10)
                         for e, v in zip(eff, var)]
                qvals = original["bh_adjust"](pvals)
                outcomes = dict(zip(block.index, zip(eff, qvals)))
                def in_group(row):
                    return row["study"] == study and float(row["low"]) == low and row["scale"] == scale
                subset = [r for r in targets if in_group(r)]
                assert {r["accession"] for r in subset} == truth and len(subset) == len(truth)
                for r in subset:
                    result = outcomes.get(r["accession"])
                    assert (result is not None) == (r["complete"] == "1")
                    if result is None:
                        assert (r["log2fc"], r["q"]) == ("NA", "NA")
                    else:
                        assert math.isclose(result[0], float(r["log2fc"]), abs_tol=2e-10)
                        assert math.isclose(result[1], float(r["q"]), abs_tol=5e-10, rel_tol=5e-7)
                matched = [r for r in records if in_group(r)]
                assert len(matched) == 2
                for r in matched:
                    calls = {a for a, (e,q) in outcomes.items()
                             if q <= .05 and (r["rule"] == "BH" or abs(e) >= 1)}
                    tp, fp = len(calls & truth), len(calls - truth)
                    reverse = sum(outcomes[a][0] < 0 for a in calls & truth)
                    assert tuple(int(r[k]) for k in ("tested","eligible_spikes","tp","fp","reverse_spikes")) == (
                        len(outcomes), len(outcomes.keys() & truth), tp, fp, reverse)
                    assert abs(float(r["sensitivity"]) - tp/48) < 5.1e-9
                    assert abs(float(r["fdp"]) - fp/max(1,tp+fp)) < 5.1e-9
                    assert int(r["both_thresholds"]) == (tp/48 >= .65 and fp/max(1,tp+fp) <= .05)
                totals += len(subset)
    assert totals == len(targets) == 672 and len(records) == 28
    print("Verified 672 target entries and all 28 decision summaries from the source inputs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    check(parser.parse_args())
