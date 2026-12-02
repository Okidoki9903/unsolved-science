"""Outer scanner holdout for weighting each worm's plate and scanner peers."""

import argparse
import csv
from collections import defaultdict
from hashlib import sha256
import io
import json
from math import fsum, sqrt
from pathlib import Path
from statistics import fmean
from zipfile import ZipFile


def main(archive, out):
    if (
        sha256(archive.read_bytes()).hexdigest()
        != "30eb8e7b9a19f172288cb0c1713a0e5ec20b40b95a6e0fa57cf8218d1415d018"
    ):
        raise ValueError("Unexpected source bytes")
    plates = defaultdict(list)
    devices = defaultdict(list)
    with ZipFile(archive) as f:
        key = next(
            n for n in f.namelist() if "/Figure2/" in n and n.endswith("=survival.csv")
        )
        for r in csv.DictReader(io.StringIO(f.read(key).decode())):
            if (
                r["Technique"],
                r["Censored"],
                r["Event Frequency"],
                r["Event Observation Type"],
            ) != ("Lifespan Machine", "0", "1", ""):
                continue
            d, p, y = r["Device"], r["Plate Name"], float(r["Age at Death (d) Raw"])
            plates[d, p].append(y)
            devices[d].append(y)
    cases = defaultdict(list)
    for (device, _), ages in plates.items():
        if len(ages) < 2:
            continue
        device_ages = devices[device]
        total_d, total_p = fsum(device_ages), fsum(ages)
        for y in ages:
            scanner = (total_d - y) / (len(device_ages) - 1)
            plate = (total_p - y) / (len(ages) - 1)
            cases[device].append((y - scanner, plate - scanner))
    terms = {
        d: (fmean(e * dx for e, dx in v), fmean(dx * dx for e, dx in v))
        for d, v in cases.items()
    }
    by_scanner = []
    for d, v in sorted(cases.items()):
        train = [s for s in terms if s != d]
        w = max(
            0,
            min(1, fsum(terms[s][0] for s in train) / fsum(terms[s][1] for s in train)),
        )
        baseline = fmean(e * e for e, dx in v)
        mixed = fmean((e - w * dx) ** 2 for e, dx in v)
        by_scanner.append(
            dict(
                scanner=d,
                held_out=len(v),
                plate_weight=w,
                baseline_mse=baseline,
                mixed_mse=mixed,
            )
        )
    n = sum(row["held_out"] for row in by_scanner)
    pooled = lambda k: sqrt(fsum(r["held_out"] * r[k] for r in by_scanner) / n)
    all_ages = [v for block in devices.values() for v in block]
    total_mean = fmean(all_ages)
    within_squares = 0.0
    for v in plates.values():
        average = fmean(v)
        within_squares += fsum((y - average) ** 2 for y in v)
    within_df = len(all_ages) - len(plates)
    within = within_squares / within_df
    total = fsum((y - total_mean) ** 2 for y in all_ages) / (len(all_ages) - 1)
    res = dict(
        folds=by_scanner,
        rmse_scanner_only=pooled("baseline_mse"),
        rmse_mixed=pooled("mixed_mse"),
        improved_scanners=sum(r["mixed_mse"] < r["baseline_mse"] for r in by_scanner),
        min_plate_weight=min(r["plate_weight"] for r in by_scanner),
        max_plate_weight=max(r["plate_weight"] for r in by_scanner),
        within_df=within_df,
        pooled_within_sample_variance=within,
        total_sample_variance=total,
        within_to_total_sample_variance_ratio=within / total,
    )
    out.write_text(json.dumps(res, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.archive, a.out)
