#!/usr/bin/env python3
"""Summarize monthly diagnostics and compare matched winter contrasts."""

import argparse
import csv
import json
from pathlib import Path

import numpy as np


DIAGNOSTICS = ("v_band_area", "v_band_peak", "eke_band_area", "eke_band_peak",
               "v_diff24_area", "v_diff24_peak", "mean_u_peak")
MAIN_SECTORS = ("central_pacific_250", "north_atlantic_250")
COMPARE = (("v_band_area", "v_band_peak"), ("v_band_area", "eke_band_area"),
           ("v_band_area", "v_diff24_area"))
COMPONENTS = ("v_diff24_bp_area", "v_diff24_low_area", "v_diff24_high_area",
              "v_diff24_cross_area")


def pairs(winters, years, sector, name):
    values = [[winters[year][mo][sector][name] for mo in ("11", "3", "1", "2")]
              for year in years]
    baseline = np.asarray(values)[:, :2].mean(axis=1)
    center = np.asarray(values)[:, 2:].mean(axis=1)
    return baseline, center


def contrast(winters, years, sector, name):
    baseline, center = pairs(winters, years, sector, name)
    amplitude = (center.mean() - baseline.mean()) * 100 / baseline.mean()
    return float(amplitude), int(np.count_nonzero(center < baseline))


def sign_disagreements(winters, years, sector, first, second):
    a, b = pairs(winters, years, sector, first)
    c, d = pairs(winters, years, sector, second)
    return [int(year) for year, one, two in zip(years, b - a, d - c) if one * two < 0]


def table_comparison(datasets):
    coarse, fine = datasets["coarse"]["winters"], datasets["fine"]["winters"]
    all_years = sorted(coarse)
    matched = sorted(fine)
    sectors = sorted(coarse[all_years[0]]["1"])
    comparisons = [("coarse all", coarse, all_years),
                   ("coarse early", coarse, all_years[:10]),
                   ("coarse late", coarse, all_years[10:]),
                   ("coarse matched", coarse, matched),
                   ("fine matched", fine, matched)]
    for label, winters, years in comparisons:
        print(f"\n{label}, {len(years)} winters. Change (%), number below shoulders.")
        for sector in sectors:
            values = [contrast(winters, years, sector, x) for x in DIAGNOSTICS]
            print(f"{sector:22s}", " ".join(f"{amp:+7.2f} ({n:2d})" for amp, n in values))
        print("Opposite signs on the same winters")
        for sector in MAIN_SECTORS:
            for first, second in COMPARE:
                disagree = sign_disagreements(winters, years, sector, first, second)
                print(f"{sector:22s} {first:12s} vs {second:12s} "
                      f"{len(disagree)}/{len(years)}", disagree)
            baseline, center = pairs(winters, years, sector, "v_diff24_area")
            components = [pairs(winters, years, sector, name) for name in COMPONENTS]
            changes = [float((b - a).mean()) for a, b in components]
            np.testing.assert_allclose(sum(changes), (center - baseline).mean(), atol=1e-10)
            relative = [float(100 * change / baseline.mean()) for change in changes]
            print(f"{sector:22s} 24h components (pp of total shoulder mean; "
                  "band, low, high, cross)", [round(x, 4) for x in relative])


def export(datasets, output):
    output.mkdir(parents=True, exist_ok=True)
    columns = sorted(datasets["coarse"]["winters"]["2000"]["1"]["central_pacific_250"])
    with (output / "monthly.csv").open("w", newline="") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(["grid", "winter_start_year", "month", "sector_level", *columns])
        for grid, dataset in sorted(datasets.items()):
            for year, months in sorted(dataset["winters"].items()):
                for month, sectors in sorted(months.items(), key=lambda item: int(item[0])):
                    for sector, values in sorted(sectors.items()):
                        writer.writerow([grid, year, month, sector]
                                        + [f"{values[c]:.8f}" for c in columns])

    objects = [(digest, dataset["base"] + key)
               for dataset in datasets.values() for key, digest in dataset["sha256"].items()]
    (output / "inputs.sha256").write_text(
        "".join(f"{digest}  {url}\n" for digest, url in sorted(objects, key=lambda x: x[1]))
    )
    print(f"Fingerprinted {len(objects)} source objects")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, nargs="+")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    datasets = {}
    for path in args.inputs:
        datasets.update(json.loads(path.read_text()))
    table_comparison(datasets)
    if args.export:
        export(datasets, args.export)


if __name__ == "__main__":
    main()
