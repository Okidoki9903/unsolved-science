"""Reproduce the fossil-eye figure audit, spectral comparisons, and elemental mixture bounds."""

import csv
import json
from pathlib import Path
import argparse
from check_certificates import check
from sources import read_data
from fetch import verify
import element_mixtures
import figure4
import spectra


def output_csv(dir, name, rows):
    with (dir / name).open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def output_json(dir, name, value):
    (dir / name).write_text(json.dumps(value, indent=2, allow_nan=False) + "\n")


def run(data, out):
    verify(data)
    regions, energy, signals, shifts = read_data(data / "original.xlsx")
    graphic = figure4.analyze(
        {"author": data / "paper.pdf", "osti": data / "osti.pdf"},
        energy,
        signals,
        shifts,
    )
    spectral, cv = spectra.analyze(
        energy, signals, shifts, graphic["figures"]["author"]["arrows"][spectra.TARGET]
    )
    values, models, certs = element_mixtures.analyze(regions)
    control = next(k for k in spectral if k.startswith("near_edge"))
    assert sum(row["correct"] for row in cv if row["window"] == control) == 4
    out.mkdir(parents=True, exist_ok=True)
    output_json(out, "figure-registration.json", graphic)
    output_json(out, "spectral-comparisons.json", spectral)
    output_json(out, "exact-element-certificates.json", certs)
    output_csv(out, "held-out-spectra.csv", cv)
    output_csv(out, "regional-element-measurements.csv", values)
    output_csv(out, "element-mixture-fits.csv", models)
    check(data / "original.xlsx", out / "exact-element-certificates.json")
    print(
        "Checked both PDF editions, all 8 archived curves, 220 energy readings, and 48 elemental regions."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sources", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    run(a.sources, a.output)
