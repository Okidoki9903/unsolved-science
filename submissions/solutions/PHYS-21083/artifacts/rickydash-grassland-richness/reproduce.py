"""Rebuild the Jena forecasts, confirm plot design, and verify the paired error intervals."""

import argparse
import csv
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import urlopen

import numpy as np


HERE = Path(__file__).resolve().parent


def fetch(cache, row):
    path = cache / row["file"]
    if not path.exists():
        tmp = path.with_suffix(path.suffix + ".part")
        with urlopen(row["url"], timeout=90) as response, tmp.open("wb") as dest:
            shutil.copyfileobj(response, dest)
        with tmp.open("rb") as stream:
            if file_digest(stream, "sha256").hexdigest() != row["sha256"]:
                raise ValueError(f"Source hash changed: {path.name}")
        tmp.replace(path)
    with path.open("rb") as stream:
        if file_digest(stream, "sha256").hexdigest() != row["sha256"]:
            raise ValueError(f"Source hash changed: {path.name}")
    return path


def verify_intervals(out, primary):
    with (out / "predictions.csv").open(newline="") as stream:
        rows = [r for r in csv.DictReader(stream) if r["case"] == "primary"]
    names = sorted({r["plotcode"] for r in rows})
    years = sorted({int(r["year"]) for r in rows})
    blocks = {r["plotcode"]: r["block"] for r in rows}
    strata = [
        [i for i, plot in enumerate(names) if blocks[plot] == b]
        for b in sorted(set(blocks.values()))
    ]
    errors = np.zeros((len(names), len(years), 2))
    for r in rows:
        obs = float(r["observed"])
        errors[names.index(r["plotcode"]), years.index(int(r["year"]))] = [
            (float(r[m]) - obs) ** 2 for m in ("lag_block", "lag_block_richness")
        ]
    rng = np.random.default_rng(21083)
    estimates = [[], [], []]
    for _ in range(10000):
        picked = np.concatenate([rng.choice(s, len(s)) for s in strata])
        yb = rng.integers(0, len(years), size=len(years))
        pc = np.bincount(picked, minlength=len(names))
        yc = np.bincount(yb, minlength=len(years))
        for dest, wm in zip(
            estimates, [pc[:, None], yc[None, :], pc[:, None] * yc[None, :]]
        ):
            summed = (errors * wm[:, :, None]).sum(axis=(0, 1))
            dest.append(100 * (1 - np.sqrt(summed[1] / summed[0])))
    for tag, vals in zip(
        ("plot_stratified_by_block", "year", "crossed_plot_year"), estimates
    ):
        expected = primary["bootstrap"][tag]
        np.testing.assert_allclose(
            np.quantile(vals, [0.025, 0.975]),
            [expected["lower_95"], expected["upper_95"]],
            atol=1e-8,
            rtol=0,
        )


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    biomass, design = [
        fetch(cache, row) for row in json.loads((HERE / "sources.json").read_text())
    ]
    with biomass.open(newline="") as f:
        observed = {
            (r["plotcode"], r["block"], int(r["sowndiv"])) for r in csv.DictReader(f)
        }
    with design.open(newline="") as f:
        reference = {
            (r["plotcode"], r["block"], int(r["NumberSownSpecies"]))
            for r in csv.DictReader(f, delimiter="\t")
        }
    if len(observed) != 76 or not observed.issubset(reference):
        raise ValueError("The published plot designs disagree")
    subprocess.run(
        [sys.executable, HERE / "analyze.py", "--data", biomass, "--out", out],
        check=True,
    )
    subprocess.run(
        [
            sys.executable,
            HERE / "verify.py",
            "--data",
            biomass,
            "--results",
            out,
            "--receipt",
            out / "verification.json",
        ],
        check=True,
    )
    primary = json.loads((out / "summary.json").read_text())["primary"]
    verify_intervals(out, primary)
    model = {v["model"]: v for v in primary["models"]}
    boot = primary["bootstrap"]["plot_stratified_by_block"]
    actual = dict(
        plots=primary["n_plots"],
        test_plot_years=primary["n_test"],
        training_plot_years=primary["n_train"],
        rmse_lag_block=model["lag_block"]["rmse"],
        rmse_with_richness=model["lag_block_richness"]["rmse"],
        rmse_gain_percent=primary["relative_rmse_improvement_percent"],
        plot_bootstrap_lower=boot["lower_95"],
        plot_bootstrap_upper=boot["upper_95"],
        persistence_mae=model["persistence"]["mae"],
    )
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - expected[k]) > 1e-8 for k in expected
    ):
        raise ValueError("Forecast result differs")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache.resolve(), a.out.resolve())
