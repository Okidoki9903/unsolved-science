"""Rebuild the anatomy and body-mass inputs and verify whole-order forecasts."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
SOURCES = [
    (
        "stanchak_original_supplement.zip",
        "https://pmc-oa-opendata.s3.amazonaws.com/PMC7751001.1/obaa024_supplementary_data.zip",
        "5a0a5f80cf6a30daf9518e4483776df4cd8ca054b45a67e8cff593dc957750ef",
    ),
    (
        "avonet_v7.xlsx",
        "https://api.figshare.com/v2/file/download/34480856",
        "eb645e83dddb40f1654a3e8d721998dbca76eff540231b7b809267c1e96f8d3e",
    ),
]


def fetch(cache, name, url, expected):
    path = cache / name
    if not path.exists():
        tmp = path.with_suffix(path.suffix + ".part")
        try:
            req = Request(
                url, headers={"User-Agent": "Avian-anatomy-archive-replay/1.0"}
            )
            with urlopen(req, timeout=120) as response, tmp.open("wb") as output:
                shutil.copyfileobj(response, output)
            with tmp.open("rb") as f:
                if file_digest(f, "sha256").hexdigest() != expected:
                    raise ValueError(f"Unexpected original {name}")
            tmp.replace(path)
        finally:
            tmp.unlink(missing_ok=True)
    with path.open("rb") as f:
        if file_digest(f, "sha256").hexdigest() != expected:
            raise ValueError(f"Bad cache for {name}")
    return path


def metrics(path):
    s = json.loads(path.read_text())
    g = s["data_grain"]
    m = {
        v["model"]: v
        for v in s["heldout_metrics"]
        if v["dataset"] == "all_species" and v["lambda"] == 1
    }
    baseline = m["mass_quadratic"]
    added = m["mass_quadratic_perch"]
    ci = s["conditional_frozen_prediction_order_bootstrap_95pct_intervals"][
        "lambda1_mass_quadratic_perch_joint_RMSE_gain"
    ]
    return dict(
        specimens=g["specimens"],
        species=g["species"],
        orders=g["orders"],
        orders_with_both_labels=len(g["orders_containing_both_perching_labels"]),
        baseline_log_prominence_rmse=baseline["RMSE_log_prominence"],
        with_perching_log_prominence_rmse=added["RMSE_log_prominence"],
        baseline_log_expansion_rmse=baseline["RMSE_log_expansion"],
        with_perching_log_expansion_rmse=added["RMSE_log_expansion"],
        baseline_joint_standardized_rmse=baseline["joint_standardized_RMSE"],
        with_perching_joint_standardized_rmse=added["joint_standardized_RMSE"],
        conditional_joint_RMSE_gain_lower=ci[0],
        conditional_joint_RMSE_gain_upper=ci[1],
    )


def run(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    supplement, mass = [fetch(cache, *entry) for entry in SOURCES]
    data = out / "input"
    results = out / "results"
    for name, args in [
        (
            "prepare_inputs.py",
            ["--supplement", supplement, "--avonet", mass, "--out", data],
        ),
        ("analyze_lso.py", ["--input-dir", data, "--out", results]),
        (
            "verify_lso.py",
            [
                "--input-dir",
                data,
                "--results",
                results,
                "--supplement",
                supplement,
                "--avonet",
                mass,
                "--receipt",
                out / "verification.json",
            ],
        ),
        ("plot_lso.py", ["--results", results, "--out", out / "figure.png"]),
    ]:
        subprocess.run([sys.executable, HERE / name, *args], check=True)
    actual = metrics(results / "results.json")
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - v) > 1e-8 for k, v in expected.items()
    ):
        raise ValueError("Recomputed morphology forecasts differ")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    run(a.cache.resolve(), a.out.resolve())
