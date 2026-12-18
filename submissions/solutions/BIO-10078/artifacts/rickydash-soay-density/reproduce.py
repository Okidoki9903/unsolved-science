"""Rebuild each sheep forecast and its population-level uncertainty from original counts."""

import argparse
import csv
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def collect_metrics(results):
    model = json.loads((results / "results.json").read_text())
    controls = json.loads((results / "negative_controls.json").read_text())
    with (results / "heldout_predictions.csv").open(newline="") as stream:
        forecasts = list(csv.DictReader(stream))
    low, high = model["bootstrap"][0]["percentile_95pct"]["ricker_rmse_reduction_pct"]
    return {
        "training_transitions": model["training_transitions"],
        "held_out_transitions": model["test_transitions"],
        "underpredicted_ricker_counts": sum(float(row["ricker_log_error"]) < 0 for row in forecasts),
        "ricker_b_per_1000": model["coefficients"]["ricker_b_per_1000"],
        "rmse_log_count_drift": model["metrics"]["drift"]["rmse_log"],
        "rmse_log_count_ricker": model["metrics"]["ricker"]["rmse_log"],
        "rmse_log_count_gompertz": model["metrics"]["gompertz"]["rmse_log"],
        "ricker_excess_rmse_percent": -model["comparisons"]["ricker_rmse_reduction_pct"],
        "excess_rmse_lower_three_year_blocks": -high,
        "excess_rmse_upper_three_year_blocks": -low,
        "negative_slope_control_fraction_zero_log_noise": controls[0]["negative_ricker_coefficient_fraction"],
        "negative_slope_control_fraction_0_2_log_noise": controls[2]["negative_ricker_coefficient_fraction"],
    }


def main(cache, out):
    data = out / "data"
    data.mkdir(parents=True, exist_ok=True)
    source = cache / "HirtaPop_simplified.csv"
    subprocess.run([sys.executable, HERE / "download_counts.py", "--output", source], check=True)
    shutil.copyfile(source, data / source.name)
    with source.open(newline="") as stream:
        counts = sorted((int(r["HirtaCountYear"]), int(r["HirtaTotal"])) for r in csv.DictReader(stream))
    with (data / "annual_counts.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["year", "count", "source_file"])
        writer.writerows((year, count, source.name) for year, count in counts)
    subprocess.run([sys.executable, HERE / "analyze.py", "--root", out], check=True)
    subprocess.run([sys.executable, HERE / "verify.py", "--root", out,
                    "--output", out / "results" / "verification.json"], check=True)
    actual = collect_metrics(out / "results")
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(abs(actual[k] - v) > 1e-8 for k, v in expected.items()):
        raise ValueError("Recomputed forecasts differ from the reference values")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache.resolve(), args.out.resolve())
