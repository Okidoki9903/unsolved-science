"""Replay the measured eggshell heating benchmark and verify all scalar predictions."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def metrics(result):
    design = result["design"]
    models = result["models"]
    core = result["interior_surface_check"]
    ci = result["conditional_stratified_egg_bootstrap_95pct_intervals"]

    def error(name):
        return models[name]["heldout_chicken_metrics"]["rmse"]

    return dict(
        training_eggs=design["paired_training_chickens"],
        heldout_eggs=design["heldout_chickens"],
        mass_only_rmse_c=error("mass_only"),
        mass_brightness_rmse_c=error("brightness"),
        colour_class_only_rmse_c=error("colour_class_only"),
        gain_over_colour_class_lower=ci["test_rmse_gain_brightness_over_class_only"][0],
        gain_over_colour_class_upper=ci["test_rmse_gain_brightness_over_class_only"][1],
        separate_core_eggs=core["distinct_eggs"],
        surface_excess_contrast_c=core[
            "equal_time_mean_surface_minus_interior_contrast"
        ],
    )


def main(archive, out):
    archive.parent.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    for script, args in [
        (
            "prepare_data.py",
            ["--archive", archive, "--download", "--out", out / "input"],
        ),
        (
            "analyze_thermal.py",
            ["--input-dir", out / "input", "--out", out / "results"],
        ),
        ("verify_thermal.py", ["--bundle", out, "--archive", archive]),
        ("figure.py", [out]),
    ]:
        subprocess.run([sys.executable, HERE / script, *args], check=True)
    actual = metrics(json.loads((out / "results/results.json").read_text()))
    expected = json.loads((HERE / "benchmark.json").read_text())
    for key, number in actual.items():
        if abs(number - expected[key]) > 1e-9:
            raise ValueError(f"Benchmark mismatch for {key}")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")
    print(json.dumps(actual, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    main(args.archive, args.out)
