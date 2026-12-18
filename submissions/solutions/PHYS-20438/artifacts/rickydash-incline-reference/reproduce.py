"""Rebuild and audit held-out sagittal gait references from the original HDF5 recording."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
SOURCE_SHA = "c83cad34fca5748dd565c212a335658c2e7ea0a5be1b162c6b7d70b010c03dae"


def benchmark(analysis, audit):
    def rmse(mode, joint, method):
        return analysis["summary"][mode][joint][method]["mean_participant_rmse_degrees"]

    return {
        "participants": analysis["counts"]["participants"],
        "heldout_nonlevel_leg_strides": analysis["counts"][
            "tested_distinct_leg_strides"
        ],
        "interpolation_ankle_level_rmse": rmse(
            "interpolation", "ankle", "level_speed_matched"
        ),
        "interpolation_ankle_linear_rmse": rmse(
            "interpolation", "ankle", "incline_linear"
        ),
        "interpolation_knee_level_rmse": rmse(
            "interpolation", "knee", "level_speed_matched"
        ),
        "interpolation_knee_linear_rmse": rmse(
            "interpolation", "knee", "incline_linear"
        ),
        "ankle_participants_improving": analysis["paired_vs_level"]["interpolation"][
            "ankle"
        ]["incline_linear"]["participants_improved"],
        "knee_participants_improving": analysis["paired_vs_level"]["interpolation"][
            "knee"
        ]["incline_linear"]["participants_improved"],
        "extrapolation_knee_rmse": rmse("extrapolation", "knee", "incline_linear"),
        "extrapolation_knee_same_condition_rmse": rmse(
            "extrapolation", "knee", "condition_matched"
        ),
        "joint_samples_directly_checked": audit["source_joint_angle_samples_compared"],
    }


def main(source, out):
    source = source.resolve()
    out = out.resolve()
    if out == HERE or out in HERE.parents:
        raise ValueError("Use a separate directory for generated files")
    out.mkdir(parents=True, exist_ok=True)
    for folder in ["code", "results"]:
        (out / folder).mkdir(exist_ok=True)
    for item in [
        *sorted(HERE.glob("protocol*.json")),
        *sorted((HERE / "results").glob("*freeze*.json")),
        *sorted((HERE / "code").glob("*.py")),
    ]:
        shutil.copyfile(item, out / item.relative_to(HERE))

    def run(name, *args, **opts):
        return subprocess.run(
            [sys.executable, out / "code" / name, *args], check=True, **opts
        )

    source_receipt = json.loads(
        run("fetch_data.py", "--output", source, capture_output=True, text=True).stdout
    )
    if source_receipt["sha256"] != SOURCE_SHA:
        raise ValueError("Source file SHA-256 differs from the deposited version")
    run("extract_data.py", "--source", source)
    run("analyze.py")
    run("audit.py", "--source", source)
    run("plot_results.py")
    data = json.loads((out / "results/analysis.json").read_text())
    audit = json.loads((out / "results/audit_receipt.json").read_text())
    assert audit["status"] == "PASS" and audit["original_full_file_md5_verified"]
    actual = benchmark(data, audit)
    expected = json.loads((HERE / "benchmark.json").read_text())
    for key, value in actual.items():
        if abs(value - expected[key]) > 1e-8:
            raise ValueError(f"Reproduced value differs for {key}")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")
    print(json.dumps(actual, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.source, a.out)
