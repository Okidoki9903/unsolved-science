"""Fetch original butterfly observations, reconstruct the circular scores, and verify them."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    data = out / "data"
    data.mkdir(parents=True, exist_ok=True)
    for script, args in [
        (
            "download_and_extract",
            ["--source-dir", cache, "--csv", data / "animal_orientations.csv"],
        ),
        ("analyze", ["--root", out]),
        (
            "verify",
            [
                "--root",
                out,
                "--source",
                cache / "Magnetic_studies_All_data_Shively-Moore_et_al.xlsx",
                "--output",
                out / "results/verification.json",
            ],
        ),
    ]:
        subprocess.run(
            [sys.executable, HERE / "code" / f"{script}.py", *args], check=True
        )
    r = json.loads((out / "results/results.json").read_text())
    p = r["primary_heldout"]
    s = r["complete_case_sensitivity"]
    e = p["mean_absolute_error_deg"]
    n = r["denominators"]
    actual = dict(
        initial_observations=n["initial_headings"],
        complete_records=n["three_field_complete"],
        followups=n["later_headings"],
        persistence_mae_deg=e["compass"],
        reflection_mae_deg=e["opposite_lateral"],
        upright_mae_deg=e["upright"],
        reflection_minus_persistence=p["opposite_minus_compass_deg"],
        upright_minus_persistence=p["upright_minus_compass_deg"],
        complete_reflection_minus_persistence=s["opposite_minus_compass_deg"],
        cold_difference=r["temperature_observed_difference"][
            "cold_minus_control_lateral_change"
        ],
    )
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - expected[k]) > 1e-8 for k in expected
    ):
        raise ValueError("Aggregate results differ from the benchmark")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache.resolve(), a.out.resolve())
