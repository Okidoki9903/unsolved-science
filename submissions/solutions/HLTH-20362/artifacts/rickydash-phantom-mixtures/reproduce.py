"""Recompute the phantom benchmark and independently audit the fits against source images."""

import argparse
import json
import math
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def main(cache, output):
    cache, output = cache.resolve(), output.resolve()

    def run(script, *args):
        subprocess.run([sys.executable, ROOT / "code" / script, *args], check=True)

    run("fetch_data.py", "--cache-dir", cache)
    scans = cache / "PDFF_Phantom_Data/datasets"
    run("extract_data.py", "--dataset-dir", scans, "--output-dir", output / "data")
    pinned = json.loads((ROOT / "data/source_manifest.json").read_text())
    extracted = json.loads((output / "data/source_manifest.json").read_text())
    assert extracted == pinned, "Scan inventory or source hashes differ"
    run(
        "analyze.py",
        "--input",
        output / "data/roi_signals.json",
        "--output-dir",
        output / "results",
    )
    run("audit.py", "--source-dir", scans, "--run-dir", output)
    summary = json.loads((output / "results/summary.json").read_text())
    audit = json.loads((output / "results/audit_receipt.json").read_text())
    external = summary["primary_summary"]["external_site_holdout"]
    result = dict(
        acquisition_files=audit["full_source_files_verified"],
        complex_samples_compared_to_source=audit[
            "complex_samples_compared_to_full_source"
        ],
        independent_fits=audit["independent_primary_fit_count"],
        mixture_shift_ppm=summary["sensitivity"]["primary_mean_magnitude"]["delta_ppm"],
        held_out_curves=external["calibrated"]["n_roi_curves"],
        uncorrected_rmse_pp=external["standard_3p4ppm"]["rmse_pp"],
        learned_rmse_pp=external["calibrated"]["rmse_pp"],
        fixed_room_rmse_pp=external["fixed_room_3p5ppm"]["rmse_pp"],
        released_reconstruction_rmse_pp=external["released_reconstruction"]["rmse_pp"],
        pure_vial_objective_range=summary["pure_vial_null"]["range_sse"],
    )
    expected = json.loads((ROOT / "benchmark.json").read_text())
    assert result.keys() == expected.keys()
    for key, reference in expected.items():
        if key == "pure_vial_objective_range":
            assert result[key] <= 1e-12, (key, result[key])
        elif isinstance(reference, int):
            assert result[key] == reference, (key, result[key], reference)
        else:
            assert math.isclose(result[key], reference, rel_tol=2e-6, abs_tol=1e-7), (
                key,
                result[key],
                reference,
            )
    (output / "benchmark.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    main(args.cache, args.output)
