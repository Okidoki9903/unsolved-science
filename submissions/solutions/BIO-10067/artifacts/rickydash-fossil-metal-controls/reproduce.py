"""Rebuild Tully eye-metal transfer scores from the original CC0 measurements."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    raw = cache / "rogers_original.xlsx"
    subprocess.run([sys.executable, HERE / "prepare_data.py", "--out", raw], check=True)
    in_dir = out / "input"
    in_dir.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(raw, in_dir / raw.name)
    for script in ("analyze_metals.py", "plot_results.py"):
        shutil.copyfile(HERE / script, out / script)
    result_dir = out / "results"
    subprocess.run(
        [
            sys.executable,
            out / "analyze_metals.py",
            "--input",
            in_dir / raw.name,
            "--out",
            result_dir,
        ],
        check=True,
    )
    verification = subprocess.run(
        [sys.executable, HERE / "verify_metals.py", "--bundle", out],
        check=True,
        capture_output=True,
        text=True,
    )
    audit = json.loads(verification.stdout)
    (out / "verification.json").write_text(json.dumps(audit, indent=2) + "\n")
    subprocess.run([sys.executable, out / "plot_results.py"], check=True)
    r = json.loads((result_dir / "results.json").read_text())
    model = r["primary_fixed_setting"]
    actual = {
        "xrf_summary_rows": r["data_grain"]["XRF_rows"],
        "heldout_living_genera_correct": model["modern_holdout_correct"],
        "core_fossils_correct": model["core_fossils_correct"],
        "core_fossils_scored": model["core_fossils_total"],
        "expanded_fossils_correct": model["expanded_source_assigned_correct"],
        "predefined_settings": r["all_settings"],
        "settings_passing_core": r["all_settings_passing_core_gate"],
        "geometry_pairs": audit["geometry_pairs_checked"],
        "independently_checked_fossil_predictions": audit[
            "fossil_specimen_predictions_checked"
        ],
    }
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual != expected:
        raise ValueError("Reconstructed fossil control benchmark changed")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache.resolve(), a.out.resolve())
