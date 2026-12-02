"""Reproduce and audit the two distance metrics from archived vocal-tract data."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from fetch_sources import prepare


HERE = Path(__file__).resolve().parent


def main(cache, out):
    out.mkdir(parents=True, exist_ok=True)
    source_audit = prepare(cache)
    (out / "retrieval.json").write_text(json.dumps(source_audit, indent=2) + "\n")
    for script in ("posture", "independent"):
        subprocess.run([sys.executable, HERE / f"{script}.py", cache, out], check=True)
    subprocess.run([sys.executable, HERE / "figure.py", out], check=True)
    r = json.loads((out / "results.json").read_text())
    actual = dict(
        speakers=r["speakers"],
        frames=r["all_frames"],
        archived_distances=r["source_metric_check"]["distance_values"],
        laughter_frames=r["laughter_frames"],
        heldout_run_pairs=r["heldout_run_pairs"],
        l1_ratio=r["distance_to_vowels"]["L1"]["geometric_mean"],
        l2_ratio=r["distance_to_vowels"]["L2"]["geometric_mean"],
        l1_heldout_balanced_accuracy=r["heldout_run_balanced_accuracy"]["L1"],
        l2_heldout_balanced_accuracy=r["heldout_run_balanced_accuracy"]["L2"],
        changed_nearest_laughter_centers=r["own_centers_changed_choices"],
    )
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - expected[k]) > 1e-8 for k in expected
    ):
        raise ValueError("Reconstructed measurements differed from the reference")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache.resolve(), a.out.resolve())
