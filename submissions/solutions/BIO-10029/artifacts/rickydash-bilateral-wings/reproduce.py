"""Rebuild cross-imaging bilateral wing agreement from two original sources."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def benchmark(out):
    d = json.loads((out / "results.json").read_text())
    check = json.loads((out / "verification.json").read_text())
    prim = d["drosophila"]["size_both_magnifications"]["equal_group_weight"]
    return dict(
        fruit_flies=prim["flies"],
        size_variance_reduction_percent=prim["percent_reduction"],
        shape_variance_reduction_percent=d["drosophila"]["shape_48_points"][
            "equal_group_weight"
        ]["percent_reduction"],
        usual_settings_flies=d["posthoc_settings"]["size_canonical_settings"][
            "equal_group_weight"
        ]["flies"],
        usual_settings_reduction_percent=d["posthoc_settings"][
            "size_canonical_settings"
        ]["equal_group_weight"]["percent_reduction"],
        fulgens_reduction_percent=d["sepsis_size"]["groups"][
            "Sepsis_fulgens (Zurich, Switzerland)"
        ]["percent_reduction"],
        punctum_reduction_percent=d["sepsis_size"]["groups"][
            "Sepsis_punctum (Zurich, Switzerland)"
        ]["percent_reduction"],
        primary_different_fly_pairs=check["primary_and_sensitivity_checks"][
            "size_both_magnifications"
        ]["distinct_ordered_fly_pairs"],
    )


def main(cache, out):
    for script, args in [
        ("bilateral.py", [cache, out]),
        ("check.py", [cache, out]),
        ("figure.py", [out]),
    ]:
        subprocess.run([sys.executable, HERE / script, *args], check=True)
    actual = benchmark(out)
    target = json.loads((HERE / "benchmark.json").read_text())
    if set(actual) != set(target) or any(
        abs(v - target[k]) > 1e-8 for k, v in actual.items()
    ):
        raise ValueError("Reconstructed bilateral variance comparison differs")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")
    print(json.dumps(actual, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache, a.out)
