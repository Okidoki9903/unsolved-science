"""Build the aggregate temperature analysis, exhaustive independent check and figure."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def benchmark(folder):
    results = json.loads((folder / "results.json").read_text())
    verification = json.loads((folder / "verification.json").read_text())
    primary = results["paired"]["primary"]
    coverage = primary["observer_concentration"]
    exact = verification["primary_exact_clinician_bootstrap"]
    return dict(
        archive_visits=results["visits"],
        primary_people=primary["participants"],
        primary_clinicians=primary["matched_doctors"],
        primary_slope_c_per_decade=primary["interval_weighted_slope_c_per_decade"],
        largest_clinician_weight_share=coverage[
            "largest_elapsed_squared_weight_fraction"
        ],
        exact_clinician_resamples=exact["ordered_draws"],
        exact_clinician_lower=exact["exact_percentile_95"][0],
        exact_clinician_upper=exact["exact_percentile_95"][1],
        calendar_months_covering_both_methods=results["year_months_with_both_methods"],
    )


def main(source, out):
    for script, args in [
        ("pair_visits.py", [source, out]),
        ("check.py", [source, out]),
        ("figure.py", [out]),
    ]:
        subprocess.run([sys.executable, HERE / script, *args], check=True)
    result = benchmark(out)
    expected = json.loads((HERE / "benchmark.json").read_text())
    for key, value in result.items():
        if abs(value - expected[key]) > 1e-9:
            raise ValueError(f"Reconstructed temperature metric differs for {key}")
    (out / "benchmark.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    main(args.source, args.out)
