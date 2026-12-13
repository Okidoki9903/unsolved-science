#!/usr/bin/env python3
"""Compare two independently audited metric-pair campaigns and their raw bytes."""
import argparse
import hashlib
import json
from pathlib import Path


def load(path):
    return json.loads(Path(path).read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first_report", type=Path)
    parser.add_argument("second_report", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--published-results", type=Path,
                        help="Optionally check the copied small results against both completed runs")
    args = parser.parse_args()
    left, right = load(args.first_report), load(args.second_report)
    assert left["independent_verification_passed"] and right["independent_verification_passed"]
    assert left["work_dir"] != right["work_dir"]
    for key in ("stable_file_hashes", "valid_scores", "confusion_counts", "label_support",
                "accepted_old_robustness_outputs", "raw_nonfinite_values", "source_hashes_verified"):
        assert left[key] == right[key], key
    for report in (left, right):
        for path, expected in report["stable_file_hashes"].items():
            actual = hashlib.sha256((Path(report["work_dir"]) / path).read_bytes()).hexdigest()
            assert actual == expected, (report["work_dir"], path)
    envs = [load(Path(report["work_dir"]) / "results/environment.json") for report in (left, right)]
    assert envs[0]["packages"] == envs[1]["packages"]
    assert envs[0]["python"] == envs[1]["python"]
    hashes = left["stable_file_hashes"]
    small_results = {path.removeprefix("results/"): value for path, value in hashes.items()
                     if path.startswith("results/")}
    if args.published_results:
        for path, expected in small_results.items():
            assert hashlib.sha256((args.published_results / path).read_bytes()).hexdigest() == expected, path
    out = {
        "passed": True,
        "campaigns": [report["work_dir"] for report in (left, right)],
        "identical_stable_file_count": len(left["stable_file_hashes"]),
        "stable_file_hashes": left["stable_file_hashes"],
        "full_execution_h5ad_count": sum(path.endswith(".h5ad") for path in hashes),
        "small_results_stable_file_count": len(small_results),
        "small_results_h5ad_count": sum(path.endswith(".h5ad") for path in small_results),
        "full_input_h5ad_not_in_small_results_count": sum(path.endswith(".h5ad") and not path.startswith("results/") for path in hashes),
        "published_small_results_verified": bool(args.published_results),
        "published_results_directory": str(args.published_results) if args.published_results else None,
        "identical_valid_scores_and_all_recorded_outcomes": True,
        "identical_installed_package_versions": True,
        "environment_scope": "Fresh source clones and checked downloads; same installed metric-env, not independent Python environments",
        "excluded_from_byte_comparison": "Timing/resource records, logs, environment timestamps, and records containing absolute work paths",
    }
    args.output.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"passed": True, "identical_stable_file_count": out["identical_stable_file_count"]}))


if __name__ == "__main__":
    main()
