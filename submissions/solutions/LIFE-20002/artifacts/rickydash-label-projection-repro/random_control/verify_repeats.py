#!/usr/bin/env python3
"""Compare two independently audited random-control campaigns and stable bytes."""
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
                        help="Optionally verify copied small outputs against both runs")
    args = parser.parse_args()
    first, second = load(args.first_report), load(args.second_report)
    assert first["passed"] and second["passed"]
    assert first["work_dir"] != second["work_dir"]
    for key in ("stable_file_hashes", "baseline_scores", "analytical_accuracy", "random_summary",
                "per_case_confusion_counts", "scaling_summary", "label_support", "source_hashes_verified",
                "lower_bound_ownership_per_metric", "upper_bound_ownership_per_metric"):
        assert first[key] == second[key], key
    for report in (first, second):
        for path, expected in report["stable_file_hashes"].items():
            assert hashlib.sha256((Path(report["work_dir"]) / path).read_bytes()).hexdigest() == expected, path
    environments = [load(Path(r["work_dir"]) / "results/environment.json") for r in (first, second)]
    assert environments[0]["packages"] == environments[1]["packages"]
    assert environments[0]["python"] == environments[1]["python"]
    hashes = first["stable_file_hashes"]
    assert "results/original_undefined_seed_prediction.h5ad" not in hashes
    assert "results/undefined_option_probe.json" not in hashes
    small = {path.removeprefix("results/"): value for path, value in hashes.items() if path.startswith("results/")}
    if args.published_results:
        for path, expected in small.items():
            assert hashlib.sha256((args.published_results / path).read_bytes()).hexdigest() == expected, path
    report = {
        "passed": True,
        "work_directories": [r["work_dir"] for r in (first, second)],
        "algorithmic_seed_count": 32,
        "interpretation": "A repeat of the same 32 seeded draws, not 64 Monte Carlo samples",
        "stable_file_count": len(hashes),
        "stable_h5ad_count": sum(path.endswith(".h5ad") for path in hashes),
        "small_result_stable_file_count": len(small),
        "small_result_stable_h5ad_count": sum(path.endswith(".h5ad") for path in small),
        "small_result_stable_json_count": sum(path.endswith(".json") for path in small),
        "small_result_stable_csv_count": sum(path.endswith(".csv") for path in small),
        "full_input_files_not_in_small_results": sorted(path for path in hashes if not path.startswith("results/")),
        "published_small_results_verified": bool(args.published_results),
        "published_results_directory": str(args.published_results) if args.published_results else None,
        "stable_file_hashes": hashes,
        "same_installed_packages": True,
        "environment_scope": "Fresh source clones and checked downloads; same installed Python environment",
        "excluded_from_byte_comparison": ["Unseeded original unknown-option prediction and its hash-bearing probe JSON", "Timing/resource records, environment timestamps, command paths, and logs"],
    }
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report[key] for key in ("passed", "stable_file_count", "small_result_stable_file_count")}))


if __name__ == "__main__":
    main()
