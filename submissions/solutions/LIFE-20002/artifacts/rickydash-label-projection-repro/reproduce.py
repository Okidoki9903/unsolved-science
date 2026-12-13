#!/usr/bin/env python3
"""Reproduce the bounded LIFE-20002 seed/split experiment with native Viash.

Install requirements.txt in a Python 3.12 environment first. Source checkouts,
downloads and generated data remain in --work-dir, never in the bundle itself.
This runner does not execute Docker or Nextflow and does not tune any method.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone

BUNDLE = Path(__file__).resolve().parent
TASK_SHA = "f37b6048a071ee81280b05e4b5c582903fa6287b"
COMMON_SHA = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
CORE_SHA = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
DATA_URL = "https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
VIASH_URL = "https://github.com/viash-io/viash/releases/download/0.9.7/viash"
VIASH_SHA = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
PROCESSOR = "src/data_processors/process_dataset"
METHODS = ("logistic_regression", "knn")
SEEDS = (0, 123)


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n")


def checked_output(argv, cwd=None):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()


def require_hash(path, expected):
    actual = sha256(path)
    if actual != expected:
        raise RuntimeError(f"SHA-256 mismatch for {path}: {actual} != {expected}")


def download(url, path, expected):
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["curl", "-fL", "--retry", "2", "--max-time", "120",
                        "--output", str(path), url], check=True)
    require_hash(path, expected)


def checkout(repo_url, destination, revision):
    if not destination.exists():
        subprocess.run(["git", "clone", "--no-checkout", repo_url, str(destination)], check=True)
        subprocess.run(["git", "checkout", "--detach", revision], cwd=destination, check=True)
    if checked_output(["git", "rev-parse", "HEAD"], destination) != revision:
        raise RuntimeError(f"Unexpected source revision in {destination}; use a fresh work directory")
    return destination


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--task-repo", type=Path, help="Existing reviewed candidate checkout")
    parser.add_argument("--original-task-repo", type=Path, help="Existing original processor checkout")
    parser.add_argument("--core-repo", type=Path)
    parser.add_argument("--viash", type=Path)
    parser.add_argument("--input", type=Path)
    args = parser.parse_args()
    work = args.work_dir.resolve()
    results = work / "results"
    if results.exists():
        raise RuntimeError("Results directory already exists; choose a fresh --work-dir to preserve prior evidence")
    results.mkdir(parents=True)
    (results / "logs").mkdir()
    command_records = []
    env = os.environ.copy()
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[key] = "1"
    env["PYTHONHASHSEED"] = "0"
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env.get("PATH", "")

    def run(name, argv, cwd=None, expected=0):
        log_path = results / "logs" / f"{name}.log"
        timing_path = results / "logs" / f"{name}.time.json"
        # Linux wait4 gives this child's resource usage without carrying peaks
        # forward from earlier commands. Peak RSS is not total simultaneous RAM.
        measured_argv = list(map(str, argv))
        start = time.monotonic()
        with log_path.open("w") as stream:
            process = subprocess.Popen(measured_argv, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
        record = {"name": name, "argv": list(map(str, argv)), "cwd": str(cwd or Path.cwd()),
                  "exit_code": process.returncode, "expected_exit_code": expected,
                  "wall_seconds": time.monotonic() - start,
                  "log": str(log_path.relative_to(results))}
        timing = {"max_rss_kib": usage.ru_maxrss, "user_cpu_seconds": usage.ru_utime,
                  "system_cpu_seconds": usage.ru_stime, "wall_seconds": record["wall_seconds"]}
        write_json(timing_path, timing)
        record.update(timing)
        command_records.append(record)
        write_json(results / "commands.json", command_records)
        print(f"{name}: exit {process.returncode}, {record['wall_seconds']:.3f} s", flush=True)
        if process.returncode != expected:
            raise RuntimeError(f"{name} failed; inspect {log_path}")
        return record

    task = args.task_repo.resolve() if args.task_repo else checkout(
        "https://github.com/openproblems-bio/task_label_projection.git", work / "task", TASK_SHA)
    core = args.core_repo.resolve() if args.core_repo else checkout(
        "https://github.com/openproblems-bio/core.git", work / "core", CORE_SHA)
    if checked_output(["git", "rev-parse", "HEAD"], core) != CORE_SHA:
        raise RuntimeError("Core helper checkout differs from the pinned revision")
    env["PYTHONPATH"] = str(core / "packages/python/openproblems/src")
    if not args.task_repo:
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=task, check=True)
        subprocess.run(["git", "apply", str(BUNDLE / "upstream.patch")], cwd=task, check=True)
    if checked_output(["git", "rev-parse", "HEAD"], task / "common") != COMMON_SHA:
        raise RuntimeError("Common submodule differs from the pinned revision")
    # Candidate must have exactly the reviewed processor, even on a committed branch.
    require_hash(task / PROCESSOR / "script.py", "f37d94147df430d3153c6b2eb1407009582127aba0c816125d07153c7600b03b")

    original = args.original_task_repo.resolve() if args.original_task_repo else checkout(
        "https://github.com/openproblems-bio/task_label_projection.git", work / "original", TASK_SHA)
    if not args.original_task_repo:
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=original, check=True)
    require_hash(original / PROCESSOR / "script.py", "d96f7cb952848885a17cb98c280a09d029e8da15c8cf4157a493cdafdf480f8b")

    viash = args.viash.resolve() if args.viash else work / "viash"
    if not args.viash:
        download(VIASH_URL, viash, VIASH_SHA)
        viash.chmod(0o755)
    require_hash(viash, VIASH_SHA)
    dataset = args.input.resolve() if args.input else work / "dataset.h5ad"
    if not args.input:
        download(DATA_URL, dataset, DATA_SHA)
    require_hash(dataset, DATA_SHA)

    # The standard component test expects this documented resource path.
    for repo in (task, original):
        target = repo / "resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(dataset, target)
        require_hash(target, DATA_SHA)
    if not args.original_task_repo:
        # Register the new test on original production code; change no algorithm.
        for name in ("config.vsh.yaml", "test_seed.py"):
            shutil.copyfile(task / PROCESSOR / name, original / PROCESSOR / name)
    native = ["-c", ".engines := []", "--runner", "executable"]
    run("processor_original_expected_failure", [viash, "test", PROCESSOR + "/config.vsh.yaml", *native], original, expected=1)
    original_log = (results / "logs/processor_original_expected_failure.log").read_text()
    if "Controlled processor case: seed=0, ambient=1" not in original_log or "AssertionError" not in original_log:
        raise RuntimeError("Original failed for an unexpected reason; do not classify it as the seed-zero regression")
    run("processor_repaired_tests", [viash, "test", PROCESSOR + "/config.vsh.yaml", *native], task)

    executables = {}
    components = {"processor": PROCESSOR, **{m: f"src/methods/{m}" for m in METHODS},
                  "accuracy": "src/metrics/accuracy", "f1": "src/metrics/f1"}
    for name, component in components.items():
        destination = task / "target/life20002-native" / name
        run("build_" + name, [viash, "build", component + "/config.vsh.yaml", *native,
                             "-o", destination], task)
        executables[name] = destination / ("process_dataset" if name == "processor" else name)
    original_build = original / "target/life20002-native/processor"
    run("build_original_processor", [viash, "build", PROCESSOR + "/config.vsh.yaml", *native,
                                     "-o", original_build], original)

    import anndata as ad
    import numpy as np
    from audit_split import audit_split

    def split_command(executable, directory, seed):
        directory.mkdir(parents=True, exist_ok=True)
        return [executable, "--input", dataset, "--obs_batch", "batch", "--obs_label", "cell_type",
                "--num_test_batches", "1", "--seed", str(seed),
                "--output_train", directory / "train.h5ad", "--output_test", directory / "test.h5ad",
                "--output_solution", directory / "solution.h5ad"]

    for seed in SEEDS:
        split = work / f"split_seed_{seed}"
        repeat = work / f"repeat_seed_{seed}"
        run(f"split_seed_{seed}", split_command(executables["processor"], split, seed), task)
        run(f"split_seed_{seed}_repeat", split_command(executables["processor"], repeat, seed), task)
        for role in ("train", "test", "solution"):
            first = ad.read_h5ad(split / f"{role}.h5ad")
            again = ad.read_h5ad(repeat / f"{role}.h5ad")
            if not first.obs_names.equals(again.obs_names) or not first.var_names.equals(again.var_names):
                raise RuntimeError("Seeded repeat changed ordered membership")
        for method in METHODS:
            run(f"seed_{seed}_{method}", [executables[method], "--input_train", split / "train.h5ad",
                "--input_test", split / "test.h5ad", "--output", results / f"seed_{seed}_{method}_prediction.h5ad"], task)

    # Nonzero compatibility is compared to the actual original executable.
    original_split = work / "original_seed_123"
    run("original_seed_123", split_command(original_build / "process_dataset", original_split, 123), original)
    for role in ("train", "test", "solution"):
        before = ad.read_h5ad(original_split / f"{role}.h5ad")
        after = ad.read_h5ad(work / "split_seed_123" / f"{role}.h5ad")
        if not before.obs_names.equals(after.obs_names) or not before.var_names.equals(after.var_names):
            raise RuntimeError("Nonzero seed compatibility failed")

    # Only now inspect held-out support and run official scoring. Methods were
    # completed using train/test only; neither receives the solution path.
    rows = []
    splits = {}
    for seed in SEEDS:
        split = work / f"split_seed_{seed}"
        parameters = {"protocol": "batch_holdout", "obs_batch": "batch", "obs_label": "cell_type",
                      "num_test_batches": 1, "seed": seed}
        audit = audit_split(dataset, split / "train.h5ad", split / "test.h5ad", split / "solution.h5ad", parameters)
        write_json(results / f"seed_{seed}_split_audit.json", audit)
        splits[str(seed)] = audit
        solution = ad.read_h5ad(split / "solution.h5ad")
        for method in METHODS:
            prediction_path = results / f"seed_{seed}_{method}_prediction.h5ad"
            prediction = ad.read_h5ad(prediction_path)
            if not prediction.obs_names.equals(solution.obs_names):
                raise RuntimeError("Prediction cell order does not match the locked query")
            score_values = {}
            for metric in ("accuracy", "f1"):
                score_path = results / f"seed_{seed}_{method}_{metric}.h5ad"
                run(f"seed_{seed}_{method}_{metric}", [executables[metric], "--input_prediction", prediction_path,
                    "--input_solution", split / "solution.h5ad", "--output", score_path], task)
                score = ad.read_h5ad(score_path)
                for key, value in zip(np.atleast_1d(score.uns["metric_ids"]), np.atleast_1d(score.uns["metric_values"])):
                    score_values[str(key)] = float(value)
            # Small exact raw outputs make the summary independently recomputable.
            with (results / f"seed_{seed}_{method}_predictions.csv").open("w", newline="") as handle:
                writer = csv.writer(handle)
                writer.writerow(["cell_id", "label_true", "label_pred"])
                writer.writerows(zip(solution.obs_names, solution.obs["label"].astype(str), prediction.obs["label_pred"].astype(str)))
            timing = next(row for row in command_records if row["name"] == f"seed_{seed}_{method}")
            rows.append({"seed": seed, "method": method, **score_values,
                         "wall_seconds": timing["wall_seconds"], "max_rss_kib": timing["max_rss_kib"]})
    write_json(results / "metrics.json", rows)
    with (results / "metrics.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

    source = ad.read_h5ad(dataset)
    metadata = {k: str(v) for k, v in source.uns.items() if k.startswith("dataset_") or k == "normalization_id"}
    batch_metadata = {}
    for batch in source.obs["batch"].cat.categories:
        obs = source.obs.loc[source.obs["batch"] == batch]
        batch_metadata[str(batch)] = {column: sorted(map(str, obs[column].unique()))
                                      for column in ("donor_id", "dataset_id", "assay", "tissue") if column in obs}
    write_json(results / "dataset_provenance.json", {
        "url": DATA_URL, "sha256": DATA_SHA, "bytes": dataset.stat().st_size,
        "embedded_metadata": metadata, "n_cells": source.n_obs, "n_features": source.n_vars,
        "pca_dimensions": source.obsm["X_pca"].shape[1], "batch_metadata": batch_metadata,
        "preprocessing": "Supplied normalized/HVG/PCA fields retained; no training-only refit asserted.",
        "scope": "Official small software test resource; no independent study-generalization inference."})
    source_hashes = {}
    for component in components.values():
        for filename in ("script.py", "config.vsh.yaml"):
            source_hashes[component + "/" + filename] = sha256(task / component / filename)
    source_hashes["common/helper_functions/subset_h5ad_by_format.py"] = sha256(task / "common/helper_functions/subset_h5ad_by_format.py")
    write_json(results / "source_hashes.json", source_hashes)
    write_json(results / "environment.json", {
        "python": platform.python_version(), "platform": platform.platform(), "cpu_count_reported": os.cpu_count(),
        "meminfo": Path("/proc/meminfo").read_text().splitlines()[:3],
        "packages": {d.metadata["Name"]: d.version for d in importlib.metadata.distributions()},
        "task_base": TASK_SHA, "task_checkout_head": checked_output(["git", "rev-parse", "HEAD"], task),
        "common_commit": COMMON_SHA, "core_commit": CORE_SHA,
        "viash": "0.9.7", "viash_sha256": VIASH_SHA,
        "execution": "Viash executable runner, native engine override; no Docker or Nextflow run",
        "thread_limits": {k: env[k] for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "PYTHONHASHSEED")}})
    write_json(results / "verification.json", {
        "completed_utc": datetime.now(timezone.utc).isoformat(),
        "protocol_remote_commit": "6ed517041919fb19b67f6532a863a7a3dc74a967",
        "original_regression_expected_failure": True, "repaired_component_tests_passed": True,
        "seeded_repeats_identical": True, "nonzero_original_membership_unchanged": True,
        "methods_completed_before_support_audit": True, "official_metrics_executed": True,
        "biological_generalization_claimed": False})
    print(json.dumps(rows, indent=2), flush=True)


if __name__ == "__main__":
    main()
