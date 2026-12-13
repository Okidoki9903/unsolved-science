#!/usr/bin/env python3
"""Reproduce the bounded observed-batch audit using generated native Viash CLIs.

Install requirements.txt under Python 3.12 and run with a new --work-dir.
The input and split matrices stay in that directory, outside the Git bundle.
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

import anndata as ad
import h5py
import numpy as np
import pandas as pd
from scipy import sparse

BUNDLE = Path(__file__).resolve().parent
TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
DATA_URL = "https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
VIASH_URL = "https://github.com/viash-io/viash/releases/download/0.9.7/viash"
VIASH_SHA = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
PROCESSOR = "src/data_processors/process_dataset"
METHODS = ("logistic_regression", "knn")


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, obj):
    Path(path).write_text(json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def require_hash(path, expected):
    if sha256(path) != expected:
        raise RuntimeError(f"Unexpected SHA-256 for {path}")


def download(url, path, expected):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        subprocess.run(["curl", "-fL", "--retry", "2", "--max-time", "120", "-o", str(path), url], check=True)
    require_hash(path, expected)


def checkout(url, path, revision):
    subprocess.run(["git", "clone", "--no-checkout", url, str(path)], check=True)
    subprocess.run(["git", "checkout", "--detach", revision], cwd=path, check=True)
    return path


def dense(value):
    return value.toarray() if sparse.issparse(value) else np.asarray(value)


def array_hash(value):
    array = np.ascontiguousarray(dense(value))
    digest = hashlib.sha256()
    digest.update(str(array.dtype).encode())
    digest.update(json.dumps(array.shape).encode())
    digest.update(array.tobytes())
    return digest.hexdigest()


def split_report(source, paths):
    data = ad.read_h5ad(source)
    outputs = {key: ad.read_h5ad(path) for key, path in paths.items()}
    train, test, solution = (outputs[key] for key in ("train", "test", "solution"))
    assert test.obs_names.equals(solution.obs_names)
    assert train.obs_names.is_unique and test.obs_names.is_unique
    assert set(train.obs_names).isdisjoint(test.obs_names)
    assert set(train.obs_names) | set(test.obs_names) == set(data.obs_names)
    assert "label" not in test.obs and "cell_type" not in test.obs
    parts = {}
    for key, output in outputs.items():
        positions = data.obs_names.get_indexer(output.obs_names)
        assert np.all(positions >= 0)
        assert output.var_names.equals(data.var_names)
        pd.testing.assert_frame_equal(output.var, data.var[output.var.columns])
        pd.testing.assert_series_equal(output.obs["batch"], data.obs.loc[output.obs_names, "batch"],
                                      check_categorical=False, check_dtype=False)
        if key != "test":
            assert output.obs["label"].astype(str).tolist() == data.obs.loc[output.obs_names, "cell_type"].astype(str).tolist()
        hashes = {}
        for field in ("counts", "normalized"):
            assert np.array_equal(dense(output.layers[field]), dense(data.layers[field][positions]))
            hashes[field] = array_hash(output.layers[field])
        assert np.array_equal(output.obsm["X_pca"], data.obsm["X_pca"][positions])
        hashes["X_pca"] = array_hash(output.obsm["X_pca"])
        batches = output.obs["batch"]
        parts[key] = {
            "n_cells": output.n_obs, "cell_ids": output.obs_names.tolist(),
            "observed_batches": sorted(batches.dropna().astype(str).unique().tolist()),
            "missing_batch_count": int(batches.isna().sum()),
            "numeric_field_hashes": hashes, "file_sha256": sha256(paths[key]),
        }
    assert set(parts["train"]["observed_batches"]).isdisjoint(parts["test"]["observed_batches"])
    train_counts = train.obs["label"].astype(str).value_counts().to_dict()
    test_counts = solution.obs["label"].astype(str).value_counts().to_dict()
    return {
        "input_sha256": sha256(source), "parts": parts,
        "nonempty": train.n_obs > 0 and test.n_obs > 0,
        "partition_complete_disjoint": True, "query_solution_aligned": True,
        "query_has_no_label": True, "numeric_fields_unchanged": True,
        "label_support": {label: {"train": int(train_counts.get(label, 0)), "query": int(test_counts.get(label, 0))}
                          for label in sorted(set(train_counts) | set(test_counts))},
        "unseen_query_labels": sorted(set(test_counts) - set(train_counts)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", required=True, type=Path)
    for name in ("candidate-task", "original-task", "core", "viash", "input"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    work = args.work_dir.resolve()
    if work.exists():
        raise RuntimeError("Use a new --work-dir; previous evidence is never overwritten")
    results = work / "results"
    logs = results / "logs"
    logs.mkdir(parents=True)
    env = os.environ.copy()
    for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[name] = "1"
    env["PYTHONHASHSEED"] = "0"
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env.get("PATH", "")
    commands = []

    def run(name, argv, cwd=None, expected=0, message=None):
        argv = list(map(str, argv))
        start = time.monotonic()
        with (logs / (name + ".log")).open("w") as stream:
            child = subprocess.Popen(argv, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        record = {"name": name, "argv": argv, "cwd": str(cwd or Path.cwd()),
                  "exit_code": child.returncode, "expected_exit_code": expected,
                  "wall_seconds": time.monotonic() - start, "max_rss_kib": usage.ru_maxrss,
                  "log": "logs/" + name + ".log"}
        commands.append(record)
        save(results / "commands.json", commands)
        print(f"{name}: exit {child.returncode}; {record['wall_seconds']:.3f} s", flush=True)
        assert child.returncode == expected, f"Unexpected exit; inspect {name}.log"
        if message:
            assert message in (logs / (name + ".log")).read_text(), f"Unexpected failure reason in {name}"
        return record

    core = args.core.resolve() if args.core else checkout("https://github.com/openproblems-bio/core.git", work / "core", CORE)
    assert git(core, "rev-parse", "HEAD") == CORE
    env["PYTHONPATH"] = str(core / "packages/python/openproblems/src")
    repos = {}
    for variant, supplied in (("original", args.original_task), ("candidate", args.candidate_task)):
        repo = supplied.resolve() if supplied else checkout("https://github.com/openproblems-bio/task_label_projection.git", work / variant, TASK)
        if not supplied:
            subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=repo, check=True)
            if variant == "candidate":
                subprocess.run(["git", "apply", str(BUNDLE / "upstream.patch")], cwd=repo, check=True)
        assert git(repo / "common", "rev-parse", "HEAD") == COMMON
        repos[variant] = repo
    expected_sources = json.loads((BUNDLE / "source_hashes.json").read_text())
    for variant, files in expected_sources.items():
        for path, expected in files.items():
            require_hash(repos[variant] / path, expected)

    viash = args.viash.resolve() if args.viash else work / "viash"
    download(VIASH_URL, viash, VIASH_SHA)
    viash.chmod(0o755)
    source = args.input.resolve() if args.input else work / "dataset.h5ad"
    download(DATA_URL, source, DATA_SHA)
    for repo in repos.values():
        resource = repo / "resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
        resource.parent.mkdir(parents=True, exist_ok=True)
        if not resource.exists():
            shutil.copyfile(source, resource)
        require_hash(resource, DATA_SHA)

    save(results / "environment.json", {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(), "python": platform.python_version(),
        "platform": platform.platform(), "cpu_count": os.cpu_count(),
        "mem_total_kib": int(next(line.split()[1] for line in Path('/proc/meminfo').read_text().splitlines() if line.startswith('MemTotal:'))),
        "free_disk_bytes": shutil.disk_usage(work).free,
        "packages": {dist.metadata["Name"]: dist.version for dist in importlib.metadata.distributions()},
        "thread_limit": 1, "viash_version": "0.9.7", "viash_sha256": VIASH_SHA,
        "java": subprocess.run(["java", "-version"], capture_output=True, text=True).stderr.strip(),
        "execution": "Viash executable, .engines := []; Docker and Nextflow not executed",
        "task_base": TASK, "common": COMMON, "core": CORE,
    })
    save(results / "source_hashes.json", expected_sources)
    native = ["-c", ".engines := []", "--runner", "executable"]
    # Attach only the new test/config to original production code, in a copy.
    original_tests = work / "original-test-config"
    shutil.copytree(repos["original"], original_tests, ignore=shutil.ignore_patterns(".git", "target", ".viash_*"))
    for name in ("config.vsh.yaml", "test_batches.py"):
        shutil.copyfile(repos["candidate"] / PROCESSOR / name, original_tests / PROCESSOR / name)
    run("original_regression_expected_failure", [viash, "test", PROCESSOR + "/config.vsh.yaml", *native], original_tests,
        expected=1, message="AssertionError")
    assert "Batch case: unused-level" in (logs / "original_regression_expected_failure.log").read_text()
    run("candidate_tests", [viash, "test", PROCESSOR + "/config.vsh.yaml", *native], repos["candidate"])

    executables = {}
    components = {"processor": PROCESSOR, **{m: f"src/methods/{m}" for m in METHODS},
                  "accuracy": "src/metrics/accuracy", "f1": "src/metrics/f1"}
    for variant, repo in repos.items():
        for name, component in components.items():
            if variant == "original" and name != "processor":
                continue
            destination = work / "executables" / variant / name
            run(f"build_{variant}_{name}", [viash, "build", component + "/config.vsh.yaml", *native, "-o", destination], repo)
            executables[variant, name] = destination / ("process_dataset" if name == "processor" else name)

    data = ad.read_h5ad(source)
    assert data.shape == (600, 1500)
    variants = {"canonical": source}
    for name in ("padded", "plain", "missing"):
        derived = data.copy()
        if name == "padded":
            derived.obs["batch"] = derived.obs["batch"].cat.add_categories(["__UNUSED_BATCH__"])
        elif name == "plain":
            derived.obs["batch"] = derived.obs["batch"].astype(str).astype(object)
        else:
            derived.obs.loc[derived.obs_names[0], "batch"] = np.nan
        path = work / (name + ".h5ad")
        derived.write_h5ad(path, convert_strings_to_categoricals=False)
        variants[name] = path
    with h5py.File(variants["plain"]) as handle:
        assert handle["obs/batch"].attrs["encoding-type"] == "string-array"
    save(results / "dataset.json", {"url": DATA_URL, "sha256": DATA_SHA, "cells": 600, "features": 1500,
         "categories": data.obs["batch"].cat.categories.tolist(),
         "variants": {key: {"sha256": sha256(path), "derived": key != "canonical"} for key, path in variants.items()},
         "license": "CC BY 4.0; see parent evidence/provenance-and-license.json",
         "reference": "Dominguez2022crosstissue; DOI 10.1126/science.abl5197"})

    cases = [("canonical_123", "canonical", 123, 1), ("canonical_9", "canonical", 9, 1),
             ("padded_9", "padded", 9, 1), ("plain_123", "plain", 123, 1),
             ("zero", "canonical", 123, 0), ("all", "canonical", 123, 3),
             ("missing", "missing", 123, 1)]
    split_paths, outcomes = {}, []
    for variant in repos:
        for name, input_variant, seed, k in cases:
            directory = work / "splits" / variant / name
            directory.mkdir(parents=True)
            paths = {key: directory / (key + ".h5ad") for key in ("train", "test", "solution")}
            expected = int((variant == "original" and name == "plain_123") or
                           (variant == "candidate" and name in ("zero", "all", "missing")))
            message = None
            if expected:
                message = "AttributeError" if variant == "original" else ("missing values" if name == "missing" else "number of observed batches")
            argv = [executables[variant, "processor"], "--input", variants[input_variant], "--seed", seed, "--num_test_batches", k]
            for key, path in paths.items():
                argv.extend(["--output_" + key, path])
            run(f"{variant}_{name}", argv, expected=expected, message=message)
            if expected:
                assert not any(path.exists() for path in paths.values())
            else:
                split_paths[variant, name] = paths
            outcomes.append({"variant": variant, "case": name, "input": input_variant, "seed": seed,
                             "num_test_batches": k, "exit_code": expected, "outputs_written": not bool(expected)})

    # Complete every prediction before opening truth for any numerical score.
    prediction_runs = []
    for variant in repos:
        for method in METHODS:
            stem = variant + "_" + method
            paths = split_paths[variant, "canonical_123"]
            output = results / (stem + "_prediction.h5ad")
            timing = run(stem, [executables["candidate", method], "--input_train", paths["train"],
                               "--input_test", paths["test"], "--output", output])
            prediction_runs.append((variant, method, stem, output, timing))

    reports = {}
    for outcome in outcomes:
        key = outcome["variant"], outcome["case"]
        if key not in split_paths:
            continue
        report = split_report(variants[outcome["input"]], split_paths[key])
        reports["_".join(key)] = report
        outcome["train_cells"] = report["parts"]["train"]["n_cells"]
        outcome["test_cells"] = report["parts"]["test"]["n_cells"]
        outcome["nonempty"] = report["nonempty"]
        if outcome["variant"] == "candidate":
            assert report["nonempty"]
    for left, right in (("original_canonical_123", "candidate_canonical_123"),
                        ("original_canonical_9", "candidate_canonical_9"),
                        ("candidate_canonical_9", "candidate_padded_9"),
                        ("candidate_canonical_123", "candidate_plain_123")):
        for key in ("train", "test", "solution"):
            assert reports[left]["parts"][key]["cell_ids"] == reports[right]["parts"][key]["cell_ids"]
            assert reports[left]["parts"][key]["numeric_field_hashes"] == reports[right]["parts"][key]["numeric_field_hashes"]
    assert reports["original_padded_9"]["parts"]["test"]["n_cells"] == 0
    assert reports["original_zero"]["parts"]["test"]["n_cells"] == 0
    assert reports["original_all"]["parts"]["train"]["n_cells"] == 0
    save(results / "split_reports.json", reports)
    save(results / "outcomes.json", outcomes)

    metrics = []
    for variant, method, stem, prediction, timing in prediction_runs:
        solution = split_paths[variant, "canonical_123"]["solution"]
        row = {"variant": variant, "method": method, "seed": 123, "wall_seconds": timing["wall_seconds"],
               "max_rss_kib": timing["max_rss_kib"], "warning": "ConvergenceWarning" in (logs / (stem + ".log")).read_text()}
        for metric in ("accuracy", "f1"):
            output = results / (stem + "_" + metric + ".h5ad")
            run(stem + "_" + metric, [executables["candidate", metric], "--input_prediction", prediction,
                                     "--input_solution", solution, "--output", output])
            score = ad.read_h5ad(output)
            row.update(zip(np.atleast_1d(score.uns["metric_ids"]).tolist(), np.atleast_1d(score.uns["metric_values"]).tolist()))
        pred, truth = ad.read_h5ad(prediction), ad.read_h5ad(solution)
        assert pred.obs_names.equals(truth.obs_names)
        pd.DataFrame({"cell_id": pred.obs_names, "truth": truth.obs["label"].astype(str).to_numpy(),
                      "prediction": pred.obs["label_pred"].astype(str).to_numpy()}).to_csv(
                          results / (stem + "_predictions.csv"), index=False, lineterminator="\n")
        metrics.append(row)
    for method in METHODS:
        left, right = [row for row in metrics if row["method"] == method]
        for metric in ("accuracy", "f1_macro", "f1_micro", "f1_weighted"):
            assert left[metric] == right[metric]
        assert (results / ("original_" + method + "_predictions.csv")).read_bytes() == (results / ("candidate_" + method + "_predictions.csv")).read_bytes()
    save(results / "metrics.json", metrics)
    with (results / "metrics.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(metrics[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(metrics)
    save(results / "verification.json", {"completed": True, "commands": len(commands),
         "expected_nonzero": sum(record["expected_exit_code"] != 0 for record in commands),
         "all_expected_statuses": True, "official_processor_cases": len(outcomes),
         "unchanged_valid_memberships": True, "unused_category_invariance": True,
         "predictions_identical_by_method": True, "official_scores_identical_by_method": True,
         "scope": "software validity and compatibility, not biological generalization"})
    print("Completed observed-batch audit", flush=True)


if __name__ == "__main__":
    main()
