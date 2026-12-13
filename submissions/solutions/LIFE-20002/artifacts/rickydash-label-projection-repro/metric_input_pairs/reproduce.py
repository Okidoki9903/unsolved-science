#!/usr/bin/env python3
"""Execute the declared metric input-pair audit with native Viash components."""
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
import numpy as np
import pandas as pd
from scipy import sparse

BUNDLE = Path(__file__).resolve().parent
TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
PROTOCOL = "309b5ab80c8df510f8ce74d4a1f226317fa459a4"
DATA_URL = "https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
VIASH_URL = "https://github.com/viash-io/viash/releases/download/0.9.7/viash"
VIASH_SHA = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
METHODS = ("logistic_regression", "knn")
METRICS = ("accuracy", "f1")
PROCESSOR = "src/data_processors/process_dataset"
RESOURCE = "resources_test/task_label_projection/cxg_immune_cell_atlas"


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def check_hash(path, expected):
    if sha256(path) != expected:
        raise RuntimeError(f"Unexpected SHA256: {path}")


def dense(value):
    return value.toarray() if sparse.issparse(value) else np.asarray(value)


def array_hash(value):
    a = np.ascontiguousarray(dense(value))
    h = hashlib.sha256()
    h.update(str(a.dtype).encode())
    h.update(json.dumps(a.shape).encode())
    h.update(a.tobytes())
    return h.hexdigest()


def audit_split(source, paths):
    data = ad.read_h5ad(source)
    outputs = {name: ad.read_h5ad(path) for name, path in paths.items()}
    train, query, truth = (outputs[name] for name in ("train", "test", "solution"))
    assert data.shape == (600, 1500)
    assert train.n_obs == 344 and query.n_obs == truth.n_obs == 256
    assert query.obs_names.equals(truth.obs_names)
    assert train.obs_names.is_unique and query.obs_names.is_unique
    assert set(train.obs_names).isdisjoint(query.obs_names)
    assert set(train.obs_names) | set(query.obs_names) == set(data.obs_names)
    assert "label" not in query.obs and "cell_type" not in query.obs
    parts = {}
    for name, out in outputs.items():
        positions = data.obs_names.get_indexer(out.obs_names)
        assert np.all(positions >= 0)
        assert out.var_names.equals(data.var_names)
        pd.testing.assert_frame_equal(out.var, data.var[out.var.columns])
        assert out.obs["batch"].astype(str).tolist() == data.obs.iloc[positions]["batch"].astype(str).tolist()
        if name != "test":
            assert out.obs["label"].astype(str).tolist() == data.obs.iloc[positions]["cell_type"].astype(str).tolist()
        hashes = {}
        for key in ("counts", "normalized"):
            assert np.array_equal(dense(out.layers[key]), dense(data.layers[key][positions]))
            hashes[key] = array_hash(out.layers[key])
        assert np.array_equal(out.obsm["X_pca"], data.obsm["X_pca"][positions])
        hashes["X_pca"] = array_hash(out.obsm["X_pca"])
        parts[name] = {
            "cells": out.n_obs, "cell_ids": out.obs_names.tolist(),
            "batches": sorted(out.obs["batch"].astype(str).unique().tolist()),
            "sha256": sha256(paths[name]), "numeric_hashes": hashes,
        }
    assert set(parts["train"]["batches"]).isdisjoint(parts["test"]["batches"])
    train_counts = train.obs["label"].astype(str).value_counts().to_dict()
    query_counts = truth.obs["label"].astype(str).value_counts().to_dict()
    return {
        "input_sha256": sha256(source), "seed": 123, "num_test_batches": 1,
        "parts": parts, "partition_complete_disjoint": True, "query_has_no_labels": True,
        "label_support": {label: {"train": int(train_counts.get(label, 0)), "query": int(query_counts.get(label, 0))}
                          for label in sorted(set(train_counts) | set(query_counts))},
        "unseen_query_labels": sorted(set(query_counts) - set(train_counts)),
    }


def score_record(path):
    score = ad.read_h5ad(path).uns
    values = dict(zip(np.atleast_1d(score["metric_ids"]).tolist(),
                      np.atleast_1d(score["metric_values"]).astype(float).tolist()))
    return {
        "values": {name: value if np.isfinite(value) else None for name, value in values.items()},
        "nonfinite_metrics": [name for name, value in values.items() if not np.isfinite(value)],
        "metadata": {key: str(score[key]) for key in ("dataset_id", "normalization_id", "method_id")},
        "sha256": sha256(path),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    work = args.work_dir.resolve()
    if work.exists():
        raise RuntimeError("Use a new --work-dir; previous evidence is never overwritten")
    results = work / "results"
    logs = results / "logs"
    logs.mkdir(parents=True)
    env = os.environ.copy()
    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[key] = "1"
    env["PYTHONHASHSEED"] = "0"
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env.get("PATH", "")
    commands, setup_commands = [], []

    def run(name, argv, cwd=None, expected=0, setup=False, contains=None):
        argv = list(map(str, argv))
        start = time.monotonic()
        with (logs / (name + ".log")).open("w") as log:
            child = subprocess.Popen(argv, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        record = {
            "name": name, "argv": argv, "cwd": str(cwd or Path.cwd()),
            "exit_code": child.returncode, "expected_exit_code": expected,
            "wall_seconds": time.monotonic() - start, "max_rss_kib": usage.ru_maxrss,
            "log": "logs/" + name + ".log",
        }
        (setup_commands if setup else commands).append(record)
        save(results / ("setup_commands.json" if setup else "commands.json"),
             setup_commands if setup else commands)
        print(f"{name}: exit {child.returncode}; {record['wall_seconds']:.3f} s", flush=True)
        assert child.returncode == expected, f"Unexpected exit; inspect {name}.log"
        if contains:
            assert contains in (logs / (name + ".log")).read_text(), name
        return record

    def checkout(name, url, revision):
        path = work / name
        run("setup_clone_" + name, ["git", "clone", "--no-checkout", url, path], setup=True)
        run("setup_checkout_" + name, ["git", "checkout", "--detach", revision], cwd=path, setup=True)
        assert git(path, "rev-parse", "HEAD") == revision
        return path

    core = checkout("core", "https://github.com/openproblems-bio/core.git", CORE)
    env["PYTHONPATH"] = str(core / "packages/python/openproblems/src")
    repos = {}
    for variant in ("original", "candidate"):
        repo = checkout(variant, "https://github.com/openproblems-bio/task_label_projection.git", TASK)
        run("setup_submodule_" + variant, ["git", "submodule", "update", "--init", "--recursive"],
            cwd=repo, setup=True)
        assert git(repo / "common", "rev-parse", "HEAD") == COMMON
        if variant == "candidate":
            run("setup_patch_candidate", ["git", "apply", BUNDLE / "upstream.patch"], cwd=repo, setup=True)
        repos[variant] = repo
    sources = json.loads((BUNDLE / "source_hashes.json").read_text())
    for variant, files in sources.items():
        for path, digest in files.items():
            check_hash(repos[variant] / path, digest)
    save(results / "source_hashes.json", sources)

    viash, source = work / "viash", work / "dataset.h5ad"
    for name, url, path, digest in (("viash", VIASH_URL, viash, VIASH_SHA),
                                   ("dataset", DATA_URL, source, DATA_SHA)):
        run("setup_download_" + name, ["curl", "-fL", "--retry", "2", "--max-time", "120",
                                       "-o", path, url], setup=True)
        check_hash(path, digest)
    viash.chmod(0o755)
    save(results / "environment.json", {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python": platform.python_version(), "platform": platform.platform(), "cpu_count": os.cpu_count(),
        "mem_total_kib": int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                                  if line.startswith("MemTotal:"))),
        "free_disk_bytes": shutil.disk_usage(work).free,
        "packages": {dist.metadata["Name"]: dist.version for dist in importlib.metadata.distributions()},
        "thread_limit": 1, "viash_version": "0.9.7", "viash_sha256": VIASH_SHA,
        "java": subprocess.run(["java", "-version"], capture_output=True, text=True).stderr.strip(),
        "execution": "Generated native Viash executables, .engines := []; no Docker or Nextflow execution",
        "task_base": TASK, "common": COMMON, "core": CORE, "protocol_commit": PROTOCOL,
        "patch_sha256": sha256(BUNDLE / "upstream.patch"),
    })
    save(results / "dataset.json", {
        "url": DATA_URL, "sha256": DATA_SHA, "cells": 600, "features": 1500,
        "license": "CC BY 4.0; see parent evidence/provenance-and-license.json",
        "reference": "Dominguez2022crosstissue; DOI 10.1126/science.abl5197",
        "normalization_and_pca": "Prepared fields preserved; no train-fitted preprocessing claim",
    })
    native = ["-c", ".engines := []", "--runner", "executable"]
    executables = {}
    components = {
        "processor": PROCESSOR, **{m: "src/methods/" + m for m in METHODS},
        **{m: "src/metrics/" + m for m in METRICS},
    }
    for variant, repo in repos.items():
        for name, component in components.items():
            if variant == "candidate" and name not in METRICS:
                continue
            target = work / "executables" / variant / name
            run("build_" + variant + "_" + name,
                [viash, "build", component + "/config.vsh.yaml", *native, "-o", target], repo)
            executables[variant, name] = target / ("process_dataset" if name == "processor" else name)

    split_dir = work / "split"
    split_dir.mkdir()
    split = {name: split_dir / (name + ".h5ad") for name in ("train", "test", "solution")}
    argv = [executables["original", "processor"], "--input", source, "--seed", "123",
            "--num_test_batches", "1", "--obs_batch", "batch", "--obs_label", "cell_type"]
    for name, path in split.items():
        argv.extend(["--output_" + name, path])
    run("process_seed_123", argv)

    # Model processes receive training labels and unlabeled query only.
    # Finish both before reading truth for any audit or scorer invocation.
    predictions, timings = {}, {}
    for method in METHODS:
        prediction = results / (method + "_prediction.h5ad")
        timings[method] = run("predict_" + method, [
            executables["original", method], "--input_train", split["train"],
            "--input_test", split["test"], "--output", prediction,
        ])
        predictions[method] = prediction
    save(results / "model_runs.json", timings)
    save(results / "split_report.json", audit_split(source, split))
    truth = ad.read_h5ad(split["solution"])
    for method, path in predictions.items():
        pred = ad.read_h5ad(path)
        assert pred.obs_names.equals(truth.obs_names)
        pd.DataFrame({
            "cell_id": pred.obs_names, "truth": truth.obs["label"].astype(str).to_numpy(),
            "prediction": pred.obs["label_pred"].astype(str).to_numpy(),
        }).to_csv(results / (method + "_predictions.csv"), index=False, lineterminator="\n")

    for repo in repos.values():
        target = repo / RESOURCE
        target.mkdir(parents=True, exist_ok=True)
        for name, path in split.items():
            shutil.copyfile(path, target / (name + ".h5ad"))
        shutil.copyfile(predictions["knn"], target / "prediction.h5ad")
    original_tests = work / "original-test-config"
    shutil.copytree(repos["original"], original_tests,
                    ignore=shutil.ignore_patterns(".git", "target", ".viash_*"))
    for path in ("src/api/comp_metric.yaml", "src/metrics/test_input_pairs.py"):
        shutil.copyfile(repos["candidate"] / path, original_tests / path)
    for metric in METRICS:
        run("original_" + metric + "_regression_expected_failure",
            [viash, "test", "src/metrics/" + metric + "/config.vsh.yaml", *native],
            original_tests, expected=1, contains="Metric input-pair case: duplicate-both")
        run("candidate_" + metric + "_tests",
            [viash, "test", "src/metrics/" + metric + "/config.vsh.yaml", *native], repos["candidate"])

    pair_dir = work / "pairs"
    pair_dir.mkdir()
    pairs = {method: (split["solution"], path) for method, path in predictions.items()}
    malformed = (
        "duplicate_both", "duplicate_prediction", "reordered_prediction", "missing_prediction_cell",
        "empty_both", "empty_prediction", "wrong_dataset", "wrong_normalization",
        "missing_dataset", "missing_normalization",
    )
    for name in malformed:
        sol, pred = truth.copy(), ad.read_h5ad(predictions["logistic_regression"])
        if name in ("duplicate_both", "duplicate_prediction"):
            names = pred.obs_names.tolist()
            names[1] = names[0]
            pred.obs_names = names
            if name == "duplicate_both":
                sol.obs_names = names
        elif name == "reordered_prediction":
            pred = pred[::-1].copy()
        elif name == "missing_prediction_cell":
            pred = pred[1:].copy()
        elif name in ("empty_both", "empty_prediction"):
            pred = pred[:0].copy()
            if name == "empty_both":
                sol = sol[:0].copy()
        else:
            key = "dataset_id" if "dataset" in name else "normalization_id"
            if name.startswith("wrong_"):
                pred.uns[key] = "deliberately_different_from_solution"
            else:
                del pred.uns[key]
        directory = pair_dir / name
        directory.mkdir()
        sol_path, pred_path = directory / "solution.h5ad", directory / "prediction.h5ad"
        sol.write_h5ad(sol_path)
        pred.write_h5ad(pred_path)
        pairs[name] = sol_path, pred_path
    save(results / "pair_inputs.json", {
        name: {side: {"path": str(path.relative_to(work)), "sha256": sha256(path)}
               for side, path in zip(("solution", "prediction"), paths)}
        for name, paths in pairs.items()
    })

    old_rejected = {"duplicate_prediction", "reordered_prediction", "missing_prediction_cell", "empty_prediction"}
    outcomes, rows = [], []
    for variant in repos:
        for name, (solution, prediction) in pairs.items():
            row = {"variant": variant, "method": name, "seed": 123}
            for metric in METRICS:
                expected = int(name in (set(malformed) if variant == "candidate" else old_rejected))
                output = results / (variant + "_" + name + "_" + metric + ".h5ad")
                run("score_" + variant + "_" + name + "_" + metric, [
                    executables[variant, metric], "--input_prediction", prediction,
                    "--input_solution", solution, "--output", output,
                ], expected=expected)
                record = {"variant": variant, "case": name, "component": metric,
                          "exit_code": expected, "output_written": output.exists()}
                if expected:
                    assert not output.exists(), f"Rejected pair wrote {output}"
                else:
                    assert output.exists()
                    record.update(score_record(output))
                    record["output"] = output.name
                    if name in METHODS:
                        assert not record["nonfinite_metrics"]
                        row.update(record["values"])
                outcomes.append(record)
                save(results / "outcomes.json", outcomes)
            if name in METHODS:
                rows.append(row)
    for method in METHODS:
        left, right = [r for r in rows if r["method"] == method]
        for key in ("accuracy", "f1_macro", "f1_micro", "f1_weighted"):
            assert left[key] == right[key]
    save(results / "metrics.json", rows)
    with (results / "metrics.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    assert len(commands) == 62
    assert sum(r["expected_exit_code"] != 0 for r in commands) == 30
    save(results / "verification.json", {
        "completed": True, "component_commands": len(commands), "setup_commands": len(setup_commands),
        "expected_nonzero_component_commands": 30, "all_expected_statuses": True,
        "official_pairs": len(pairs), "scorer_invocations": len(outcomes),
        "candidate_tests_per_component": 3, "registered_pair_cases_per_component": 16,
        "all_invalid_candidate_pairs_rejected_without_output": True,
        "valid_official_scores_identical": True, "predictions_finished_before_truth_audit": True,
        "scope": "Input-pair correctness and compatibility; no biological-generalization or accuracy-gain claim",
    })
    print("Completed metric input-pair campaign", flush=True)


if __name__ == "__main__":
    main()
