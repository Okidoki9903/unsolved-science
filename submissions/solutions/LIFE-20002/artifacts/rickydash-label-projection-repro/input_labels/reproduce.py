#!/usr/bin/env python3
"""Reproduce the source-label audit with pinned, native Viash components.

Install requirements.txt in Python 3.12. Use a new --work-dir for every run.
Expression-bearing official inputs/splits stay outside this evidence bundle.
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
import numpy as np
import pandas as pd
from scipy import sparse

from evidence.discovery.run_native import fixture

BUNDLE = Path(__file__).resolve().parent
TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
PROTOCOL = "1d8bf5bed22d008d89546780f3d2c63a53eec5fc"
DATA_URL = "https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
VIASH_URL = "https://github.com/viash-io/viash/releases/download/0.9.7/viash"
VIASH_SHA = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
PROCESSOR = "src/data_processors/process_dataset"
METHODS = ("logistic_regression", "knn")
PARTS = ("train", "test", "solution")


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def check_hash(path, digest):
    if sha256(path) != digest:
        raise RuntimeError(f"Unexpected SHA-256: {path}")


def dense(value):
    return value.toarray() if sparse.issparse(value) else np.asarray(value)


def array_hash(value):
    array = np.ascontiguousarray(dense(value))
    digest = hashlib.sha256()
    digest.update(str(array.dtype).encode())
    digest.update(json.dumps(array.shape).encode())
    digest.update(array.tobytes())
    return digest.hexdigest()


def split_audit(source, paths):
    data = ad.read_h5ad(source)
    output = {name: ad.read_h5ad(path) for name, path in paths.items()}
    train, test, solution = (output[key] for key in PARTS)
    assert train.obs_names.is_unique and test.obs_names.is_unique
    assert set(train.obs_names).isdisjoint(test.obs_names)
    assert set(train.obs_names) | set(test.obs_names) == set(data.obs_names)
    assert test.obs_names.equals(solution.obs_names)
    assert "label" not in test.obs and "cell_type" not in test.obs
    assert set(train.obs["batch"]).isdisjoint(test.obs["batch"])
    records = {}
    for part, obj in output.items():
        pos = data.obs_names.get_indexer(obj.obs_names)
        assert np.all(pos >= 0)
        assert obj.var_names.equals(data.var_names)
        pd.testing.assert_frame_equal(obj.var, data.var[obj.var.columns])
        assert obj.obs["batch"].tolist() == data.obs.loc[obj.obs_names, "batch"].tolist()
        numeric = {}
        for name in ("counts", "normalized"):
            assert np.array_equal(dense(obj.layers[name]), dense(data.layers[name][pos]))
            numeric[name] = array_hash(obj.layers[name])
        assert np.array_equal(obj.obsm["X_pca"], data.obsm["X_pca"][pos])
        numeric["X_pca"] = array_hash(obj.obsm["X_pca"])
        if part != "test":
            assert not obj.obs["label"].isna().any()
            assert obj.obs["label"].tolist() == data.obs.loc[obj.obs_names, "cell_type"].tolist()
        records[part] = {"n_cells": obj.n_obs, "ordered_cell_ids": obj.obs_names.tolist(),
                         "observed_batches": sorted(set(obj.obs["batch"].tolist())),
                         "file_sha256": sha256(paths[part]), "numeric_sha256": numeric}
    train_counts = train.obs["label"].value_counts().to_dict()
    query_counts = solution.obs["label"].value_counts().to_dict()
    support = [{"label": label, "train": int(train_counts.get(label, 0)),
                "query": int(query_counts.get(label, 0))}
               for label in sorted(set(train_counts) | set(query_counts))]
    return {"source_sha256": sha256(source), "parts": records, "label_support": support,
            "unseen_query_labels": sorted(set(query_counts) - set(train_counts)),
            "cells_complete_disjoint": True, "batch_categories_disjoint": True,
            "query_solution_aligned": True, "query_has_no_label": True,
            "numeric_fields_preserved": True}


def metric_values(path):
    score = ad.read_h5ad(path)
    names = np.atleast_1d(score.uns["metric_ids"]).tolist()
    values = np.atleast_1d(score.uns["metric_values"]).tolist()
    assert len(names) == len(values) and all(np.isfinite(values))
    return dict(zip(names, map(float, values)))


def write_csv(path, rows, fields):
    with Path(path).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    work = args.work_dir.resolve()
    if work.exists():
        raise RuntimeError("Use a new work directory; previous evidence is never overwritten")
    if platform.python_version_tuple()[:2] != ("3", "12"):
        raise RuntimeError("Use the declared Python 3.12 environment")
    for line in (BUNDLE / "requirements.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            name, version = line.split("==")
            assert importlib.metadata.version(name) == version, name
    results, logs = work / "results", work / "results/logs"
    logs.mkdir(parents=True)
    env = os.environ.copy()
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env.get("PATH", "")
    env["PYTHONHASHSEED"] = "0"
    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[key] = "1"
    commands, setup_commands = [], []

    def run(name, argv, cwd=None, expected=0, setup=False, contains=None):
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
        target = setup_commands if setup else commands
        target.append(record)
        save(results / ("setup_commands.json" if setup else "commands.json"), target)
        print(f"{name}: exit {child.returncode}; {record['wall_seconds']:.3f} s", flush=True)
        assert child.returncode == expected, f"Unexpected exit; inspect {name}.log"
        if contains:
            assert contains in (logs / (name + ".log")).read_text(), name
        return record

    def checkout(name, url, revision):
        path = work / name
        run("setup_clone_" + name, ["git", "clone", "--no-checkout", url, path], setup=True)
        run("setup_checkout_" + name, ["git", "checkout", "--detach", revision], path, setup=True)
        assert git(path, "rev-parse", "HEAD") == revision
        return path

    core = checkout("core", "https://github.com/openproblems-bio/core.git", CORE)
    env["PYTHONPATH"] = str(core / "packages/python/openproblems/src")
    repos = {}
    for variant in ("original", "candidate"):
        repo = checkout(variant, "https://github.com/openproblems-bio/task_label_projection.git", TASK)
        run("setup_submodule_" + variant, ["git", "submodule", "update", "--init", "--recursive"], repo, setup=True)
        assert git(repo / "common", "rev-parse", "HEAD") == COMMON
        if variant == "candidate":
            run("setup_patch_candidate", ["git", "apply", BUNDLE / "upstream.patch"], repo, setup=True)
        repos[variant] = repo
    expected_sources = json.loads((BUNDLE / "source_hashes.json").read_text())
    for variant, sources in expected_sources.items():
        for path, digest in sources.items():
            check_hash(repos[variant] / path, digest)
    save(results / "source_hashes.json", expected_sources)
    viash, source = work / "viash", work / "dataset.h5ad"
    for name, url, path, digest in (("viash", VIASH_URL, viash, VIASH_SHA),
                                    ("dataset", DATA_URL, source, DATA_SHA)):
        run("setup_download_" + name, ["curl", "-fL", "--retry", "2", "--max-time", "120", "-o", path, url], setup=True)
        check_hash(path, digest)
    viash.chmod(0o755)
    for repo in repos.values():
        resource = repo / "resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
        resource.parent.mkdir(parents=True)
        shutil.copyfile(source, resource)
    save(results / "environment.json", {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(), "python": platform.python_version(),
        "platform": platform.platform(), "cpu_count": os.cpu_count(),
        "mem_total_kib": int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                                  if line.startswith("MemTotal:"))),
        "free_disk_bytes": shutil.disk_usage(work).free,
        "packages": {dist.metadata["Name"]: dist.version for dist in importlib.metadata.distributions()},
        "thread_limit": 1, "java": subprocess.run(["java", "-version"], capture_output=True, text=True).stderr.strip(),
        "viash_version": "0.9.7", "viash_sha256": VIASH_SHA,
        "execution": "Generated native Viash executable; .engines := []; no Docker or Nextflow execution",
        "task_base": TASK, "common": COMMON, "core": CORE, "protocol_commit": PROTOCOL,
        "patch_sha256": sha256(BUNDLE / "upstream.patch"),
        "runner_sha256": sha256(Path(__file__)),
    })
    native = ["-c", ".engines := []", "--runner", "executable"]
    components = {"processor": PROCESSOR,
                  **{m: "src/methods/" + m for m in METHODS},
                  **{m: "src/metrics/" + m for m in ("accuracy", "f1")},
                  **{m: "src/control_methods/" + m for m in ("majority_vote", "random_labels")}}
    executables = {}
    for variant, repo in repos.items():
        for name, component in components.items():
            if variant == "candidate" and name != "processor":
                continue
            target = work / "executables" / variant / name
            run("build_" + variant + "_" + name, [viash, "build", component + "/config.vsh.yaml", *native, "-o", target], repo)
            executables[variant, name] = target / ("process_dataset" if name == "processor" else name)

    def process(variant, case, input_path, seed=123, obs_label="cell_type", expected=0, destination=None):
        directory = destination or work / "splits" / variant / case
        directory.mkdir(parents=True, exist_ok=True)
        paths = {part: directory / (part + ".h5ad") for part in PARTS}
        argv = [executables[variant, "processor"], "--input", input_path, "--seed", str(seed),
                "--num_test_batches", "1", "--obs_batch", "batch", "--obs_label", obs_label]
        for part, path in paths.items():
            argv.extend(["--output_" + part, path])
        run("process_" + variant + "_" + case, argv, expected=expected,
            contains="contains missing values" if expected else None)
        if expected:
            assert not any(path.exists() for path in paths.values())
        return paths

    synthetic = results / "synthetic"
    synthetic.mkdir()
    synthetic_source = synthetic / "source.h5ad"
    fixture().write_h5ad(synthetic_source)
    synthetic_split = process("original", "synthetic", synthetic_source, seed=1, destination=synthetic)
    process("candidate", "synthetic", synthetic_source, seed=1, expected=1)
    synthetic_predictions = {}
    for method in ("knn", "majority_vote", "random_labels"):
        output = synthetic / (method + "_prediction.h5ad")
        argv = [executables["original", method], "--input_train", synthetic_split["train"],
                "--input_test", synthetic_split["test"], "--output", output]
        if method != "knn":
            argv.extend(["--input_solution", synthetic_split["solution"]])
        run("synthetic_" + method, argv)
        synthetic_predictions[method] = ad.read_h5ad(output).obs["label_pred"].tolist()
    synth_train = ad.read_h5ad(synthetic_split["train"])
    assert synth_train.n_obs == 10 and synth_train.obs["label"].isna().sum() == 5
    assert synthetic_predictions == {"knn": ["nan", "A"], "majority_vote": ["A", "A"], "random_labels": ["A", "A"]}
    save(synthetic / "finding.json", {"source_sha256": sha256(synthetic_source), "seed": 1,
         "train_cells": 10, "query_cells": 2, "missing_training_labels": 5,
         "predictions": synthetic_predictions, "original_accepts_missing": True,
         "candidate_rejects_before_output": True, "synthetic_scores_computed": False})

    # Canonical processing and all model predictions precede truth analysis.
    splits = {variant: process(variant, "canonical", source) for variant in repos}
    model_runs = []
    for variant, paths in splits.items():
        for method in METHODS:
            output = results / f"{variant}_{method}_prediction.h5ad"
            record = run(f"predict_{variant}_{method}", [executables["original", method],
                         "--input_train", paths["train"], "--input_test", paths["test"], "--output", output])
            model_runs.append({"variant": variant, "method": method, **record})
    save(results / "model_runs.json", model_runs)
    audits = {variant: split_audit(source, paths) for variant, paths in splits.items()}
    assert audits["original"] == audits["candidate"]
    save(results / "split_audit.json", audits)
    write_csv(results / "label_support.csv", audits["original"]["label_support"], ["label", "train", "query"])

    data = ad.read_h5ad(source)
    assert data.shape == (600, 1500) and not data.obs["cell_type"].isna().any()
    query_mask = data.obs["batch"].eq("A29")
    assert query_mask.sum() == 256
    derived = {}
    for case in ("label_alias", "null_train", "null_query"):
        obj = data.copy()
        if case == "label_alias":
            obj.obs["manual_annotation"] = obj.obs["cell_type"].copy()
            obj.obs["cell_type"] = pd.Categorical([None] * data.n_obs,
                                                  categories=data.obs["cell_type"].cat.categories)
        else:
            positions = np.flatnonzero(query_mask.to_numpy() if case == "null_query" else ~query_mask.to_numpy())
            obj.obs.loc[obj.obs_names[positions[0]], "cell_type"] = np.nan
        path = work / (case + ".h5ad")
        obj.write_h5ad(path)
        derived[case] = path
    invalid_outcomes, alias_hashes = [], {}
    for variant in repos:
        for case, path in derived.items():
            invalid = case.startswith("null_")
            expected = 1 if variant == "candidate" and invalid else 0
            paths = process(variant, case, path, obs_label="manual_annotation" if case == "label_alias" else "cell_type",
                            expected=expected)
            if not invalid:
                alias_hashes[variant] = {part: sha256(p) for part, p in paths.items()}
                assert all(sha256(paths[part]) == sha256(splits[variant][part]) for part in PARTS)
            else:
                record = {"variant": variant, "case": case, "exit_code": expected,
                          "outputs_exist": {part: p.exists() for part, p in paths.items()}}
                if variant == "original":
                    missing = {part: int(ad.read_h5ad(paths[part]).obs["label"].isna().sum())
                               for part in ("train", "solution")}
                    assert missing == ({"train": 1, "solution": 0} if case == "null_train" else {"train": 0, "solution": 1})
                    record["missing_labels"] = missing
                    record["output_sha256"] = {part: sha256(p) for part, p in paths.items()}
                invalid_outcomes.append(record)
    save(results / "dataset.json", {"url": DATA_URL, "sha256": DATA_SHA, "cells": 600, "features": 1500,
         "source_missing_label_count": 0, "source_pca_dimensions": int(data.obsm["X_pca"].shape[1]),
         "license": "CC BY 4.0; parent evidence/provenance-and-license.json",
         "reference": "Dominguez Conde et al.; DOI 10.1126/science.abl5197",
         "derived_inputs_sha256": {name: sha256(p) for name, p in derived.items()},
         "derived_input_purpose": "Valid alias compatibility / deliberately invalid null annotations; no invalid-input scoring"})

    metrics, prediction_rows = [], []
    for variant, paths in splits.items():
        truth = ad.read_h5ad(paths["solution"])
        for method in METHODS:
            prediction = results / f"{variant}_{method}_prediction.h5ad"
            pred = ad.read_h5ad(prediction)
            assert pred.obs_names.equals(truth.obs_names)
            row = {"variant": variant, "method": method}
            for metric in ("accuracy", "f1"):
                output = results / f"{variant}_{method}_{metric}.h5ad"
                run(f"score_{variant}_{method}_{metric}", [executables["original", metric],
                    "--input_prediction", prediction, "--input_solution", paths["solution"], "--output", output])
                row.update(metric_values(output))
            metrics.append(row)
            prediction_rows.extend({"variant": variant, "method": method, "cell_id": cell,
                                     "truth": label, "prediction": predicted}
                                   for cell, label, predicted in zip(truth.obs_names, truth.obs["label"], pred.obs["label_pred"]))
    save(results / "metrics.json", metrics)
    write_csv(results / "metrics.csv", metrics, ["variant", "method", "accuracy", "f1_macro", "f1_micro", "f1_weighted"])
    write_csv(results / "predictions.csv", prediction_rows, ["variant", "method", "cell_id", "truth", "prediction"])
    equality = {}
    for method in METHODS:
        for kind in ("prediction", "accuracy", "f1"):
            first, second = (results / f"{variant}_{method}_{kind}.h5ad" for variant in repos)
            assert sha256(first) == sha256(second)
            equality[f"{method}_{kind}"] = sha256(first)
    save(results / "compatibility.json", {"canonical_split_bytes_equal": True,
         "label_alias_split_bytes_equal": True, "alias_sha256": alias_hashes,
         "prediction_and_score_sha256": equality, "invalid_input_outcomes": invalid_outcomes,
         "models_fit_on_invalid_official_copies": False, "invalid_inputs_scored": False})

    # Tests use generated canonical task resources, not hand-labelled dummy outputs.
    for repo in repos.values():
        target = repo / "resources_test/task_label_projection/cxg_immune_cell_atlas"
        target.mkdir(parents=True)
        for part, path in splits["original"].items():
            shutil.copyfile(path, target / (part + ".h5ad"))
        shutil.copyfile(results / "original_knn_prediction.h5ad", target / "prediction.h5ad")
    run("tests_original_processor", [viash, "test", PROCESSOR + "/config.vsh.yaml", *native], repos["original"])
    run("tests_candidate_processor", [viash, "test", PROCESSOR + "/config.vsh.yaml", *native], repos["candidate"])
    for method in METHODS:
        run("tests_original_" + method, [viash, "test", "src/methods/" + method + "/config.vsh.yaml", *native], repos["original"])
    old_test = work / "original-new-test"
    shutil.copytree(repos["original"], old_test, ignore=shutil.ignore_patterns(".git", "target", ".viash_*"))
    for name in ("config.vsh.yaml", "test_labels.py"):
        shutil.copyfile(repos["candidate"] / PROCESSOR / name, old_test / PROCESSOR / name)
    run("original_regression_expected_failure", [viash, "test", PROCESSOR + "/config.vsh.yaml", *native], old_test,
        expected=1, contains="training_null: processor accepted invalid labels")
    save(results / "completion.json", {"complete": True,
         "component_commands": len(commands), "setup_commands": len(setup_commands),
         "all_exit_codes_expected": all(c["exit_code"] == c["expected_exit_code"] for c in commands + setup_commands),
         "native_execution_only": True, "scientific_scope": "Synthetic input-contract finding and valid small-resource compatibility"})
    print("Completed source-label audit; no background job remains in this runner.", flush=True)


if __name__ == "__main__":
    main()
