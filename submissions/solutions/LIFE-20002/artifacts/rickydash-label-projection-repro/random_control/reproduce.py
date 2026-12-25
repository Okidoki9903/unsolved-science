#!/usr/bin/env python3
"""Execute the fixed-split seeded-random-control audit with native Viash components."""
from __future__ import annotations

import argparse
import csv
import hashlib
import importlib.metadata
import json
import math
from fractions import Fraction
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
PROTOCOL = "7b8570f6d8559305063bd9e9148d4f9b60b034c6"
DATA_URL = "https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad"
DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
VIASH_URL = "https://github.com/viash-io/viash/releases/download/0.9.7/viash"
VIASH_SHA = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
METHODS = ("logistic_regression", "knn")
METRICS = ("accuracy", "f1")
SEEDS = tuple(range(32))
REPEAT_SEEDS = (0, 31)
SCORE_IDS = ("accuracy", "f1_macro", "f1_micro", "f1_weighted")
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


def analyze_controls(rows, train, truth):
    training = train.obs["label"].astype(str).value_counts().to_dict()
    query = truth.obs["label"].astype(str).value_counts().to_dict()
    n_train, n_query = train.n_obs, truth.n_obs
    mean_num = sum(int(q) * int(training.get(label, 0)) for label, q in query.items())
    var_num = sum(int(q) * int(training.get(label, 0)) *
                  (n_train - int(training.get(label, 0))) for label, q in query.items())
    expectation = Fraction(mean_num, n_train * n_query)
    variance = Fraction(var_num, n_train * n_train * n_query * n_query)
    by_case = {row["case"]: row for row in rows}
    random_rows = [by_case[f"random_seed_{seed:02d}"] for seed in SEEDS]
    raw_summary = {}
    for metric in SCORE_IDS:
        values = np.array([row[metric] for row in random_rows])
        raw_summary[metric] = {
            "n_seeds": len(SEEDS), "mean": float(values.mean()),
            "sample_sd": float(values.std(ddof=1)),
            "minimum": float(values.min()), "maximum": float(values.max()),
        }
    analytical = {
        "mean_exact": str(expectation), "variance_exact": str(variance),
        "mean": float(expectation), "variance": float(variance),
        "sd_one_draw": math.sqrt(float(variance)),
        "sd_of_32_draw_mean": math.sqrt(float(variance) / len(SEEDS)),
        "observed_mean_minus_expectation": raw_summary["accuracy"]["mean"] - float(expectation),
        "unit": "Independent algorithmic predictions conditional on fixed labels, not biological replicates",
        "training_cells": n_train, "query_cells": n_query,
        "support": {label: {"train": int(training.get(label, 0)), "query": int(query.get(label, 0)),
                            "probability_exact": str(Fraction(int(training.get(label, 0)), n_train))}
                    for label in sorted(set(training) | set(query))},
    }
    scaled_rows = []
    for seed, random_row in zip(SEEDS, random_rows):
        for metric in SCORE_IDS:
            controls = {
                "random_labels": random_row[metric],
                "majority_vote": by_case["majority_vote"][metric],
                "true_labels": by_case["true_labels"][metric],
            }
            lo, hi = min(controls.values()), max(controls.values())
            for method in METHODS:
                raw = by_case[method][metric]
                scaled_rows.append({
                    "seed": seed, "metric": metric, "method": method, "raw": raw,
                    "lo": lo, "hi": hi,
                    "lower_controls": sorted(k for k, v in controls.items() if v == lo),
                    "upper_controls": sorted(k for k, v in controls.items() if v == hi),
                    "scaled": (raw - lo) / (hi - lo) if hi != lo else None,
                })
    scaled_summary = {}
    for method in METHODS:
        scaled_summary[method] = {}
        for metric in SCORE_IDS:
            values = [r["scaled"] for r in scaled_rows if r["method"] == method and r["metric"] == metric]
            defined = [v for v in values if v is not None]
            scaled_summary[method][metric] = {
                "defined": len(defined), "undefined": len(values) - len(defined),
                "mean": float(np.mean(defined)) if defined else None,
                "sample_sd": float(np.std(defined, ddof=1)) if len(defined) > 1 else None,
                "minimum": min(defined) if defined else None,
                "maximum": max(defined) if defined else None,
            }
    return {
        "seeds": list(SEEDS), "analytical_accuracy": analytical,
        "random_raw_summary": raw_summary, "scaled_rows": scaled_rows,
        "scaled_summary": scaled_summary,
        "scaling": {
            "source_commit": "b8223c2edcc67106f44b43e7e3fb68fcc1d5873b",
            "execution": "Formula reconstruction; R/Nextflow report not executed",
            "formula": "(raw - min(random, majority, true)) / (max(random, majority, true) - min(...))",
            "one_random_realization_per_anchor_set": True,
            "zero_denominator": "undefined; no substitution",
        },
        "interpretation": "32 prespecified draws repeated in a second campaign, not 64 independent draws",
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
        "protocol_amendment_sha256": sha256(BUNDLE / "PROTOCOL_AMENDMENT.md"),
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
        "processor": PROCESSOR,
        **{m: "src/methods/" + m for m in METHODS},
        **{m: "src/metrics/" + m for m in METRICS},
        **{m: "src/control_methods/" + m for m in ("random_labels", "majority_vote", "true_labels")},
    }
    for variant, repo in repos.items():
        for name, component in components.items():
            if variant == "candidate" and name != "random_labels":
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

    # Complete fixed-method predictions before opening truth for analysis.
    predictions, timings, cases = {}, {}, []
    for method in METHODS:
        output = results / (method + "_prediction.h5ad")
        timings[method] = run("predict_" + method, [
            executables["original", method], "--input_train", split["train"],
            "--input_test", split["test"], "--output", output,
        ])
        predictions[method] = output
        cases.append({"case": method, "method": method, "role": "method", "seed": None})
    save(results / "model_runs.json", timings)

    def predict_control(case, method, variant="original", seed=None, solution=None):
        output = results / (case + "_prediction.h5ad")
        argv = [executables[variant, method], "--input_train", split["train"],
                "--input_test", split["test"], "--input_solution", solution or split["solution"],
                "--output", output]
        if seed is not None:
            argv += ["--seed", str(seed)]
        run("predict_" + case, argv)
        predictions[case] = output
        return output

    for method in ("majority_vote", "true_labels"):
        predict_control(method, method)
        cases.append({"case": method, "method": method, "role": "control", "seed": None})
    for seed in SEEDS:
        case = f"random_seed_{seed:02d}"
        predict_control(case, "random_labels", variant="candidate", seed=seed)
        cases.append({"case": case, "method": "random_labels", "role": "control", "seed": seed})

    save(results / "split_report.json", audit_split(source, split))
    train, truth = ad.read_h5ad(split["train"]), ad.read_h5ad(split["solution"])
    assert not train.obs["label"].isna().any() and not truth.obs["label"].isna().any()
    prediction_rows = []
    for case in cases:
        obj = ad.read_h5ad(predictions[case["case"]])
        assert obj.obs_names.equals(truth.obs_names)
        assert not obj.obs["label_pred"].isna().any()
        for cell, target, pred in zip(obj.obs_names, truth.obs["label"].astype(str),
                                     obj.obs["label_pred"].astype(str)):
            prediction_rows.append({**case, "cell_id": cell, "truth": target, "prediction": pred})
    pd.DataFrame(prediction_rows).to_csv(results / "predictions.csv", index=False, lineterminator="\n")

    repeats = []
    for seed in REPEAT_SEEDS:
        case = f"random_repeat_{seed:02d}"
        original = f"random_seed_{seed:02d}"
        path = predict_control(case, "random_labels", variant="candidate", seed=seed)
        assert sha256(path) == sha256(predictions[original])
        cases.append({"case": case, "method": "random_labels", "role": "repeat", "seed": seed})
        repeats.append({"seed": seed, "base": original, "repeat": case,
                        "prediction_sha256": sha256(path), "identical_prediction": True})

    # Counterfactual truth is a constructed control-dependence probe only.
    changed_truth = truth.copy()
    values = truth.obs["label"].astype(str).to_numpy()
    rotated = np.roll(values, 1)
    changed_count = int(np.count_nonzero(rotated != values))
    assert changed_count > 0, "The declared truth intervention must actually change labels"
    changed_truth.obs["label"] = pd.Categorical(rotated, categories=truth.obs["label"].cat.categories)
    intervention_path = work / "solution_rotated.h5ad"
    changed_truth.write_h5ad(intervention_path)
    dependencies = []
    for method, base, seed, variant in (
        ("random_labels", "random_seed_00", 0, "candidate"),
        ("majority_vote", "majority_vote", None, "original"),
        ("true_labels", "true_labels", None, "original"),
    ):
        case = method + "_rotated_truth"
        path = predict_control(case, method, variant=variant, seed=seed, solution=intervention_path)
        pred = ad.read_h5ad(path)
        assert pred.obs_names.equals(truth.obs_names)
        if method != "true_labels":
            assert sha256(path) == sha256(predictions[base])
        else:
            assert pred.obs["label_pred"].astype(str).tolist() == rotated.tolist()
        dependencies.append({
            "method": method, "seed": seed, "prediction": path.name,
            "matches_unperturbed_prediction": sha256(path) == sha256(predictions[base]),
            "prediction_sha256": sha256(path),
            "copies_supplied_solution": method == "true_labels",
        })
    save(results / "solution_intervention.json", {
        "intervention": "cyclic positional rotation by one row", "changed_labels": changed_count,
        "solution_sha256": sha256(intervention_path), "query_cells": truth.n_obs,
        "predictions": dependencies, "used_as_scaling_anchor": False,
    })

    # Full original source executed with controlled ambient state, explicitly a
    # direct-Python reference rather than a native old seeded CLI.
    references = []
    for seed in REPEAT_SEEDS:
        output = results / f"original_controlled_{seed:02d}_prediction.h5ad"
        run(f"original_direct_reference_{seed:02d}", [
            sys.executable, BUNDLE / "controlled_original.py",
            "--source", repos["original"] / "src/control_methods/random_labels/script.py",
            "--input-train", split["train"], "--input-test", split["test"],
            "--input-solution", split["solution"], "--output", output, "--seed", str(seed),
        ])
        assert sha256(output) == sha256(predictions[f"random_seed_{seed:02d}"])
        references.append({"seed": seed, "prediction": output.name,
                           "sha256": sha256(output), "matches_candidate": True,
                           "execution": "Full original script, direct Python with controlled global seed"})
    save(results / "original_reference.json", references)

    for repo in repos.values():
        target = repo / RESOURCE
        target.mkdir(parents=True, exist_ok=True)
        for name, path in split.items():
            shutil.copyfile(path, target / (name + ".h5ad"))
        shutil.copyfile(predictions["knn"], target / "prediction.h5ad")
    for variant, method in (
        ("original", "random_labels"), ("candidate", "random_labels"),
        ("original", "majority_vote"), ("original", "true_labels"),
    ):
        run("tests_" + variant + "_" + method,
            [viash, "test", "src/control_methods/" + method + "/config.vsh.yaml", *native], repos[variant])

    unsupported = results / "original_undefined_seed_prediction.h5ad"
    run("original_undefined_seed_option", [
        executables["original", "random_labels"], "--input_train", split["train"],
        "--input_test", split["test"], "--input_solution", split["solution"],
        "--output", unsupported, "--seed", "0",
    ], contains="not a defined parameter")
    assert unsupported.exists()
    save(results / "undefined_option_probe.json", {
        "exit_code": 0, "warned_undefined_seed": True, "output": unsupported.name,
        "seed_honored": False, "prediction_sha256": sha256(unsupported),
        "excluded_from_seeded_equality_and_score_analysis": True,
    })

    outcomes, rows = [], []
    for case in cases:
        row = dict(case)
        for metric in METRICS:
            output = results / (case["case"] + "_" + metric + ".h5ad")
            run("score_" + case["case"] + "_" + metric, [
                executables["original", metric], "--input_prediction", predictions[case["case"]],
                "--input_solution", split["solution"], "--output", output,
            ])
            record = {**case, "component": metric, "output": output.name, **score_record(output)}
            assert not record["nonfinite_metrics"]
            outcomes.append(record)
            row.update(record["values"])
            save(results / "outcomes.json", outcomes)
        rows.append(row)
    by_case = {row["case"]: row for row in rows}
    for row in repeats:
        for metric in METRICS:
            first = results / (row["base"] + "_" + metric + ".h5ad")
            second = results / (row["repeat"] + "_" + metric + ".h5ad")
            assert sha256(first) == sha256(second)
        row["identical_scores"] = True
    assert all(by_case["true_labels"][metric] == 1.0 for metric in SCORE_IDS)
    for method in METHODS:
        expected_accuracy = {"logistic_regression": 121 / 256, "knn": 99 / 256}[method]
        assert by_case[method]["accuracy"] == expected_accuracy
    save(results / "seed_repeats.json", repeats)
    save(results / "metrics.json", rows)
    pd.DataFrame(rows).to_csv(results / "metrics.csv", index=False, lineterminator="\n")
    analysis = analyze_controls(rows, train, truth)
    save(results / "analysis.json", analysis)
    flat_scaled = [{**r, "lower_controls": "|".join(r["lower_controls"]),
                    "upper_controls": "|".join(r["upper_controls"])} for r in analysis["scaled_rows"]]
    pd.DataFrame(flat_scaled).to_csv(results / "scaled_scores.csv", index=False, lineterminator="\n")

    assert len(commands) == 134, len(commands)
    assert len(outcomes) == 76
    assert len(rows) == 38
    save(results / "verification.json", {
        "completed": True, "component_commands": len(commands), "setup_commands": len(setup_commands),
        "expected_nonzero_component_commands": 0, "all_expected_statuses": True,
        "seeded_random_predictions": len(SEEDS), "independent_repeat_predictions": len(REPEAT_SEEDS),
        "scored_prediction_cases": len(rows), "scorer_invocations": len(outcomes),
        "raw_metric_values": len(rows) * len(SCORE_IDS),
        "base_random_draws_for_analysis": len(SEEDS),
        "candidate_registered_test_scripts": 3, "other_registered_test_scripts": 2,
        "solution_intervention_changed_labels": changed_count,
        "negative_control_solution_invariance": True, "true_control_copies_supplied_labels": True,
        "all_true_label_metrics_are_one": True,
        "seeded_candidate_matches_controlled_original_direct_reference": True,
        "predictions_finished_before_truth_audit": True,
        "official_metric_formulas_unchanged": True,
        "scope": "Opt-in control reproducibility and conditional Monte Carlo variability; no biological generalization",
    })
    print("Completed seeded-random-control campaign", flush=True)


if __name__ == "__main__":
    main()
