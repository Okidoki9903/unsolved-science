#!/usr/bin/env python3
"""Confirm missing-label behavior in unchanged, generated native entrypoints."""
import argparse
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import random
import subprocess
import sys
import time

import anndata as ad
import numpy as np
import pandas as pd


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n")


def fixture():
    labels = pd.Categorical([None] * 5 + ["A"] * 7, categories=["A"])
    obs = pd.DataFrame({"cell_type": labels,
                        "batch": pd.Categorical(["train"] * 10 + ["query"] * 2,
                                                categories=["query", "train"])},
                       index=[f"cell_{i:02}" for i in range(12)])
    var = pd.DataFrame({"feature_id": ["g0", "g1", "g2"],
                        "feature_name": ["G0", "G1", "G2"],
                        "hvg": [True] * 3, "hvg_score": [3., 2., 1.]},
                       index=["g0", "g1", "g2"])
    pca = np.array([[i / 100, 0] for i in range(5)] +
                   [[100 + i / 100, 0] for i in range(5)] + [[0., 0.], [100., 0.]])
    return ad.AnnData(obs=obs, var=var,
                      layers={"counts": np.ones((12, 3), dtype=np.int32),
                              "normalized": np.ones((12, 3), dtype=np.float64)},
                      obsm={"X_pca": pca},
                      uns={"dataset_id": "synthetic_missing_source_labels",
                           "dataset_name": "Synthetic missing source labels",
                           "dataset_url": "https://github.com/openproblems-bio/task_label_projection",
                           "dataset_reference": "Synthetic software fixture; no biological observations",
                           "dataset_summary": "Deterministic invalid source-label discovery",
                           "dataset_description": "Five null training annotations near zero and five A near 100",
                           "dataset_organism": "synthetic", "normalization_id": "synthetic"})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("task", "core", "viash", "work-dir"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    task, core, viash, work = (getattr(args, name).resolve()
                               for name in ("task", "core", "viash", "work_dir"))
    if work.exists():
        raise RuntimeError("Use a fresh work directory")
    def rev(repo):
        return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    assert rev(task) == "f37b6048a071ee81280b05e4b5c582903fa6287b"
    assert not subprocess.check_output(["git", "-C", str(task), "diff", "--", "src"], text=True)
    assert rev(task / "common") == "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
    assert rev(core) == "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
    assert hashlib.sha256(viash.read_bytes()).hexdigest() == "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
    (work / "logs").mkdir(parents=True)
    env = os.environ.copy()
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env.get("PATH", "")
    env["PYTHONPATH"] = str(core / "packages/python/openproblems/src")
    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[key] = "1"
    env["PYTHONHASHSEED"] = "0"
    commands = []
    def run(name, argv):
        start = time.monotonic()
        argv = list(map(str, argv))
        with (work / "logs" / (name + ".log")).open("w") as log:
            child = subprocess.Popen(argv, cwd=task, env=env, stdout=log, stderr=subprocess.STDOUT)
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        commands.append({"name": name, "argv": argv, "cwd": str(task),
                         "exit_code": child.returncode, "wall_seconds": time.monotonic() - start,
                         "max_rss_kib": usage.ru_maxrss, "log": "logs/" + name + ".log"})
        save(work / "commands.json", commands)
        print(name, child.returncode, flush=True)
        if child.returncode:
            raise RuntimeError(f"Inspect {name}.log")
    native = ["-c", ".engines := []", "--runner", "executable"]
    components = {"process_dataset": "data_processors", "knn": "methods",
                  "majority_vote": "control_methods", "random_labels": "control_methods"}
    for name, group in components.items():
        run("build_" + name, [viash, "build", f"src/{group}/{name}/config.vsh.yaml", *native,
                              "-o", work / "executables" / name])
    source = work / "source.h5ad"
    fixture().write_h5ad(source)
    assert random.Random(1).sample(["query", "train"], 1) == ["query"]
    paths = {part: work / (part + ".h5ad") for part in ("train", "test", "solution")}
    run("process_missing_labels", [work / "executables/process_dataset/process_dataset",
                                    "--input", source, "--seed", "1", "--num_test_batches", "1",
                                    "--output_train", paths["train"], "--output_test", paths["test"],
                                    "--output_solution", paths["solution"]])
    for name in ("knn", "majority_vote", "random_labels"):
        run(name, [work / "executables" / name / name,
                   "--input_train", paths["train"], "--input_test", paths["test"],
                   *(["--input_solution", paths["solution"]] if name != "knn" else []),
                   "--output", work / (name + ".h5ad")])
    train, query = (ad.read_h5ad(paths[p]) for p in ("train", "test"))
    predictions = {name: ad.read_h5ad(work / (name + ".h5ad")).obs["label_pred"].tolist()
                   for name in ("knn", "majority_vote", "random_labels")}
    assert train.n_obs == 10 and query.n_obs == 2
    assert train.obs["label"].isna().sum() == 5
    assert "label" not in query.obs
    assert predictions == {"knn": ["nan", "A"], "majority_vote": ["A", "A"], "random_labels": ["A", "A"]}
    save(work / "finding.json", {"task": rev(task), "common": rev(task / "common"), "core": rev(core),
         "execution": "generated native Viash 0.9.7 executable; engines disabled; no Docker/Nextflow",
         "python": platform.python_version(),
         "packages": {n: importlib.metadata.version(n) for n in ("anndata", "numpy", "pandas", "scikit-learn")},
         "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
         "seed": 1, "selected_batch": "query", "train_cells": 10, "query_cells": 2,
         "missing_training_labels": 5, "observed_training_labels": {"A": 5},
         "query_cell_ids": query.obs_names.tolist(), "predictions": predictions,
         "native_hypothesis_confirmed": True, "synthetic_scores_computed": False})


if __name__ == "__main__":
    main()
