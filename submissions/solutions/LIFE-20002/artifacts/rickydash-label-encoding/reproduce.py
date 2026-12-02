"""Reproduce the paired label-encoding experiment with native Viash on Linux."""

import argparse
import hashlib
import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from tempfile import NamedTemporaryFile

import anndata as ad
import h5py
import numpy as np
import pandas as pd
from anndata.io import write_elem

BUNDLE = Path(__file__).resolve().parent
TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
FIXED_TREE = "3e746e9bc704ed312022497c195f1ccc3c1f232c"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
PREFIX = "https://openproblems-data.s3.amazonaws.com/resources_test/task_label_projection/cxg_immune_cell_atlas/"
INPUTS = {
    "solution.h5ad": "845a7d3e7511689e432fe328f5abeee2f3550517fe0650209f1450186e39ae43",
    "prediction.h5ad": "755102926edfce408db714750ba79e133fa4a4c448a22b9956ac3c1b18adf88d",
    "score.h5ad": "3262c247c49a98bed311f5d8655cba16e7ac4f87e8be66d264e50f73e4f89b91",
}
VIASH = "https://github.com/viash-io/viash/releases/download/0.9.7/viash"
VIASH_HASH = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
METRICS = {"accuracy": ["accuracy"], "f1": ["f1_macro", "f1_micro", "f1_weighted"]}


def git(directory, *args):
    return subprocess.check_output(["git", *map(str, args)], cwd=directory, text=True).strip()


def checkout(work, name, url, commit):
    target = work / name
    git(work, "clone", "--quiet", "--no-checkout", url, target)
    git(target, "checkout", "--quiet", "--detach", commit)
    if git(target, "rev-parse", "HEAD") != commit:
        raise ValueError(f"Wrong checkout for {name}")
    return target


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def acquire(cache, name, url, expected):
    path = cache / name
    if not path.is_file():
        with NamedTemporaryFile(dir=cache, delete=False) as handle:
            part = Path(handle.name)
        try:
            subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "4",
                            "--max-time", "150", "--output", part, url], check=True)
            if digest(part) != expected:
                raise ValueError(f"Downloaded checksum mismatch for {name}")
            part.replace(path)
        finally:
            part.unlink(missing_ok=True)
    if digest(path) != expected:
        raise ValueError(f"Cached checksum mismatch for {name}")
    return path


def dump(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n")


def confusion_scores(truth, predictions):
    counts = Counter(zip(truth, predictions, strict=True))
    actual = Counter(truth)
    predicted = Counter(predictions)
    labels = sorted(actual.keys() | predicted.keys())
    n = len(truth)
    correct = sum(counts[label, label] for label in labels)
    f1 = {k: Fraction(2 * counts[k, k], actual[k] + predicted[k]) for k in labels}
    return {
        "cells": n, "correct": correct, "true_classes": len(actual),
        "predicted_classes": len(predicted), "observed_union": len(labels),
        "confusion": [[a, b, count] for (a, b), count in sorted(counts.items())],
        "scores": {
            "accuracy": float(Fraction(correct, n)),
            "f1_macro": float(sum(f1.values()) / len(labels)),
            "f1_micro": float(Fraction(correct, n)),
            "f1_weighted": float(sum(actual[k] * f1[k] for k in labels) / n),
        },
    }


def variants(work, original, key):
    source = ad.read_h5ad(original)
    values = source.obs[key].tolist()
    if not source.obs_names.is_unique or not all(isinstance(v, str) for v in values):
        raise ValueError(f"Expected unique cells and complete string labels in {original.name}")
    ordered = list(dict.fromkeys(values))
    unused = "__unused_encoding_test_level__"
    assert unused not in ordered
    paths = {"original": original}
    for kind, column in {
        "categorical": pd.Categorical(values, categories=[unused, *reversed(ordered)]),
        "string-array": np.asarray(values, dtype=object),
    }.items():
        path = work / f"{original.stem}-{kind}.h5ad"
        shutil.copyfile(original, path)
        # Preserve every other HDF5 object. Replace the target column only.
        with h5py.File(path, "r+") as handle:
            group = handle["obs"]
            del group[key]
            write_elem(group, key, column)
            assert group[key].attrs["encoding-type"] == kind
        back = ad.read_h5ad(path)
        assert back.obs_names.equals(source.obs_names) and back.obs[key].tolist() == values
        paths[kind] = path
    return source, paths


def measure(argv, cwd, env, log):
    start = time.monotonic()
    with log.open("w") as stream:
        with subprocess.Popen(argv, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
    return {"exit": proc.returncode, "wall_s": round(time.monotonic() - start, 3),
            "peak_rss_kib": usage.ru_maxrss, "log": log.name}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work_dir", type=Path, help="New output directory")
    parser.add_argument("--cache", type=Path, help="Optional checksum-verified download cache")
    args = parser.parse_args()
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=False)
    cache = args.cache.resolve() if args.cache else work / "downloads"
    cache.mkdir(parents=True, exist_ok=True)
    logs, raw = work / "logs", work / "scores"
    logs.mkdir()
    raw.mkdir()
    inputs = {n: acquire(cache, n, PREFIX + n, sha) for n, sha in INPUTS.items()}
    viash = acquire(cache, "viash", VIASH, VIASH_HASH)
    viash.chmod(0o755)
    original = checkout(work, "original", "https://github.com/openproblems-bio/task_label_projection.git", TASK)
    fixed = work / "fixed"
    git(original, "worktree", "add", "--quiet", "--detach", fixed, TASK)
    git(fixed, "apply", "--index", BUNDLE / "upstream.patch")
    assert git(fixed, "write-tree") == FIXED_TREE
    core = checkout(work, "core", "https://github.com/openproblems-bio/core.git", CORE)
    env = dict(os.environ, PATH=str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"],
               PYTHONPATH=str(core / "packages/python/openproblems/src"), PYTHONHASHSEED="0",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1")
    native = ["-c", ".engines := []", "--runner", "executable"]
    commands = []

    def run(tag, cmd, cwd, expect_failure=False):
        print(tag, flush=True)
        log = logs / (tag + ".log")
        details = measure(list(map(str, cmd)), cwd, env, log)
        details.update(name=tag, argv=[str(x).replace(str(work), "$WORK").replace(str(cache), "$CACHE") for x in cmd],
                       cwd=str(cwd.relative_to(work)))
        commands.append(details)
        dump(work / "commands.json", commands)
        if expect_failure:
            if details["exit"] == 0 or "AttributeError" not in log.read_text() or "categories" not in log.read_text():
                raise RuntimeError(f"Expected the original categorical lookup failure. See {log}")
        elif details["exit"] != 0:
            raise RuntimeError(f"Command failed. See {log}")

    binaries = {}
    for stage, repo in (("original", original), ("fixed", fixed)):
        git(repo, "submodule", "update", "--init", "--recursive")
        assert git(repo / "common", "rev-parse", "HEAD") == COMMON
        fixtures = repo / "resources_test/task_label_projection/cxg_immune_cell_atlas"
        fixtures.mkdir(parents=True)
        for name, path in inputs.items():
            shutil.copyfile(path, fixtures / name)
        for component in METRICS:
            config = f"src/metrics/{component}/config.vsh.yaml"
            dest = repo / "target" / component
            run(f"{stage}_build_{component}", [viash, "build", config, *native, "-o", dest], repo)
            binaries[stage, component] = dest / component
            if stage == "fixed":
                run(f"fixed_test_{component}", [viash, "test", config, *native], repo)

    solution, solutions = variants(work, inputs["solution.h5ad"], "label")
    prediction, predictions = variants(work, inputs["prediction.h5ad"], "label_pred")
    assert solution.obs_names.equals(prediction.obs_names)
    reference = confusion_scores(solution.obs["label"].tolist(), prediction.obs["label_pred"].tolist())
    expected = reference["scores"]
    provenance = {"dataset_id": solution.uns["dataset_id"], "normalization_id": solution.uns["normalization_id"],
                  "method_id": prediction.uns["method_id"]}
    published = ad.read_h5ad(inputs["score.h5ad"]).uns
    assert published["metric_ids"] == "accuracy"
    assert all(published[k] == v for k, v in provenance.items())
    assert math.isclose(published["metric_values"], expected["accuracy"], rel_tol=0, abs_tol=1e-12)
    reference.update(provenance=provenance, distributed_accuracy=float(published["metric_values"]))
    dump(work / "reference.json", reference)
    cases = [("original", "original"), *itertools.product(("categorical", "string-array"), repeat=2)]
    rows = []
    for stage, (sol, pred), component in itertools.product(("original", "fixed"), cases, METRICS):
        tag = f"{stage}_{sol}_{pred}_{component}"
        output = raw / (tag + ".h5ad")
        fail = stage == "original" and "string-array" in (sol, pred)
        run(tag, [binaries[stage, component], "--input_solution", solutions[sol], "--input_prediction",
                  predictions[pred], "--output", output], work, expect_failure=fail)
        scores = {}
        if fail:
            assert not output.exists()
        else:
            result = ad.read_h5ad(output).uns
            ids = np.atleast_1d(result["metric_ids"]).tolist()
            assert ids == METRICS[component] and all(result[k] == v for k, v in provenance.items())
            scores = dict(zip(ids, map(float, np.atleast_1d(result["metric_values"])), strict=True))
            assert all(math.isclose(v, expected[k], rel_tol=0, abs_tol=1e-12) for k, v in scores.items())
        rows.append({"stage": stage, "solution": sol, "prediction": pred, "component": component,
                     "exit": commands[-1]["exit"], "scores": scores})
        dump(work / "results.json", rows)
    print(f"Verified {len(rows)} paired component outcomes", flush=True)


if __name__ == "__main__":
    main()
