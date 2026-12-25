"""Run the predeclared leave-one-batch-out PCA sensitivity study on Linux."""

import argparse
import csv
import hashlib
import itertools
import json
import math
import os
import random
import shutil
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

import anndata as ad
import numpy as np
from scipy import sparse
from sklearn.decomposition import PCA
from threadpoolctl import threadpool_limits

TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
DATA_ROOT = "https://openproblems-data.s3.amazonaws.com/resources_test/common/"
VIASH_URL = "https://github.com/viash-io/viash/releases/download/0.9.7/viash"
VIASH_SHA = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
DATASETS = {
    "immune": {
        "resource": "cxg_immune_cell_atlas", "cache_name": "dataset.h5ad",
        "sha256": "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c",
        "batches": ("A29", "A31", "A35"),
    },
    "mouse-islet": {
        "resource": "cxg_mouse_pancreas_atlas", "cache_name": "mouse-pancreas.h5ad",
        "sha256": "a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e",
        "batches": tuple("mouse_pancreatic_islet_atlas_Hrovatin__Fltp_2y__" + x
                         for x in ("MUC13974", "MUC13975", "MUC13976")),
    },
}
ARMS = ("supplied", "all_cells", "training_cells")
METHODS = ("logistic_regression", "knn")


def dump(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True, allow_nan=False) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", *map(str, args)], cwd=repo, text=True).strip()


def checkout(work, name, repo, sha):
    path = work / name
    git(work, "clone", "--quiet", "--no-checkout", f"https://github.com/openproblems-bio/{repo}.git", path)
    git(path, "checkout", "--quiet", "--detach", sha)
    assert git(path, "rev-parse", "HEAD") == sha
    return path


def download(path, url, expected):
    if not path.exists():
        from tempfile import NamedTemporaryFile
        with NamedTemporaryFile(dir=path.parent, delete=False) as handle:
            part = Path(handle.name)
        try:
            subprocess.run(["curl", "-fsSL", "--retry", "4", "--max-time", "150", "-o", part, url], check=True)
            with part.open("rb") as handle:
                assert hashlib.file_digest(handle, "sha256").hexdigest() == expected
            part.replace(path)
        finally:
            part.unlink(missing_ok=True)
    with path.open("rb") as handle:
        assert hashlib.file_digest(handle, "sha256").hexdigest() == expected


def fit_and_project(expression, fit_mask):
    model = PCA(n_components=50, svd_solver="full", whiten=False).fit(expression[fit_mask])
    return model.mean_, model.transform(expression)


def count_scores(truth, predicted):
    rows = Counter(truth)
    cols = Counter(predicted)
    cells = Counter(zip(truth, predicted, strict=True))
    labels = rows.keys() | cols.keys()
    f1 = {k: 2 * cells[k, k] / (rows[k] + cols[k]) for k in labels}
    accuracy = sum(cells[k, k] for k in labels) / len(truth)
    return {"accuracy": accuracy, "f1_macro": math.fsum(f1.values()) / len(labels),
            "f1_micro": accuracy, "f1_weighted": math.fsum(rows[k] * f1[k] for k in labels) / len(truth)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Fresh work directory")
    parser.add_argument("--cache", type=Path, help="Optional cache for the two checksummed downloads")
    parser.add_argument("--dataset", choices=DATASETS, default="immune", help="Prepared resource to evaluate")
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=False)
    logs = work / "logs"
    logs.mkdir()
    cache = (args.cache or work / "downloads").resolve()
    cache.mkdir(parents=True, exist_ok=True)
    spec = DATASETS[args.dataset]
    batches = spec["batches"]
    dataset, viash = cache / spec["cache_name"], cache / "viash"
    download(dataset, DATA_ROOT + spec["resource"] + "/dataset.h5ad", spec["sha256"])
    download(viash, VIASH_URL, VIASH_SHA)
    viash.chmod(0o755)
    task = checkout(work, "task", "task_label_projection", TASK)
    core = checkout(work, "core", "core", CORE)
    git(task, "submodule", "update", "--init", "--recursive")
    assert git(task / "common", "rev-parse", "HEAD") == COMMON
    env = dict(os.environ, PATH=str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"],
               PYTHONPATH=str(core / "packages/python/openproblems/src"), OPENBLAS_NUM_THREADS="1",
               OMP_NUM_THREADS="1", MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1", PYTHONHASHSEED="0")
    commands = []

    def run(name, cmd):
        print(name, flush=True)
        log = logs / (name + ".log")
        start = time.monotonic()
        with log.open("w") as handle, subprocess.Popen(
            list(map(str, cmd)), env=env, cwd=task, stdout=handle, stderr=subprocess.STDOUT
        ) as proc:
            _, status, used = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        rec = {"name": name, "wall_seconds": round(time.monotonic() - start, 3), "peak_rss_kib": used.ru_maxrss,
               "exit": proc.returncode, "argv": [str(s).replace(str(work), "$WORK").replace(str(cache), "$CACHE") for s in cmd],
               "convergence_warning": "ConvergenceWarning" in log.read_text()}
        commands.append(rec)
        dump(work / "commands.json", commands)
        if proc.returncode:
            raise RuntimeError(f"{name} failed. See {log}")
        return rec

    resources = task / "resources_test/common" / spec["resource"]
    resources.mkdir(parents=True)
    shutil.copyfile(dataset, resources / "dataset.h5ad")
    components = {"process_dataset": "data_processors", "accuracy": "metrics", "f1": "metrics",
                  **{method: "methods" for method in METHODS}}
    binaries = {}
    for component, namespace in components.items():
        dest = task / "target" / component
        run("build_" + component, [viash, "build", f"src/{namespace}/{component}/config.vsh.yaml",
                                  "-c", ".engines := []", "--runner", "executable", "-o", dest])
        binaries[component] = dest / component

    data = ad.read_h5ad(dataset)
    assert data.uns["dataset_id"] == spec["resource"] + "_subsample"
    assert data.uns["normalization_id"] == "log_cp10k"
    assert data.shape == (600, 1500) and data.obsm["X_pca"].shape == (600, 50)
    assert data.obs_names.is_unique and data.var_names.is_unique
    categories = list(data.obs["batch"].cat.categories)
    assert set(categories) == set(batches)
    normalized = data.layers["normalized"]
    x = np.asarray(normalized.toarray() if sparse.issparse(normalized) else normalized, dtype=np.float64)
    assert np.isfinite(x).all()
    _, global_coords = fit_and_project(x, np.ones(data.n_obs, dtype=bool))
    checks, runs = {}, {}
    for batch in batches:
        split = work / batch
        split.mkdir()
        seed = next(s for s in itertools.count(1) if random.Random(s).sample(categories, 1) == [batch])
        run("split_" + batch, [binaries["process_dataset"], "--input", dataset, "--seed", seed,
            "--obs_batch", "batch", "--obs_label", "cell_type", "--num_test_batches", "1",
            "--output_train", split / "train.h5ad", "--output_test", split / "test.h5ad",
            "--output_solution", split / "solution.h5ad"])
        train = ad.read_h5ad(split / "train.h5ad")
        test = ad.read_h5ad(split / "test.h5ad")
        ref = data.obs["batch"].to_numpy() != batch
        assert train.obs_names.equals(data.obs_names[ref]) and test.obs_names.equals(data.obs_names[~ref])
        assert train.var_names.equals(data.var_names) and test.var_names.equals(data.var_names)
        assert set(test.obs.columns) == {"batch"} and set(train.obs.columns) == {"label", "batch"}
        assert np.array_equal(train.obsm["X_pca"], data.obsm["X_pca"][ref])
        assert np.array_equal(test.obsm["X_pca"], data.obsm["X_pca"][~ref])
        center, inductive = fit_and_project(x, ref)
        perturbed = x.copy()
        changed_feature = int(np.argmax(x[ref].var(axis=0)))
        perturbed[~ref, changed_feature] += 10
        check_center, check_coords = fit_and_project(perturbed, ref)
        assert np.array_equal(center, check_center) and np.array_equal(inductive[ref], check_coords[ref])
        assert not np.array_equal(perturbed.mean(axis=0), x.mean(axis=0))
        query_change = float(np.max(np.abs(check_coords[~ref] - inductive[~ref])))
        assert query_change > 1e-6
        checks[batch] = {"seed": seed, "train": train.n_obs, "query": test.n_obs, "pca_counterfactual_passed": True,
                         "perturbed_feature": str(data.var_names[changed_feature]), "max_query_pc_change": query_change}
        for arm in ARMS:
            arm_dir = split / arm
            arm_dir.mkdir()
            if arm == "supplied":
                train_file, test_file = split / "train.h5ad", split / "test.h5ad"
            else:
                coords = global_coords if arm == "all_cells" else inductive
                train.obsm["X_pca"], test.obsm["X_pca"] = coords[ref], coords[~ref]
                train_file, test_file = arm_dir / "train.h5ad", arm_dir / "test.h5ad"
                train.write_h5ad(train_file)
                test.write_h5ad(test_file)
            for method in METHODS:
                runs[batch, arm, method] = run(f"predict_{batch}_{arm}_{method}",
                    [binaries[method], "--input_train", train_file, "--input_test", test_file,
                     "--output", arm_dir / (method + ".h5ad")])

    # Ground-truth access for reporting and scoring starts after all 18 predictions.
    records, paired, cell_rows = [], [], []
    total_ids = set()
    for batch in batches:
        split = work / batch
        solution = ad.read_h5ad(split / "solution.h5ad")
        ref = data.obs["batch"].to_numpy() != batch
        assert solution.obs_names.equals(data.obs_names[~ref])
        truth = solution.obs["label"].tolist()
        assert truth == data.obs.loc[solution.obs_names, "cell_type"].tolist()
        assert total_ids.isdisjoint(solution.obs_names)
        total_ids.update(solution.obs_names)
        train_labels = ad.read_h5ad(split / "train.h5ad").obs["label"].tolist()
        assert train_labels == data.obs.loc[data.obs_names[ref], "cell_type"].tolist()
        train_counts, test_counts = Counter(train_labels), Counter(truth)
        checks[batch].update(train_support=dict(train_counts), query_support=dict(test_counts),
                             unseen_query={k: n for k, n in test_counts.items() if k not in train_counts})
        guesses, scores = {}, {}
        for arm, method in itertools.product(ARMS, METHODS):
            folder = split / arm
            pred_file = folder / (method + ".h5ad")
            pred = ad.read_h5ad(pred_file)
            assert pred.obs_names.equals(solution.obs_names) and pred.uns["method_id"] == method
            guesses[arm, method] = pred.obs["label_pred"].tolist()
            expected = count_scores(truth, guesses[arm, method])
            result = {}
            for metric in ("accuracy", "f1"):
                output = folder / f"{method}_{metric}.h5ad"
                run(f"score_{batch}_{arm}_{method}_{metric}", [binaries[metric], "--input_solution",
                    split / "solution.h5ad", "--input_prediction", pred_file, "--output", output])
                obs = ad.read_h5ad(output).uns
                assert all(obs[k] == pred.uns[k] for k in ("method_id", "dataset_id", "normalization_id"))
                result.update(zip(np.atleast_1d(obs["metric_ids"]).tolist(),
                                  map(float, np.atleast_1d(obs["metric_values"])), strict=True))
            assert result.keys() == expected.keys()
            assert all(math.isclose(v, expected[k], rel_tol=0, abs_tol=1e-12) for k, v in result.items())
            scores[arm, method] = result
            measurement = runs[batch, arm, method]
            records.append({"batch": batch, "arm": arm, "method": method, **result,
                            **{k: measurement[k] for k in ("wall_seconds", "peak_rss_kib", "convergence_warning")}})
        for method in METHODS:
            left, right = ("training_cells", method), ("all_cells", method)
            paired.append({"batch": batch, "method": method, "query": len(truth),
                           "changed_predictions": sum(a != b for a, b in zip(guesses[left], guesses[right], strict=True)),
                           **{k: scores[left][k] - scores[right][k] for k in ("accuracy", "f1_macro")}})
        for i, cell in enumerate(solution.obs_names):
            cell_rows.append({"batch": batch, "cell_id": cell, "truth": truth[i],
                              **{f"{arm}_{m}": guesses[arm, m][i] for arm, m in guesses}})
    assert total_ids == set(data.obs_names)
    means = {m: {k: math.fsum(row[k] for row in paired if row["method"] == m) / len(batches)
                 for k in ("accuracy", "f1_macro")} for m in METHODS}
    dump(work / "folds.json", checks)
    dump(work / "results.json", {"arms": records, "paired_differences": paired, "unweighted_means": means})
    with (work / "predictions.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(cell_rows[0]))
        writer.writeheader()
        writer.writerows(cell_rows)
    print("Verified 18 predictions, 72 official score values and 600 distinct query cells.", flush=True)


if __name__ == "__main__":
    with threadpool_limits(limits=1):
        main()
