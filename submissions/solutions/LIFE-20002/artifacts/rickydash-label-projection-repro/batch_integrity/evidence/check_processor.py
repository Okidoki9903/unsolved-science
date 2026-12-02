"""Independent native-executable review probes; no classifier experiment."""
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess

import anndata as ad
import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "probes"
RESULTS.mkdir(exist_ok=False)
ENV = os.environ.copy()
ENV["PATH"] = str(ROOT.parent / "batch-env/bin") + os.pathsep + ENV["PATH"]
ENV["PYTHONPATH"] = str(ROOT.parent / "core/packages/python/openproblems/src")
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    ENV[key] = "1"
EXES = {
    "original": ROOT.parent / "batch-runtime/original-exe/process_dataset",
    "candidate": ROOT / "candidate-exe/process_dataset",
}
records = []


def dataset(values, categories=None):
    n = len(values)
    batch = values if categories is None else pd.Categorical(values, categories=categories, ordered=True)
    x = np.arange(n * 2).reshape(n, 2)
    return ad.AnnData(
        obs=pd.DataFrame({"batch": batch, "cell_type": pd.Categorical(["X", "Y"] * (n // 2))},
                         index=[f"c{i}" for i in range(n)]),
        var=pd.DataFrame({"feature_id": ["g1", "g2"], "feature_name": ["G1", "G2"],
                          "hvg": [True, False], "hvg_score": [1.0, 0.0]}, index=["g1", "g2"]),
        layers={"counts": x.astype(np.int32), "normalized": x.astype(float)},
        obsm={"X_pca": x.astype(float)},
        uns={"dataset_id": "independent_batch_probe", "dataset_name": "Synthetic review",
             "dataset_url": "https://github.com/openproblems-bio/task_label_projection",
             "dataset_reference": "Synthetic software fixture", "dataset_summary": "Independent test",
             "dataset_description": "No biological inference", "dataset_organism": "synthetic",
             "normalization_id": "synthetic"})


def run(tag, version, data, k, seed, success, expected=None):
    directory = RESULTS / tag
    directory.mkdir()
    data.write_h5ad(directory / "input.h5ad", convert_strings_to_categoricals=False)
    files = {name: directory / (name + ".h5ad") for name in ("train", "test", "solution")}
    cmd = [str(EXES[version]), "--input", str(directory / "input.h5ad"),
           "--seed", str(seed), "--num_test_batches", str(k)]
    for name, path in files.items():
        cmd += ["--output_" + name, str(path)]
    completed = subprocess.run(cmd, env=ENV, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (directory / "log.txt").write_text(completed.stdout)
    record = {"tag": tag, "version": version, "k": k, "seed": seed,
              "exit_code": completed.returncode, "argv": cmd}
    assert (completed.returncode == 0) == success, completed.stdout
    if success:
        out = {name: ad.read_h5ad(path) for name, path in files.items()}
        record["counts"] = {name: int(obj.n_obs) for name, obj in out.items()}
        record["test_ids"] = out["test"].obs_names.tolist()
        record["selected_batches"] = sorted(set(out["test"].obs["batch"].dropna().tolist()))
        assert out["test"].obs_names.equals(out["solution"].obs_names)
        assert set(out["train"].obs_names).isdisjoint(out["test"].obs_names)
        assert set(out["train"].obs_names) | set(out["test"].obs_names) == set(data.obs_names)
        assert "label" not in out["test"].obs and "cell_type" not in out["test"].obs
        for part in out.values():
            rows = data.obs_names.get_indexer(part.obs_names)
            assert np.array_equal(part.obsm["X_pca"], data.obsm["X_pca"][rows])
            assert np.array_equal(part.layers["counts"], data.layers["counts"][rows])
            assert np.array_equal(part.layers["normalized"], data.layers["normalized"][rows])
            assert part.var.equals(data.var)
        if expected is not None:
            assert record["selected_batches"] == sorted(expected)
            assert out["test"].obs_names.tolist() == data.obs_names[data.obs.batch.isin(expected)].tolist()
    else:
        assert not any(path.exists() for path in files.values())
        record["last_error"] = completed.stdout.splitlines()[-1]
    records.append(record)
    (RESULTS / "results.json").write_text(json.dumps(records, indent=2) + "\n")
    return record


categories = ["batch10", "batch2", "batch1"]
values = ["batch1", "batch2", "batch10", "batch1", "batch2", "batch10"]
canonical = dataset(values, categories)
padded = dataset(values, ["ghost0", "batch10", "ghost1", "batch2", "batch1", "ghost2"])
for seed, k in ((123, 1), (5, 2)):
    expected = random.Random(seed).sample(categories, k)
    old = run(f"original-valid-{seed}-{k}", "original", canonical, k, seed, True, expected)
    new = run(f"candidate-valid-{seed}-{k}", "candidate", canonical, k, seed, True, expected)
    pad = run(f"candidate-padded-{seed}-{k}", "candidate", padded, k, seed, True, expected)
    assert old["test_ids"] == new["test_ids"] == pad["test_ids"]

for k in (0, 3):
    old = run(f"original-invalid-{k}", "original", canonical, k, 123, True)
    assert min(old["counts"]["train"], old["counts"]["test"]) == 0
    run(f"candidate-invalid-{k}", "candidate", canonical, k, 123, False)

missing_values = list(values)
missing_values[0] = None
missing = dataset(missing_values, categories)
run("original-missing", "original", missing, 1, 123, True)
run("candidate-missing", "candidate", missing, 1, 123, False)

plain = dataset(values)
run("original-plain", "original", plain, 1, 5, False)
run("candidate-plain-lexical", "candidate", plain, 1, 5, True, ["batch2"])
print(json.dumps({"passed": True, "native_invocations": len(records)}, indent=2))
