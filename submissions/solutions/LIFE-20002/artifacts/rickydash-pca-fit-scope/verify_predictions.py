"""Reconstruct the registered classifiers and verify one study's published evidence."""

import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import os
import tarfile
import warnings
from collections import Counter
from fractions import Fraction
from pathlib import Path

import h5py
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import LogisticRegression
from sklearn.neighbors import KNeighborsClassifier
from threadpoolctl import threadpool_limits

STUDIES = {
    "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c": "cxg_immune_cell_atlas_subsample",
    "a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e": "cxg_mouse_pancreas_atlas_subsample",
}
METHODS = {"logistic_regression": LogisticRegression, "knn": KNeighborsClassifier}
METRICS = {"accuracy": ["accuracy"], "f1": ["f1_macro", "f1_micro", "f1_weighted"]}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def close(a, b):
    return math.isclose(a, b, abs_tol=1e-12, rel_tol=0)


def labels(column, rows=slice(None)):
    if isinstance(column, h5py.Group):
        codes = column["codes"][rows]
        check(np.all(codes >= 0), "Missing category code")
        return column["categories"].asstr()[:][codes]
    return column.asstr()[rows]


def gram_projection(x, fit_rows):
    reference = x[fit_rows]
    center = reference.mean(axis=0)
    centered = reference - center
    gram = centered @ centered.T
    values, vectors = eigh(gram, subset_by_index=(len(reference) - 51, len(reference) - 1))
    check(values[1] > values[0] > 0, "The reference does not have a distinct 50-dimensional subspace")
    loadings = (centered.T @ vectors[:, 1:][:, ::-1]) / np.sqrt(values[1:][::-1])
    return (x - center) @ loadings


def reconstruct(source):
    obs = source["obs"]
    ids = obs[obs.attrs["_index"]].asstr()[:]
    batches = labels(obs["batch"])
    matrix = source["layers/normalized"]
    x = csr_matrix((matrix["data"][:], matrix["indices"][:], matrix["indptr"][:]),
                   shape=matrix.attrs["shape"]).toarray().astype(np.float64)
    supplied = source["obsm/X_pca"][:]
    check(x.shape == (600, 1500) and supplied.shape == (600, 50), "Unexpected fixture dimensions")
    check(len(set(ids)) == len(ids) and len(set(batches)) == 3, "Unexpected cells or batches")
    global_pcs = gram_projection(x, np.arange(len(ids)))
    predictions, convergence = {}, {}
    for batch in sorted(set(batches)):
        query = batches == batch
        ref = np.flatnonzero(~query)
        y_train = labels(obs["cell_type"], ref)
        arms = {"supplied": supplied, "all_cells": global_pcs, "training_cells": gram_projection(x, ref)}
        for arm, pcs in arms.items():
            for method, make_classifier in METHODS.items():
                key = (batch, arm, method)
                with warnings.catch_warnings(record=True) as caught:
                    warnings.simplefilter("always", ConvergenceWarning)
                    classifier = make_classifier().fit(pcs[ref], y_train)
                    predictions[key] = classifier.predict(pcs[query])
                convergence[key] = any(issubclass(w.category, ConvergenceWarning) for w in caught)
    return ids, batches, predictions, convergence


def count_scores(truth, prediction):
    actual, predicted = Counter(truth), Counter(prediction)
    hits = Counter(a for a, p in zip(truth, prediction, strict=True) if a == p)
    per_class = {k: Fraction(2 * hits[k], actual[k] + predicted[k]) for k in actual.keys() | predicted.keys()}
    accuracy = Fraction(sum(hits.values()), len(truth))
    return {"accuracy": float(accuracy), "f1_micro": float(accuracy),
            "f1_macro": float(sum(per_class.values()) / len(per_class)),
            "f1_weighted": float(sum(actual[k] * f for k, f in per_class.items()) / len(truth))}


def archived_h5ad(archive, path):
    with archive.extractfile(path) as member:
        return h5py.File(io.BytesIO(member.read()), "r")


def verify(input_path, evidence):
    with input_path.open("rb") as stream:
        dataset = STUDIES.get(hashlib.file_digest(stream, "sha256").hexdigest())
    check(dataset is not None, "Input SHA-256 does not match either registered dataset")
    with h5py.File(input_path, "r") as source:
        check(source["uns/dataset_id"].asstr()[()] == dataset, "Dataset ID mismatch")
        norm = source["uns/normalization_id"].asstr()[()]
        ids, batches, predictions, warnings_by_run = reconstruct(source)
        # Inference is complete for every arm before scoring uses held-out truth.
        truth = labels(source["obs/cell_type"])

    with gzip.open(evidence / "predictions.csv.gz", "rt", newline="") as stream:
        rows = list(csv.DictReader(stream))
    by_id = {row["cell_id"]: row for row in rows}
    check(len(rows) == len(ids) and set(by_id) == set(ids), "Prediction CSV has missing or duplicate cell IDs")
    for cell, batch, label in zip(ids, batches, truth, strict=True):
        check((by_id[cell]["batch"], by_id[cell]["truth"]) == (batch, label), f"Incorrect batch or truth for {cell}")

    report = json.loads((evidence / "results.json").read_text())
    arms = {(r["batch"], r["arm"], r["method"]): r for r in report["arms"]}
    check(len(arms) == len(report["arms"]) and arms.keys() == predictions.keys(), "Unexpected summary runs")
    with tarfile.open(evidence / "raw-evidence.tar.gz", "r:gz") as archive:
        members = [m.name for m in archive if m.isfile() and m.name.endswith(".h5ad")]
        expected_paths = {f"{b}/{a}/{m}{suffix}.h5ad" for b, a, m in predictions
                          for suffix in ("", "_accuracy", "_f1")}
        check(len(members) == len(expected_paths) and set(members) == expected_paths, "Unexpected raw H5AD inventory")
        for key, predicted in predictions.items():
            batch, arm, method = key
            ordered_ids = ids[batches == batch]
            base = f"{batch}/{arm}/{method}"
            check(np.array_equal(predicted, [by_id[i][f"{arm}_{method}"] for i in ordered_ids]),
                  f"{base}: CSV predictions differ from reconstruction")
            provenance = {"dataset_id": dataset, "normalization_id": norm, "method_id": method}
            with archived_h5ad(archive, base + ".h5ad") as raw:
                obs = raw["obs"]
                check(np.array_equal(obs[obs.attrs["_index"]].asstr()[:], ordered_ids) and
                      np.array_equal(labels(obs["label_pred"]), predicted), f"{base}: raw cell IDs or predictions differ")
                check(all(raw["uns"][k].asstr()[()] == v for k, v in provenance.items()), f"{base}: prediction metadata")
            expected = count_scores(truth[batches == batch], predicted)
            check(arms[key]["convergence_warning"] == warnings_by_run[key], f"{base}: convergence status differs")
            for component, metric_ids in METRICS.items():
                with archived_h5ad(archive, f"{base}_{component}.h5ad") as raw:
                    uns = raw["uns"]
                    check(all(uns[k].asstr()[()] == v for k, v in provenance.items()), f"{base}: score metadata")
                    check(np.atleast_1d(uns["metric_ids"].asstr()[()]).tolist() == metric_ids, f"{base}: wrong metrics")
                    values = np.atleast_1d(uns["metric_values"][()])
                    for name, value in zip(metric_ids, values, strict=True):
                        for observed in (value, arms[key][name]):
                            check(close(observed, expected[name]), f"{base}: {name} differs from confusion counts")
    pairs = {(r["batch"], r["method"]): r for r in report["paired_differences"]}
    expected_pairs = {(b, m) for b in set(batches) for m in METHODS}
    check(len(pairs) == len(report["paired_differences"]) and pairs.keys() == expected_pairs, "Unexpected contrasts")
    for (batch, method), row in pairs.items():
        train, all_cells = (batch, "training_cells", method), (batch, "all_cells", method)
        check(row["query"] == len(predictions[train]) and
              row["changed_predictions"] == int(np.sum(predictions[train] != predictions[all_cells])),
              f"{batch}/{method}: wrong number of query cells or changed labels")
        for name in ("accuracy", "f1_macro"):
            check(close(row[name], arms[train][name] - arms[all_cells][name]), f"{batch}/{method}: {name} contrast")
    check(report["unweighted_means"].keys() == METHODS.keys(), "Unexpected methods in equal-batch means")
    for method, means in report["unweighted_means"].items():
        for name in ("accuracy", "f1_macro"):
            delta = math.fsum(pairs[b, method][name] for b in set(batches)) / len(set(batches))
            check(close(means[name], delta), f"{method}: wrong mean {name} change")
    print(f"{dataset}: verified 600 distinct cells, 3,600 predictions, 72 scores and "
          f"{sum(warnings_by_run.values())} convergence warnings, including all paired summaries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_h5ad", type=Path)
    parser.add_argument("evidence_directory", type=Path)
    args = parser.parse_args()
    os.environ.setdefault("LOKY_MAX_CPU_COUNT", "1")
    with threadpool_limits(limits=1):
        verify(args.input_h5ad, args.evidence_directory)
