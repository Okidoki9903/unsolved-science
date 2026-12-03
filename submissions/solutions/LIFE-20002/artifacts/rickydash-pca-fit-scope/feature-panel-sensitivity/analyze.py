"""Run the preregistered PCA feature-panel sensitivity on two frozen resources."""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import os
import platform
import warnings
from collections import Counter
from fractions import Fraction
from pathlib import Path

import h5py
import numpy as np
import scipy
import sklearn
import threadpoolctl
from scipy.linalg import eigh
from scipy.sparse import csr_matrix
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import LogisticRegression
from sklearn.neighbors import KNeighborsClassifier
from threadpoolctl import threadpool_limits


os.environ.setdefault("LOKY_MAX_CPU_COUNT", "1")


STUDIES = {
    "human_immune": {
        "sha256": "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c",
        "dataset_id": "cxg_immune_cell_atlas_subsample",
        "evidence": "..",
    },
    "mouse_pancreatic_islet": {
        "sha256": "a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e",
        "dataset_id": "cxg_mouse_pancreas_atlas_subsample",
        "evidence": "../replication",
    },
}
PANELS = ("all_prepared", "frozen_hvg")
ARMS = ("all_cells", "training_cells")
METHODS = {
    "logistic_regression": LogisticRegression,
    "knn": KNeighborsClassifier,
}
METRICS = ("accuracy", "official_f1_macro", "fixed_f1_macro")


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def labels(column: h5py.Dataset | h5py.Group, rows=slice(None)) -> np.ndarray:
    if isinstance(column, h5py.Group):
        codes = column["codes"][rows]
        check(np.all(codes >= 0), "Missing categorical value")
        return column["categories"].asstr()[:][codes]
    return column.asstr()[rows]


def read_matrix(group: h5py.Group) -> np.ndarray:
    shape = tuple(int(value) for value in group.attrs["shape"])
    return csr_matrix(
        (group["data"][:], group["indices"][:], group["indptr"][:]), shape=shape
    ).toarray().astype(np.float64)


def validate_source(study: str, path: Path) -> None:
    check(path.is_file(), f"{study}: source is missing")
    check(sha256(path) == STUDIES[study]["sha256"], f"{study}: source SHA-256 mismatch")


def validate_structure(ids: np.ndarray, x: np.ndarray, hvg: np.ndarray) -> None:
    check(x.shape == (600, 1500), "Unexpected expression dimensions")
    check(len(ids) == 600 and len(set(ids)) == 600, "Missing or duplicate cell ID")
    check(hvg.shape == (1500,) and hvg.dtype == np.bool_, "Unexpected HVG mask")
    check(int(hvg.sum()) == 1000, "Changed HVG count")
    check(np.isfinite(x).all(), "Expression contains a nonfinite value")


def gram_projection(x: np.ndarray, fit_rows: np.ndarray) -> tuple[np.ndarray, dict]:
    reference = x[fit_rows]
    center = reference.mean(axis=0)
    centered = reference - center
    gram = centered @ centered.T
    values, vectors = eigh(gram)
    values, vectors = values[-51:], vectors[:, -51:]
    check(values[0] > 0 and values[1] > values[0],
          "The 50th component is not separated from the excluded component")
    boundary = {
        "excluded_eigenvalue": float(values[0]),
        "smallest_included_eigenvalue": float(values[1]),
        "absolute_gap": float(values[1] - values[0]),
        "relative_gap": float((values[1] - values[0]) / values[1]),
    }
    included = values[1:][::-1]
    loadings = (centered.T @ vectors[:, 1:][:, ::-1]) / np.sqrt(included)
    return (x - center) @ loadings, boundary


def load_frozen_predictions(path: Path) -> dict[tuple[str, str, str], str]:
    check(path.is_file(), f"Frozen predictions are missing: {path}")
    with gzip.open(path, "rt", newline="") as stream:
        rows = list(csv.DictReader(stream))
    check(len(rows) == 600, f"{path}: expected 600 frozen rows")
    result = {}
    for row in rows:
        cell = row["cell_id"]
        for arm in ARMS:
            for method in METHODS:
                result[cell, arm, method] = row[f"{arm}_{method}"]
    validate_complete_frozen(result, {row["cell_id"] for row in rows})
    return result


def validate_complete_frozen(
    frozen: dict[tuple[str, str, str], str], cells: set[str]
) -> None:
    expected = {(cell, arm, method) for cell in cells for arm in ARMS for method in METHODS}
    check(frozen.keys() == expected, "Frozen all-feature prediction set is incomplete")


def validate_frozen_prediction(observed: str, frozen: str, context: str) -> None:
    check(observed == frozen, f"Published all-feature prediction differs: {context}")


def predict_study(study: str, source_path: Path, evidence: Path) -> tuple[dict, list[dict]]:
    validate_source(study, source_path)
    with h5py.File(source_path, "r") as source:
        check(source["uns/dataset_id"].asstr()[()] == STUDIES[study]["dataset_id"],
              f"{study}: dataset ID mismatch")
        obs = source["obs"]
        ids = obs[obs.attrs["_index"]].asstr()[:]
        batches = labels(obs["batch"])
        x = read_matrix(source["layers/normalized"])
        hvg = source["var/hvg"][:].astype(bool)
    validate_structure(ids, x, hvg)
    unique_batches = sorted(set(batches))
    check(len(unique_batches) == 3, f"{study}: expected three observed batches")
    frozen = load_frozen_predictions(evidence / "predictions.csv.gz")
    predictions = {}
    boundaries = []
    convergence = {}
    for panel in PANELS:
        selected = np.ones(x.shape[1], dtype=bool) if panel == "all_prepared" else hvg
        panel_x = x[:, selected]
        global_coords, global_boundary = gram_projection(panel_x, np.arange(len(ids)))
        boundaries.append({"panel": panel, "batch": None, "arm": "all_cells", **global_boundary})
        for batch in unique_batches:
            query = batches == batch
            reference = np.flatnonzero(~query)
            training_coords, training_boundary = gram_projection(panel_x, reference)
            boundaries.append({"panel": panel, "batch": batch, "arm": "training_cells",
                               **training_boundary})
            # Read only reference labels here. Held-out truth is first opened by
            # score_study after every prediction file has been finalized.
            with h5py.File(source_path, "r") as source:
                y_train = labels(source["obs/cell_type"], reference)
            for arm, coords in (("all_cells", global_coords), ("training_cells", training_coords)):
                for method, make_classifier in METHODS.items():
                    key = (batch, panel, arm, method)
                    with warnings.catch_warnings(record=True) as caught:
                        warnings.simplefilter("always", ConvergenceWarning)
                        classifier = make_classifier().fit(coords[reference], y_train)
                        predictions[key] = classifier.predict(coords[query])
                    convergence[key] = any(
                        issubclass(item.category, ConvergenceWarning) for item in caught
                    )
                    if panel == "all_prepared":
                        for cell, value in zip(ids[query], predictions[key], strict=True):
                            validate_frozen_prediction(
                                str(value), frozen[str(cell), arm, method],
                                f"{study}/{batch}/{arm}/{method}/{cell}",
                            )
    rows = []
    for batch in unique_batches:
        query = batches == batch
        for position, cell in enumerate(ids[query]):
            row = {"dataset": study, "batch": batch, "cell_id": str(cell)}
            for panel in PANELS:
                for arm in ARMS:
                    for method in METHODS:
                        row[f"{panel}_{arm}_{method}"] = str(
                            predictions[batch, panel, arm, method][position]
                        )
            rows.append(row)
    return {
        "ids": ids,
        "batches": batches,
        "predictions": predictions,
        "convergence": convergence,
        "boundaries": boundaries,
    }, rows


def f1_for_universe(truth: np.ndarray, prediction: np.ndarray, universe: set[str]) -> Fraction:
    actual = Counter(map(str, truth))
    predicted = Counter(map(str, prediction))
    hits = Counter(str(a) for a, p in zip(truth, prediction, strict=True) if a == p)
    values = []
    for label in universe:
        denominator = actual[label] + predicted[label]
        values.append(Fraction(2 * hits[label], denominator) if denominator else Fraction(0))
    return sum(values, Fraction(0)) / len(values)


def score_study(study: str, source_path: Path, predicted: dict) -> tuple[dict, list[dict]]:
    with h5py.File(source_path, "r") as source:
        truth_all = labels(source["obs/cell_type"])
    batches = predicted["batches"]
    folds = []
    for batch in sorted(set(batches)):
        query = batches == batch
        truth = truth_all[query]
        for panel in PANELS:
            for method in METHODS:
                guesses = {
                    arm: predicted["predictions"][batch, panel, arm, method]
                    for arm in ARMS
                }
                fixed_universe = set(map(str, truth)) | set(map(str, guesses["all_cells"])) | set(
                    map(str, guesses["training_cells"])
                )
                arm_scores = {}
                for arm, values in guesses.items():
                    hits = sum(a == b for a, b in zip(truth, values, strict=True))
                    official_universe = set(map(str, truth)) | set(map(str, values))
                    arm_scores[arm] = {
                        "accuracy": float(Fraction(hits, len(truth))),
                        "official_f1_macro": float(f1_for_universe(truth, values, official_universe)),
                        "fixed_f1_macro": float(f1_for_universe(truth, values, fixed_universe)),
                        "official_class_count": len(official_universe),
                        "fixed_class_count": len(fixed_universe),
                        "convergence_warning": predicted["convergence"][batch, panel, arm, method],
                    }
                folds.append({
                    "dataset": study,
                    "batch": batch,
                    "panel": panel,
                    "method": method,
                    "query_cells": int(query.sum()),
                    "changed_predictions": int(np.sum(
                        guesses["training_cells"] != guesses["all_cells"]
                    )),
                    "arms": arm_scores,
                    "training_minus_all": {
                        metric: arm_scores["training_cells"][metric] - arm_scores["all_cells"][metric]
                        for metric in METRICS
                    },
                })
    means = {}
    interactions = {}
    direction = {}
    for method in METHODS:
        means[method] = {}
        for panel in PANELS:
            selected = [row for row in folds if row["method"] == method and row["panel"] == panel]
            check(len(selected) == 3, f"{study}/{method}/{panel}: missing fold")
            means[method][panel] = {
                metric: math.fsum(row["training_minus_all"][metric] for row in selected) / 3
                for metric in METRICS
            }
            means[method][panel]["changed_predictions"] = sum(
                row["changed_predictions"] for row in selected
            )
        interactions[method] = {
            metric: means[method]["frozen_hvg"][metric] - means[method]["all_prepared"][metric]
            for metric in METRICS
        }
        direction[method] = {
            metric: int(np.sign(means[method]["frozen_hvg"][metric])) ==
            int(np.sign(means[method]["all_prepared"][metric]))
            for metric in ("accuracy", "fixed_f1_macro")
        }
    return {"folds": folds, "equal_batch_means": means,
            "hvg_minus_all_feature_interactions": interactions,
            "mean_direction_retained": direction}, folds


def prediction_bytes(rows: list[dict]) -> bytes:
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return gzip.compress(stream.getvalue().encode("utf-8"), mtime=0)


def summary_bytes(results: dict) -> bytes:
    rows = []
    for study, report in results["datasets"].items():
        for method, panels in report["equal_batch_means"].items():
            for panel, values in panels.items():
                rows.append({"dataset": study, "method": method, "panel": panel, **values,
                             **{f"direction_retained_{metric}":
                                report["mean_direction_retained"][method].get(metric, "")
                                for metric in ("accuracy", "fixed_f1_macro")}})
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue().encode("utf-8")


def render_results(results: dict) -> bytes:
    return (json.dumps(results, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")


def write_or_verify(path: Path, expected: bytes, verify: bool) -> None:
    if verify:
        check(path.is_file() and path.read_bytes() == expected,
              f"Forged or stale existing output: {path.name}")
    else:
        path.write_bytes(expected)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--human-input", type=Path, required=True)
    parser.add_argument("--mouse-input", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--verify-existing", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    sources = {"human_immune": args.human_input,
               "mouse_pancreatic_islet": args.mouse_input}
    base = Path(__file__).resolve().parent
    results = {
        "predeclaration_commit": "7636ca1b2306c5c32478172b05ccbae7ba96a8c3",
        "task_commit": "f37b6048a071ee81280b05e4b5c582903fa6287b",
        "inputs": {study: {"sha256": spec["sha256"], "dataset_id": spec["dataset_id"]}
                   for study, spec in STUDIES.items()},
        "software": {"python": platform.python_version(), "numpy": np.__version__,
                     "scipy": scipy.__version__, "scikit_learn": sklearn.__version__,
                     "h5py": h5py.__version__, "threadpoolctl": threadpoolctl.__version__,
                     "blas_threads": 1},
        "datasets": {},
    }
    predicted_by_study = {}
    prediction_rows = []
    # Finish every classifier prediction and validate the published all-feature
    # anchor before any held-out truth is used for scoring.
    for study, source in sources.items():
        evidence = (base / STUDIES[study]["evidence"]).resolve()
        predicted_by_study[study], rows = predict_study(study, source, evidence)
        prediction_rows.extend(rows)
    prediction_payload = prediction_bytes(prediction_rows)
    write_or_verify(args.output / "predictions.csv.gz", prediction_payload, args.verify_existing)
    for study, source in sources.items():
        report, _ = score_study(study, source, predicted_by_study[study])
        report["pca_component_boundaries"] = predicted_by_study[study]["boundaries"]
        results["datasets"][study] = report
    write_or_verify(args.output / "results.json", render_results(results), args.verify_existing)
    write_or_verify(args.output / "summary.csv", summary_bytes(results), args.verify_existing)
    action = "Verified" if args.verify_existing else "Wrote"
    print(f"{action} 9,600 predictions for 1,200 cells and 48 matched PCA/classifier arms")
    print("All 4,800 all-feature predictions match the frozen published evidence")


if __name__ == "__main__":
    with threadpool_limits(limits=1, user_api="blas"):
        main()
