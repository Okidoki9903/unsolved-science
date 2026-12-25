"""Run the preregistered PCA component-count sensitivity."""

from __future__ import annotations

import argparse
import csv
import gzip
import importlib.util
import io
import json
import math
import os
import platform
import warnings
from fractions import Fraction
from pathlib import Path

import h5py
import numpy as np
import scipy
import sklearn
import threadpoolctl
from scipy.linalg import eigh
from sklearn.exceptions import ConvergenceWarning
from threadpoolctl import threadpool_limits


os.environ.setdefault("LOKY_MAX_CPU_COUNT", "1")
HERE = Path(__file__).resolve().parent
FEATURE_PANEL_DIR = HERE.parent / "feature-panel-sensitivity"
SPEC = importlib.util.spec_from_file_location("feature_panel", FEATURE_PANEL_DIR / "analyze.py")
FEATURE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(FEATURE)

STUDIES = FEATURE.STUDIES
PANELS = FEATURE.PANELS
ARMS = FEATURE.ARMS
METHODS = FEATURE.METHODS
COMPONENT_COUNTS = (10, 20, 30, 40, 50)
REGISTERED_COMPONENT_COUNTS = (10, 20, 30, 40, 50)
METRICS = FEATURE.METRICS


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def validate_component_grid(counts: tuple[int, ...]) -> None:
    check(counts == REGISTERED_COMPONENT_COUNTS, "Changed registered component-count grid")


def full_projections(x: np.ndarray, fit_rows: np.ndarray) -> tuple[dict[int, np.ndarray], list[dict]]:
    reference = x[fit_rows]
    center = reference.mean(axis=0)
    centered = reference - center
    values, vectors = eigh(centered @ centered.T)
    projections = {}
    boundaries = []
    for count in COMPONENT_COUNTS:
        excluded = values[-count - 1]
        included = values[-count]
        check(excluded > 0 and included > excluded,
              f"Component {count} is not separated from the excluded component")
        selected_values = values[-count:][::-1]
        selected_vectors = vectors[:, -count:][:, ::-1]
        loadings = (centered.T @ selected_vectors) / np.sqrt(selected_values)
        projections[count] = (x - center) @ loadings
        boundaries.append({
            "components": count,
            "excluded_eigenvalue": float(excluded),
            "smallest_included_eigenvalue": float(included),
            "absolute_gap": float(included - excluded),
            "relative_gap": float((included - excluded) / included),
        })
    return projections, boundaries


def load_anchor(path: Path) -> dict[tuple[str, str, str, str], str]:
    check(path.is_file(), f"50-component anchor is missing: {path}")
    with gzip.open(path, "rt", newline="") as stream:
        rows = list(csv.DictReader(stream))
    check(len(rows) == 1200, "Expected 1,200 anchor rows")
    result = {}
    for row in rows:
        for panel in PANELS:
            for arm in ARMS:
                for method in METHODS:
                    result[row["dataset"], row["cell_id"], panel, arm, method] = row[
                        f"{panel}_{arm}_{method}"
                    ]
    validate_anchor_complete(result, {(row["dataset"], row["cell_id"]) for row in rows})
    return result


def validate_anchor_complete(anchor: dict, cells: set[tuple[str, str]]) -> None:
    expected = {
        (study, cell, panel, arm, method)
        for study, cell in cells
        for panel in PANELS
        for arm in ARMS
        for method in METHODS
    }
    check(anchor.keys() == expected, "50-component anchor prediction set is incomplete")


def validate_anchor_prediction(observed: str, expected: str, context: str) -> None:
    check(observed == expected, f"50-component anchor prediction differs: {context}")


def validate_predictions_complete(predictions: dict, batches: np.ndarray) -> None:
    unique_batches = sorted(set(batches))
    expected = {
        (batch, panel, count, arm, method)
        for batch in unique_batches
        for panel in PANELS
        for count in REGISTERED_COMPONENT_COUNTS
        for arm in ARMS
        for method in METHODS
    }
    check(predictions.keys() == expected, "New prediction set is incomplete")
    for batch in unique_batches:
        query_count = int(np.sum(batches == batch))
        for key in (item for item in expected if item[0] == batch):
            check(len(predictions[key]) == query_count,
                  f"New prediction vector has the wrong length: {key}")


def predict_study(study: str, source_path: Path, anchor: dict) -> tuple[dict, list[dict]]:
    FEATURE.validate_source(study, source_path)
    with h5py.File(source_path, "r") as source:
        check(source["uns/dataset_id"].asstr()[()] == STUDIES[study]["dataset_id"],
              f"{study}: dataset ID mismatch")
        obs = source["obs"]
        ids = obs[obs.attrs["_index"]].asstr()[:]
        batches = FEATURE.labels(obs["batch"])
        x = FEATURE.read_matrix(source["layers/normalized"])
        hvg = source["var/hvg"][:].astype(bool)
    FEATURE.validate_structure(ids, x, hvg)
    unique_batches = sorted(set(batches))
    check(len(unique_batches) == 3, f"{study}: expected three batches")
    predictions = {}
    convergence = {}
    boundaries = []
    for panel in PANELS:
        panel_x = x if panel == "all_prepared" else x[:, hvg]
        global_coords, global_boundaries = full_projections(panel_x, np.arange(len(ids)))
        boundaries.extend({"panel": panel, "batch": None, "arm": "all_cells", **row}
                          for row in global_boundaries)
        for batch in unique_batches:
            query = batches == batch
            reference = np.flatnonzero(~query)
            training_coords, training_boundaries = full_projections(panel_x, reference)
            boundaries.extend({"panel": panel, "batch": batch, "arm": "training_cells", **row}
                              for row in training_boundaries)
            with h5py.File(source_path, "r") as source:
                y_train = FEATURE.labels(source["obs/cell_type"], reference)
            for count in COMPONENT_COUNTS:
                for arm, coords in (("all_cells", global_coords[count]),
                                    ("training_cells", training_coords[count])):
                    for method, make_classifier in METHODS.items():
                        key = (batch, panel, count, arm, method)
                        with warnings.catch_warnings(record=True) as caught:
                            warnings.simplefilter("always", ConvergenceWarning)
                            classifier = make_classifier().fit(coords[reference], y_train)
                            predictions[key] = classifier.predict(coords[query])
                        convergence[key] = any(
                            issubclass(item.category, ConvergenceWarning) for item in caught
                        )
                        if count == 50:
                            for cell, value in zip(ids[query], predictions[key], strict=True):
                                validate_anchor_prediction(
                                    str(value), anchor[study, str(cell), panel, arm, method],
                                    f"{study}/{batch}/{panel}/{arm}/{method}/{cell}",
                                )
    validate_predictions_complete(predictions, batches)
    rows = []
    for batch in unique_batches:
        query = batches == batch
        for position, cell in enumerate(ids[query]):
            row = {"dataset": study, "batch": batch, "cell_id": str(cell)}
            for panel in PANELS:
                for count in COMPONENT_COUNTS:
                    for arm in ARMS:
                        for method in METHODS:
                            row[f"{panel}_{count}_{arm}_{method}"] = str(
                                predictions[batch, panel, count, arm, method][position]
                            )
            rows.append(row)
    return {"batches": batches, "predictions": predictions,
            "convergence": convergence, "boundaries": boundaries}, rows


def score_study(study: str, source_path: Path, predicted: dict) -> dict:
    with h5py.File(source_path, "r") as source:
        truth_all = FEATURE.labels(source["obs/cell_type"])
    batches = predicted["batches"]
    folds = []
    for batch in sorted(set(batches)):
        query = batches == batch
        truth = truth_all[query]
        for panel in PANELS:
            for count in COMPONENT_COUNTS:
                for method in METHODS:
                    guesses = {arm: predicted["predictions"][batch, panel, count, arm, method]
                               for arm in ARMS}
                    fixed_universe = (set(map(str, truth)) |
                                      set(map(str, guesses["all_cells"])) |
                                      set(map(str, guesses["training_cells"])))
                    arms = {}
                    for arm, values in guesses.items():
                        hits = sum(a == b for a, b in zip(truth, values, strict=True))
                        official_universe = set(map(str, truth)) | set(map(str, values))
                        arms[arm] = {
                            "accuracy": float(Fraction(hits, len(truth))),
                            "official_f1_macro": float(
                                FEATURE.f1_for_universe(truth, values, official_universe)
                            ),
                            "fixed_f1_macro": float(
                                FEATURE.f1_for_universe(truth, values, fixed_universe)
                            ),
                            "official_class_count": len(official_universe),
                            "fixed_class_count": len(fixed_universe),
                            "convergence_warning": predicted["convergence"][
                                batch, panel, count, arm, method
                            ],
                        }
                    folds.append({
                        "dataset": study, "batch": batch, "panel": panel,
                        "components": count, "method": method,
                        "query_cells": int(query.sum()),
                        "changed_predictions": int(np.sum(
                            guesses["training_cells"] != guesses["all_cells"]
                        )),
                        "arms": arms,
                        "training_minus_all": {
                            metric: arms["training_cells"][metric] - arms["all_cells"][metric]
                            for metric in METRICS
                        },
                    })
    means = {}
    robustness = {}
    for method in METHODS:
        means[method] = {}
        robustness[method] = {}
        for panel in PANELS:
            means[method][panel] = {}
            for count in COMPONENT_COUNTS:
                selected = [row for row in folds if row["method"] == method and
                            row["panel"] == panel and row["components"] == count]
                check(len(selected) == 3, f"{study}/{method}/{panel}/{count}: missing fold")
                means[method][panel][str(count)] = {
                    metric: math.fsum(row["training_minus_all"][metric] for row in selected) / 3
                    for metric in METRICS
                }
                means[method][panel][str(count)]["changed_predictions"] = sum(
                    row["changed_predictions"] for row in selected
                )
            robustness[method][panel] = {}
            for metric in ("accuracy", "fixed_f1_macro"):
                signs = {str(count): int(np.sign(means[method][panel][str(count)][metric]))
                         for count in COMPONENT_COUNTS}
                anchor = signs["50"]
                robustness[method][panel][metric] = {
                    "signs": signs,
                    "anchor_sign": anchor,
                    "lower_counts_matching_anchor": sum(
                        signs[str(count)] == anchor for count in COMPONENT_COUNTS[:-1]
                    ),
                    "direction_invariant": anchor != 0 and all(value == anchor for value in signs.values()),
                }
    return {"folds": folds, "equal_batch_means": means,
            "direction_robustness": robustness,
            "pca_component_boundaries": predicted["boundaries"]}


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
            for panel, counts in panels.items():
                for count, values in counts.items():
                    rows.append({"dataset": study, "method": method, "panel": panel,
                                 "components": count, **values})
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue().encode("utf-8")


def render_results(results: dict) -> bytes:
    return (json.dumps(results, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")


def write_or_verify(path: Path, payload: bytes, verify: bool) -> None:
    if verify:
        check(path.is_file() and path.read_bytes() == payload,
              f"Forged or stale existing output: {path.name}")
    else:
        path.write_bytes(payload)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--human-input", type=Path, required=True)
    parser.add_argument("--mouse-input", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=HERE)
    parser.add_argument("--verify-existing", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    validate_component_grid(COMPONENT_COUNTS)
    sources = {"human_immune": args.human_input,
               "mouse_pancreatic_islet": args.mouse_input}
    anchor = load_anchor(FEATURE_PANEL_DIR / "predictions.csv.gz")
    results = {
        "predeclaration_commit": "880636b536a49a32e4d881e9a7f2fbf6c4bc7284",
        "task_commit": "f37b6048a071ee81280b05e4b5c582903fa6287b",
        "component_counts": list(COMPONENT_COUNTS),
        "inputs": {study: {"sha256": spec["sha256"], "dataset_id": spec["dataset_id"]}
                   for study, spec in STUDIES.items()},
        "software": {"python": platform.python_version(), "numpy": np.__version__,
                     "scipy": scipy.__version__, "scikit_learn": sklearn.__version__,
                     "h5py": h5py.__version__, "threadpoolctl": threadpoolctl.__version__,
                     "blas_threads": 1},
        "datasets": {},
    }
    predicted = {}
    rows = []
    for study, source in sources.items():
        predicted[study], study_rows = predict_study(study, source, anchor)
        rows.extend(study_rows)
    write_or_verify(args.output / "predictions.csv.gz", prediction_bytes(rows), args.verify_existing)
    for study, source in sources.items():
        results["datasets"][study] = score_study(study, source, predicted[study])
    write_or_verify(args.output / "results.json", render_results(results), args.verify_existing)
    write_or_verify(args.output / "summary.csv", summary_bytes(results), args.verify_existing)
    action = "Verified" if args.verify_existing else "Wrote"
    print(f"{action} 48,000 predictions across 1,200 cells and five component counts")
    print("All 9,600 fifty-component predictions match the frozen feature-panel evidence")


if __name__ == "__main__":
    with threadpool_limits(limits=1, user_api="blas"):
        main()
