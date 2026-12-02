"""Run the preregistered Logistic Regression iteration-budget sensitivity."""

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
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import LogisticRegression
from threadpoolctl import threadpool_limits


os.environ.setdefault("LOKY_MAX_CPU_COUNT", "1")
HERE = Path(__file__).resolve().parent
COMPONENT_DIR = HERE.parent / "component-count-sensitivity"
SPEC = importlib.util.spec_from_file_location("component_count", COMPONENT_DIR / "analyze.py")
COMPONENT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(COMPONENT)
FEATURE = COMPONENT.FEATURE

STUDIES = COMPONENT.STUDIES
PANELS = COMPONENT.PANELS
ARMS = COMPONENT.ARMS
COMPONENT_COUNTS = COMPONENT.REGISTERED_COMPONENT_COUNTS
BUDGETS = {"default": 100, "higher_iteration": 5000}
REGISTERED_BUDGETS = {"default": 100, "higher_iteration": 5000}
METRICS = COMPONENT.METRICS


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def validate_budgets(budgets: dict[str, int]) -> None:
    check(budgets == REGISTERED_BUDGETS, "Changed registered iteration budgets")


def make_classifier(budget: str) -> LogisticRegression:
    check(budget in REGISTERED_BUDGETS, f"Unknown iteration budget: {budget}")
    if budget == "default":
        model = LogisticRegression()
    else:
        model = LogisticRegression(max_iter=REGISTERED_BUDGETS[budget])
    check(model.get_params()["max_iter"] == REGISTERED_BUDGETS[budget],
          "Classifier iteration budget differs")
    return model


def load_anchor(path: Path) -> dict[tuple[str, str, str, int, str], str]:
    check(path.is_file(), f"Default prediction anchor is missing: {path}")
    with gzip.open(path, "rt", newline="") as stream:
        rows = list(csv.DictReader(stream))
    check(len(rows) == 1200, "Expected 1,200 anchor rows")
    anchor = {}
    for row in rows:
        for panel in PANELS:
            for count in COMPONENT_COUNTS:
                for arm in ARMS:
                    anchor[row["dataset"], row["cell_id"], panel, count, arm] = row[
                        f"{panel}_{count}_{arm}_logistic_regression"
                    ]
    validate_anchor_complete(anchor, {(row["dataset"], row["cell_id"]) for row in rows})
    return anchor


def validate_anchor_complete(anchor: dict, cells: set[tuple[str, str]]) -> None:
    expected = {
        (study, cell, panel, count, arm)
        for study, cell in cells
        for panel in PANELS
        for count in COMPONENT_COUNTS
        for arm in ARMS
    }
    check(anchor.keys() == expected, "Default prediction anchor is incomplete")


def validate_anchor_prediction(observed: str, expected: str, context: str) -> None:
    check(observed == expected, f"Default prediction anchor differs: {context}")


def validate_predictions_complete(predictions: dict, batches: np.ndarray) -> None:
    expected = {
        (batch, panel, count, budget, arm)
        for batch in sorted(set(batches))
        for panel in PANELS
        for count in COMPONENT_COUNTS
        for budget in REGISTERED_BUDGETS
        for arm in ARMS
    }
    check(predictions.keys() == expected, "Iteration-budget prediction set is incomplete")
    for key in expected:
        check(len(predictions[key]) == int(np.sum(batches == key[0])),
              f"Prediction vector has the wrong length: {key}")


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
    predictions = {}
    convergence = {}
    for panel in PANELS:
        panel_x = x if panel == "all_prepared" else x[:, hvg]
        global_coords, _ = COMPONENT.full_projections(panel_x, np.arange(len(ids)))
        for batch in sorted(set(batches)):
            query = batches == batch
            reference = np.flatnonzero(~query)
            training_coords, _ = COMPONENT.full_projections(panel_x, reference)
            with h5py.File(source_path, "r") as source:
                y_train = FEATURE.labels(source["obs/cell_type"], reference)
            for count in COMPONENT_COUNTS:
                for budget in BUDGETS:
                    for arm, coords in (("all_cells", global_coords[count]),
                                        ("training_cells", training_coords[count])):
                        key = (batch, panel, count, budget, arm)
                        with warnings.catch_warnings(record=True) as caught:
                            warnings.simplefilter("always", ConvergenceWarning)
                            classifier = make_classifier(budget).fit(coords[reference], y_train)
                            predictions[key] = classifier.predict(coords[query])
                        convergence[key] = any(
                            issubclass(item.category, ConvergenceWarning) for item in caught
                        )
                        if budget == "default":
                            for cell, value in zip(ids[query], predictions[key], strict=True):
                                validate_anchor_prediction(
                                    str(value), anchor[study, str(cell), panel, count, arm],
                                    f"{study}/{batch}/{panel}/{count}/{arm}/{cell}",
                                )
    validate_predictions_complete(predictions, batches)
    rows = []
    for batch in sorted(set(batches)):
        query = batches == batch
        for position, cell in enumerate(ids[query]):
            row = {"dataset": study, "batch": batch, "cell_id": str(cell)}
            for panel in PANELS:
                for count in COMPONENT_COUNTS:
                    for budget in BUDGETS:
                        for arm in ARMS:
                            row[f"{panel}_{count}_{budget}_{arm}"] = str(
                                predictions[batch, panel, count, budget, arm][position]
                            )
            rows.append(row)
    return {"batches": batches, "predictions": predictions,
            "convergence": convergence}, rows


def score_study(study: str, source_path: Path, predicted: dict) -> dict:
    with h5py.File(source_path, "r") as source:
        truth_all = FEATURE.labels(source["obs/cell_type"])
    batches = predicted["batches"]
    folds = []
    warning_groups = {
        "default_warned": {"fits": 0, "query_predictions": 0, "changed_predictions": 0},
        "default_not_warned": {"fits": 0, "query_predictions": 0, "changed_predictions": 0},
    }
    warning_counts = {budget: 0 for budget in BUDGETS}
    for batch in sorted(set(batches)):
        query = batches == batch
        truth = truth_all[query]
        for panel in PANELS:
            for count in COMPONENT_COUNTS:
                budgets = {}
                for budget in BUDGETS:
                    guesses = {arm: predicted["predictions"][batch, panel, count, budget, arm]
                               for arm in ARMS}
                    fixed_universe = (set(map(str, truth)) |
                                      set(map(str, guesses["all_cells"])) |
                                      set(map(str, guesses["training_cells"])))
                    arm_scores = {}
                    for arm, values in guesses.items():
                        hits = sum(a == b for a, b in zip(truth, values, strict=True))
                        official_universe = set(map(str, truth)) | set(map(str, values))
                        warned = predicted["convergence"][batch, panel, count, budget, arm]
                        warning_counts[budget] += int(warned)
                        arm_scores[arm] = {
                            "accuracy": float(Fraction(hits, len(truth))),
                            "official_f1_macro": float(
                                FEATURE.f1_for_universe(truth, values, official_universe)
                            ),
                            "fixed_f1_macro": float(
                                FEATURE.f1_for_universe(truth, values, fixed_universe)
                            ),
                            "official_class_count": len(official_universe),
                            "fixed_class_count": len(fixed_universe),
                            "convergence_warning": warned,
                        }
                    budgets[budget] = {
                        "arms": arm_scores,
                        "training_minus_all": {
                            metric: arm_scores["training_cells"][metric] -
                            arm_scores["all_cells"][metric]
                            for metric in METRICS
                        },
                    }
                changes = {}
                for arm in ARMS:
                    default = predicted["predictions"][batch, panel, count, "default", arm]
                    higher = predicted["predictions"][batch, panel, count, "higher_iteration", arm]
                    changed = int(np.sum(default != higher))
                    changes[arm] = changed
                    warned = predicted["convergence"][batch, panel, count, "default", arm]
                    group = warning_groups["default_warned" if warned else "default_not_warned"]
                    group["fits"] += 1
                    group["query_predictions"] += len(default)
                    group["changed_predictions"] += changed
                folds.append({
                    "dataset": study, "batch": batch, "panel": panel,
                    "components": count, "query_cells": int(query.sum()),
                    "budgets": budgets,
                    "default_to_higher_changed_predictions": changes,
                })
    means = {}
    sign_comparisons = {}
    retained = 0
    total = 0
    for panel in PANELS:
        means[panel] = {}
        sign_comparisons[panel] = {}
        for count in COMPONENT_COUNTS:
            selected = [row for row in folds if row["panel"] == panel and
                        row["components"] == count]
            check(len(selected) == 3, f"{study}/{panel}/{count}: missing fold")
            means[panel][str(count)] = {}
            sign_comparisons[panel][str(count)] = {}
            for budget in BUDGETS:
                means[panel][str(count)][budget] = {
                    metric: math.fsum(
                        row["budgets"][budget]["training_minus_all"][metric]
                        for row in selected
                    ) / 3 for metric in METRICS
                }
            for metric in ("accuracy", "fixed_f1_macro"):
                default_sign = int(np.sign(means[panel][str(count)]["default"][metric]))
                higher_sign = int(np.sign(
                    means[panel][str(count)]["higher_iteration"][metric]
                ))
                same = default_sign == higher_sign
                retained += int(same)
                total += 1
                sign_comparisons[panel][str(count)][metric] = {
                    "default_sign": default_sign,
                    "higher_iteration_sign": higher_sign,
                    "retained": same,
                    "higher_minus_default_mean_difference":
                        means[panel][str(count)]["higher_iteration"][metric] -
                        means[panel][str(count)]["default"][metric],
                }
    return {
        "folds": folds,
        "equal_batch_means": means,
        "sign_comparisons": sign_comparisons,
        "retained_signs": retained,
        "total_sign_comparisons": total,
        "warning_counts": warning_counts,
        "all_higher_iteration_fits_warning_free": warning_counts["higher_iteration"] == 0,
        "default_to_higher_changes_by_default_warning": warning_groups,
    }


def prediction_bytes(rows: list[dict]) -> bytes:
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return gzip.compress(stream.getvalue().encode("utf-8"), mtime=0)


def summary_bytes(results: dict) -> bytes:
    rows = []
    for study, report in results["datasets"].items():
        for panel, counts in report["equal_batch_means"].items():
            for count, budgets in counts.items():
                for budget, values in budgets.items():
                    rows.append({"dataset": study, "panel": panel,
                                 "components": count, "budget": budget, **values})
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
    validate_budgets(BUDGETS)
    COMPONENT.validate_component_grid(COMPONENT_COUNTS)
    sources = {"human_immune": args.human_input,
               "mouse_pancreatic_islet": args.mouse_input}
    anchor = load_anchor(COMPONENT_DIR / "predictions.csv.gz")
    results = {
        "predeclaration_commit": "fc29747aabbfec965ae9f8dd8a1756a0815d76b5",
        "task_commit": "f37b6048a071ee81280b05e4b5c582903fa6287b",
        "iteration_budgets": BUDGETS,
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
    print(f"{action} 48,000 predictions across 240 Logistic Regression fits")
    print("All 24,000 default predictions match the frozen component-count evidence")


if __name__ == "__main__":
    with threadpool_limits(limits=1, user_api="blas"):
        main()
