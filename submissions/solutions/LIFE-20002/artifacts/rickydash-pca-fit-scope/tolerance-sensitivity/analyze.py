"""Run the preregistered Logistic Regression stopping-tolerance sensitivity."""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import importlib.util
import io
import json
import math
import os
import platform
import warnings
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import h5py
import numpy as np
import scipy
import sklearn
import threadpoolctl
from scipy.linalg import eigh, svd
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import LogisticRegression
from threadpoolctl import threadpool_limits


os.environ.setdefault("LOKY_MAX_CPU_COUNT", "1")
HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
COMPONENT_DIR = PARENT / "component-count-sensitivity"
CONVERGENCE_DIR = PARENT / "convergence-sensitivity"
SPEC = importlib.util.spec_from_file_location("component_count", COMPONENT_DIR / "analyze.py")
COMPONENT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(COMPONENT)
FEATURE = COMPONENT.FEATURE

STUDIES = COMPONENT.STUDIES
PANELS = COMPONENT.PANELS
ARMS = COMPONENT.ARMS
COMPONENT_COUNTS = COMPONENT.REGISTERED_COMPONENT_COUNTS
ALGORITHMS = ("scipy_gram", "numpy_gram", "feature_svd")
REGISTERED_ALGORITHMS = ("scipy_gram", "numpy_gram", "feature_svd")
TOLERANCES = {"default_tolerance": 1e-4, "stricter_tolerance": 1e-8}
REGISTERED_TOLERANCES = {"default_tolerance": 1e-4, "stricter_tolerance": 1e-8}
METRICS = COMPONENT.METRICS
PRIMARY_METRICS = ("accuracy", "fixed_f1_macro")
PATH_PAIRS = tuple(combinations(ALGORITHMS, 2))
MARGIN_THRESHOLDS = (1e-8, 1e-6, 1e-4, 1e-2)
PREDICTION_PART_BYTES = 98304
SCIPY_ANCHOR_SHA256 = "1d2cf6d1c2061eb5acdca3e6e66521b379a00df381691cd334a4005966b02a10"
ALTERNATE_ANCHOR_SHA256 = "379578f693bf2a556f45a1684e7dd24e5389fb70522644ace38251b67b2cce41"
REGISTERED_BATCHES = {
    "human_immune": ("A29", "A31", "A35"),
    "mouse_pancreatic_islet": tuple(
        "mouse_pancreatic_islet_atlas_Hrovatin__Fltp_2y__" + suffix
        for suffix in ("MUC13974", "MUC13975", "MUC13976")
    ),
}


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def validate_registration(algorithms, tolerances) -> None:
    check(tuple(algorithms) == REGISTERED_ALGORITHMS, "Changed registered numerical paths")
    check(tolerances == REGISTERED_TOLERANCES, "Changed registered tolerances")


def make_classifier(tolerance: str) -> LogisticRegression:
    check(tolerance in REGISTERED_TOLERANCES, f"Unknown tolerance: {tolerance}")
    if tolerance == "default_tolerance":
        model = LogisticRegression(max_iter=5000)
    else:
        model = LogisticRegression(max_iter=5000, tol=REGISTERED_TOLERANCES[tolerance])
    params = model.get_params()
    check(params["max_iter"] == 5000 and params["tol"] == REGISTERED_TOLERANCES[tolerance],
          "Classifier stopping parameters differ")
    return model


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def validate_anchor_label(observed: str, expected: str, context: str) -> None:
    check(observed == expected, f"Frozen anchor label differs: {context}")


def validate_alternate_difference_set(observed: set[str], expected: set[str], context: str) -> None:
    check(observed == expected, f"Alternate frozen difference set differs: {context}")


def projections(x: np.ndarray, fit_rows: np.ndarray, algorithm: str) -> dict[int, np.ndarray]:
    check(algorithm in REGISTERED_ALGORITHMS, f"Unknown numerical path: {algorithm}")
    reference = x[fit_rows]
    center = reference.mean(axis=0)
    centered = reference - center
    if algorithm in ("scipy_gram", "numpy_gram"):
        solver = eigh if algorithm == "scipy_gram" else np.linalg.eigh
        values, vectors = solver(centered @ centered.T)
        values = values[::-1]
        result = {}
        for count in COMPONENT_COUNTS:
            check(values[count - 1] > values[count] > 0,
                  f"{algorithm}: component boundary is not positive and separated")
            loadings = (centered.T @ vectors[:, -count:][:, ::-1]) / np.sqrt(values[:count])
            result[count] = (x - center) @ loadings
        return result
    _, singular, vt = svd(centered, full_matrices=False, lapack_driver="gesdd")
    values = singular ** 2
    result = {}
    for count in COMPONENT_COUNTS:
        check(values[count - 1] > values[count] > 0,
              "feature_svd: component boundary is not positive and separated")
        result[count] = (x - center) @ vt[:count].T
    return result


def load_scipy_anchor(path: Path) -> dict[tuple[str, str, str, int, str], str]:
    check(path.is_file(), f"SciPy prediction anchor is missing: {path}")
    check(file_sha256(path) == SCIPY_ANCHOR_SHA256, "SciPy anchor SHA-256 mismatch")
    with gzip.open(path, "rt", newline="") as stream:
        rows = list(csv.DictReader(stream))
    check(len(rows) == 1200, "Expected 1,200 SciPy anchor rows")
    anchor = {}
    for row in rows:
        check(row["dataset"] in REGISTERED_BATCHES and
              row["batch"] in REGISTERED_BATCHES[row["dataset"]],
              "Unexpected SciPy anchor dataset or batch")
        for panel in PANELS:
            for count in COMPONENT_COUNTS:
                for arm in ARMS:
                    anchor[row["dataset"], row["cell_id"], panel, count, arm] = row[
                        f"{panel}_{count}_higher_iteration_{arm}"
                    ]
    expected = 1200 * len(PANELS) * len(COMPONENT_COUNTS) * len(ARMS)
    check(len(anchor) == expected, "SciPy prediction anchor is incomplete")
    return anchor


def load_alternate_anchor(path: Path) -> dict[str, dict[tuple, set[str]]]:
    check(path.is_file(), f"Alternate-path anchor is missing: {path}")
    check(file_sha256(path) == ALTERNATE_ANCHOR_SHA256, "Alternate anchor SHA-256 mismatch")
    report = json.loads(path.read_text())
    check(set(report) == {"numpy_gram", "feature_svd"}, "Unexpected alternate anchor paths")
    result = {}
    allowed = {
        (study, batch, panel, count, arm)
        for study, batches in REGISTERED_BATCHES.items()
        for batch in batches
        for panel in PANELS
        for count in COMPONENT_COUNTS
        for arm in ARMS
    }
    for algorithm, data in report.items():
        changed = {}
        for row in data["fits_with_label_differences"]:
            check(row["budget"] == "higher_iteration", "Unexpected alternate anchor budget")
            key = (row["dataset"], row["batch"], row["panel"], row["components"], row["arm"])
            check(key in allowed, f"Unexpected alternate anchor fit: {key}")
            check(key not in changed, f"Duplicate alternate anchor fit: {key}")
            cells = list(map(str, row["cell_ids"]))
            check(len(cells) == len(set(cells)), f"Duplicate alternate anchor cell: {key}")
            changed[key] = set(cells)
        result[algorithm] = changed
    return result


def top_two_margin(probabilities: np.ndarray) -> np.ndarray:
    check(probabilities.ndim == 2 and probabilities.shape[1] >= 2,
          "Classifier probability array is malformed")
    largest = np.partition(probabilities, -2, axis=1)[:, -2:]
    return largest[:, 1] - largest[:, 0]


def expected_keys(batches: np.ndarray) -> set[tuple]:
    return {
        (batch, panel, count, tolerance, arm, algorithm)
        for batch in sorted(set(batches))
        for panel in PANELS
        for count in COMPONENT_COUNTS
        for tolerance in REGISTERED_TOLERANCES
        for arm in ARMS
        for algorithm in REGISTERED_ALGORITHMS
    }


def validate_predictions_complete(predicted: dict, batches: np.ndarray) -> None:
    expected = expected_keys(batches)
    for name in ("predictions", "margins", "warnings", "iterations"):
        check(predicted[name].keys() == expected, f"Incomplete {name} fit set")
    for key in expected:
        query_count = int(np.sum(batches == key[0]))
        check(len(predicted["predictions"][key]) == query_count,
              f"Prediction vector has wrong length: {key}")
        check(len(predicted["margins"][key]) == query_count,
              f"Margin vector has wrong length: {key}")
        check(np.all(np.isfinite(predicted["margins"][key])) and
              np.all(predicted["margins"][key] >= 0), f"Invalid margins: {key}")


def validate_anchors(study: str, ids: np.ndarray, batches: np.ndarray, predicted: dict,
                     scipy_anchor: dict, alternate_anchor: dict) -> None:
    for batch in sorted(set(batches)):
        query = batches == batch
        cells = ids[query]
        for panel in PANELS:
            for count in COMPONENT_COUNTS:
                for arm in ARMS:
                    scipy_key = (batch, panel, count, "default_tolerance", arm, "scipy_gram")
                    scipy_values = predicted["predictions"][scipy_key]
                    expected = np.array([
                        scipy_anchor[study, str(cell), panel, count, arm] for cell in cells
                    ])
                    for cell, observed, wanted in zip(cells, scipy_values, expected, strict=True):
                        validate_anchor_label(str(observed), str(wanted),
                                              f"{study}/{batch}/{panel}/{count}/{arm}/{cell}")
                    for algorithm in ("numpy_gram", "feature_svd"):
                        key = (batch, panel, count, "default_tolerance", arm, algorithm)
                        observed = set(map(str, cells[predicted["predictions"][key] != expected]))
                        anchor_key = (study, batch, panel, count, arm)
                        wanted = alternate_anchor[algorithm].get(anchor_key, set())
                        validate_alternate_difference_set(
                            observed, wanted, f"{algorithm}/{anchor_key}"
                        )


def predict_study(study: str, source_path: Path, scipy_anchor: dict,
                  alternate_anchor: dict) -> tuple[dict, list[dict]]:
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
    predicted = {"predictions": {}, "margins": {}, "warnings": {}, "iterations": {}}
    for panel in PANELS:
        panel_x = x if panel == "all_prepared" else x[:, hvg]
        all_paths = {
            algorithm: projections(panel_x, np.arange(len(ids)), algorithm)
            for algorithm in ALGORITHMS
        }
        for batch in sorted(set(batches)):
            query = batches == batch
            reference = np.flatnonzero(~query)
            with h5py.File(source_path, "r") as source:
                y_train = FEATURE.labels(source["obs/cell_type"], reference)
            training_paths = {
                algorithm: projections(panel_x, reference, algorithm)
                for algorithm in ALGORITHMS
            }
            for count in COMPONENT_COUNTS:
                for tolerance in TOLERANCES:
                    for arm, path_set in (("all_cells", all_paths),
                                          ("training_cells", training_paths)):
                        for algorithm in ALGORITHMS:
                            key = (batch, panel, count, tolerance, arm, algorithm)
                            coords = path_set[algorithm][count]
                            with warnings.catch_warnings(record=True) as caught:
                                warnings.simplefilter("always", ConvergenceWarning)
                                model = make_classifier(tolerance).fit(coords[reference], y_train)
                                predicted["predictions"][key] = model.predict(coords[query])
                                predicted["margins"][key] = top_two_margin(
                                    model.predict_proba(coords[query])
                                )
                            predicted["warnings"][key] = any(
                                issubclass(item.category, ConvergenceWarning) for item in caught
                            )
                            predicted["iterations"][key] = int(np.max(model.n_iter_))
    validate_predictions_complete(predicted, batches)
    validate_anchors(study, ids, batches, predicted, scipy_anchor, alternate_anchor)
    rows = []
    for batch in sorted(set(batches)):
        query = batches == batch
        cells = ids[query]
        for panel in PANELS:
            for count in COMPONENT_COUNTS:
                for tolerance in TOLERANCES:
                    for arm in ARMS:
                        for algorithm in ALGORITHMS:
                            key = (batch, panel, count, tolerance, arm, algorithm)
                            for position, cell in enumerate(cells):
                                rows.append({
                                    "dataset": study, "batch": batch, "cell_id": str(cell),
                                    "panel": panel, "components": count, "tolerance": tolerance,
                                    "arm": arm, "algorithm": algorithm,
                                    "prediction": str(predicted["predictions"][key][position]),
                                    "top_two_probability_margin": repr(float(
                                        predicted["margins"][key][position]
                                    )),
                                })
    check(len(rows) == 72000, f"{study}: expected 72,000 prediction rows")
    return {"ids": ids, "batches": batches, **predicted}, rows


def summarize_margins(values: list[float]) -> dict:
    if not values:
        return {
            "count": 0, "minimum": None, "p01": None, "median": None,
            "p99": None, "maximum": None,
            "at_or_below_threshold": {repr(v): 0 for v in MARGIN_THRESHOLDS},
        }
    array = np.asarray(values, dtype=float)
    return {
        "count": len(values),
        "minimum": float(array.min()),
        "p01": float(np.quantile(array, 0.01, method="linear")),
        "median": float(np.quantile(array, 0.5, method="linear")),
        "p99": float(np.quantile(array, 0.99, method="linear")),
        "maximum": float(array.max()),
        "at_or_below_threshold": {
            repr(threshold): int(np.sum(array <= threshold)) for threshold in MARGIN_THRESHOLDS
        },
    }


def prediction_diagnostics(predicted_all: dict) -> dict:
    tolerance_changes = []
    tolerance_totals = {algorithm: 0 for algorithm in ALGORITHMS}
    cross = {
        tolerance: {
            "pairwise_comparisons": 0, "pairwise_disagreements": 0,
            "unanimous_cell_contexts": 0, "nonunanimous_cell_contexts": 0,
            "pairs": {"__".join(pair): {"comparisons": 0, "disagreements": 0,
                                         "smaller_margin_on_disagreements": []}
                      for pair in PATH_PAIRS},
            "per_fit": [],
        } for tolerance in TOLERANCES
    }
    iteration_values = {
        algorithm: {tolerance: [] for tolerance in TOLERANCES} for algorithm in ALGORITHMS
    }
    warning_counts = {
        algorithm: {tolerance: 0 for tolerance in TOLERANCES} for algorithm in ALGORITHMS
    }
    for study, data in predicted_all.items():
        batches = data["batches"]
        for key, value in data["iterations"].items():
            *_, tolerance, _, algorithm = key
            iteration_values[algorithm][tolerance].append(value)
            warning_counts[algorithm][tolerance] += int(data["warnings"][key])
        for batch in sorted(set(batches)):
            for panel in PANELS:
                for count in COMPONENT_COUNTS:
                    for arm in ARMS:
                        for algorithm in ALGORITHMS:
                            base_key = (batch, panel, count, "default_tolerance", arm, algorithm)
                            strict_key = (batch, panel, count, "stricter_tolerance", arm, algorithm)
                            changed = int(np.sum(
                                data["predictions"][base_key] != data["predictions"][strict_key]
                            ))
                            tolerance_totals[algorithm] += changed
                            tolerance_changes.append({
                                "dataset": study, "batch": batch, "panel": panel,
                                "components": count, "arm": arm, "algorithm": algorithm,
                                "query_cells": len(data["predictions"][base_key]),
                                "changed_predictions": changed,
                            })
                        for tolerance in TOLERANCES:
                            arrays = {
                                algorithm: data["predictions"][
                                    batch, panel, count, tolerance, arm, algorithm
                                ] for algorithm in ALGORITHMS
                            }
                            margins = {
                                algorithm: data["margins"][
                                    batch, panel, count, tolerance, arm, algorithm
                                ] for algorithm in ALGORITHMS
                            }
                            matrix = np.vstack([arrays[a] for a in ALGORITHMS])
                            unanimous = np.all(matrix == matrix[0], axis=0)
                            cross[tolerance]["unanimous_cell_contexts"] += int(unanimous.sum())
                            cross[tolerance]["nonunanimous_cell_contexts"] += int((~unanimous).sum())
                            for first, second in PATH_PAIRS:
                                different = arrays[first] != arrays[second]
                                n = len(different)
                                changed = int(different.sum())
                                label = "__".join((first, second))
                                pair = cross[tolerance]["pairs"][label]
                                pair["comparisons"] += n
                                pair["disagreements"] += changed
                                pair["smaller_margin_on_disagreements"].extend(
                                    np.minimum(margins[first], margins[second])[different].tolist()
                                )
                                cross[tolerance]["pairwise_comparisons"] += n
                                cross[tolerance]["pairwise_disagreements"] += changed
                                cross[tolerance]["per_fit"].append({
                                    "dataset": study, "batch": batch, "panel": panel,
                                    "components": count, "arm": arm,
                                    "first": first, "second": second,
                                    "query_cells": n, "disagreements": changed,
                                })
    for tolerance in TOLERANCES:
        check(cross[tolerance]["pairwise_comparisons"] == 72000,
              f"{tolerance}: expected 72,000 pairwise comparisons")
        check(cross[tolerance]["unanimous_cell_contexts"] +
              cross[tolerance]["nonunanimous_cell_contexts"] == 24000,
              f"{tolerance}: expected 24,000 cell contexts")
        for pair in cross[tolerance]["pairs"].values():
            pair["smaller_margin_on_disagreements"] = summarize_margins(
                pair["smaller_margin_on_disagreements"]
            )
    base = cross["default_tolerance"]["pairwise_disagreements"]
    strict = cross["stricter_tolerance"]["pairwise_disagreements"]
    direction = "decreased" if strict < base else "increased" if strict > base else "unchanged"
    iteration_summary = {}
    for algorithm in ALGORITHMS:
        iteration_summary[algorithm] = {}
        for tolerance in TOLERANCES:
            values = np.asarray(iteration_values[algorithm][tolerance])
            check(len(values) == 120, "Expected 120 iterations per algorithm and tolerance")
            iteration_summary[algorithm][tolerance] = {
                "warnings": warning_counts[algorithm][tolerance],
                "minimum": int(values.min()), "median": float(np.median(values)),
                "maximum": int(values.max()), "values": values.tolist(),
            }
    return {
        "default_to_stricter_per_fit": tolerance_changes,
        "default_to_stricter_changed_predictions": tolerance_totals,
        "cross_path": cross,
        "strict_tolerance_cross_path_disagreement_change": direction,
        "iteration_summary": iteration_summary,
    }


def score_study(study: str, source_path: Path, data: dict) -> dict:
    with h5py.File(source_path, "r") as source:
        truth_all = FEATURE.labels(source["obs/cell_type"])
    batches = data["batches"]
    folds = []
    for batch in sorted(set(batches)):
        query = batches == batch
        truth = truth_all[query]
        for panel in PANELS:
            for count in COMPONENT_COUNTS:
                for algorithm in ALGORITHMS:
                    tolerance_reports = {}
                    for tolerance in TOLERANCES:
                        guesses = {
                            arm: data["predictions"][
                                batch, panel, count, tolerance, arm, algorithm
                            ] for arm in ARMS
                        }
                        fixed_universe = set(map(str, truth)) | set(map(str, guesses[ARMS[0]])) | set(
                            map(str, guesses[ARMS[1]]))
                        scores = {}
                        for arm, values in guesses.items():
                            hits = sum(a == b for a, b in zip(truth, values, strict=True))
                            official_universe = set(map(str, truth)) | set(map(str, values))
                            key = (batch, panel, count, tolerance, arm, algorithm)
                            scores[arm] = {
                                "accuracy": float(Fraction(hits, len(truth))),
                                "official_f1_macro": float(FEATURE.f1_for_universe(
                                    truth, values, official_universe)),
                                "fixed_f1_macro": float(FEATURE.f1_for_universe(
                                    truth, values, fixed_universe)),
                                "official_class_count": len(official_universe),
                                "fixed_class_count": len(fixed_universe),
                                "convergence_warning": data["warnings"][key],
                                "n_iter": data["iterations"][key],
                            }
                        tolerance_reports[tolerance] = {
                            "arms": scores,
                            "training_minus_all": {
                                metric: scores["training_cells"][metric] - scores["all_cells"][metric]
                                for metric in METRICS
                            },
                        }
                    folds.append({
                        "dataset": study, "batch": batch, "panel": panel,
                        "components": count, "algorithm": algorithm,
                        "query_cells": int(query.sum()), "tolerances": tolerance_reports,
                    })
    means = {}
    sign_comparisons = {}
    retained_by_algorithm = {algorithm: 0 for algorithm in ALGORITHMS}
    for algorithm in ALGORITHMS:
        means[algorithm] = {}
        sign_comparisons[algorithm] = {}
        for panel in PANELS:
            means[algorithm][panel] = {}
            sign_comparisons[algorithm][panel] = {}
            for count in COMPONENT_COUNTS:
                selected = [row for row in folds if row["algorithm"] == algorithm and
                            row["panel"] == panel and row["components"] == count]
                check(len(selected) == 3, f"Missing fold: {study}/{algorithm}/{panel}/{count}")
                means[algorithm][panel][str(count)] = {
                    tolerance: {
                        metric: math.fsum(row["tolerances"][tolerance]["training_minus_all"][metric]
                                          for row in selected) / 3
                        for metric in METRICS
                    } for tolerance in TOLERANCES
                }
                sign_comparisons[algorithm][panel][str(count)] = {}
                for metric in PRIMARY_METRICS:
                    base = means[algorithm][panel][str(count)]["default_tolerance"][metric]
                    strict = means[algorithm][panel][str(count)]["stricter_tolerance"][metric]
                    retained = int(np.sign(base)) == int(np.sign(strict))
                    retained_by_algorithm[algorithm] += int(retained)
                    sign_comparisons[algorithm][panel][str(count)][metric] = {
                        "default_tolerance_sign": int(np.sign(base)),
                        "stricter_tolerance_sign": int(np.sign(strict)),
                        "retained": retained,
                        "stricter_minus_default_mean": strict - base,
                    }
    return {
        "folds": folds, "equal_batch_means": means,
        "sign_comparisons": sign_comparisons,
        "retained_signs_by_algorithm": retained_by_algorithm,
        "retained_signs_total": sum(retained_by_algorithm.values()),
        "total_sign_comparisons": (
            len(ALGORITHMS) * len(PANELS) * len(COMPONENT_COUNTS) * len(PRIMARY_METRICS)
        ),
    }


def prediction_bytes(rows: list[dict]) -> bytes:
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return gzip.compress(stream.getvalue().encode(), mtime=0)


def summary_bytes(results: dict) -> bytes:
    rows = []
    for study, report in results["datasets"].items():
        for algorithm, panels in report["equal_batch_means"].items():
            for panel, counts in panels.items():
                for count, tolerances in counts.items():
                    for tolerance, metrics in tolerances.items():
                        rows.append({
                            "dataset": study, "algorithm": algorithm, "panel": panel,
                            "components": count, "tolerance": tolerance, **metrics,
                        })
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue().encode()


def render_json(data: dict) -> bytes:
    return (json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def write_or_verify(path: Path, payload: bytes, verify: bool) -> None:
    if verify:
        check(path.is_file() and path.read_bytes() == payload,
              f"Forged or stale existing output: {path.name}")
    else:
        path.write_bytes(payload)


def write_or_verify_parts(directory: Path, payload: bytes, verify: bool) -> list[str]:
    parts = [payload[start:start + PREDICTION_PART_BYTES]
             for start in range(0, len(payload), PREDICTION_PART_BYTES)]
    names = [f"part-{index:03d}.bin" for index in range(len(parts))]
    directory.mkdir(parents=True, exist_ok=True)
    existing = sorted(path.name for path in directory.iterdir() if path.is_file())
    if existing:
        check(existing == names, "Unexpected prediction archive part inventory")
    for name, part in zip(names, parts, strict=True):
        write_or_verify(directory / name, part, verify)
    check(b"".join((directory / name).read_bytes() for name in names) == payload,
          "Prediction archive parts do not reconstruct the registered gzip")
    return names


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--human-input", type=Path, required=True)
    parser.add_argument("--mouse-input", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=HERE)
    parser.add_argument("--verify-existing", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    validate_registration(ALGORITHMS, TOLERANCES)
    COMPONENT.validate_component_grid(COMPONENT_COUNTS)
    sources = {"human_immune": args.human_input,
               "mouse_pancreatic_islet": args.mouse_input}
    scipy_anchor = load_scipy_anchor(CONVERGENCE_DIR / "predictions.csv.gz")
    alternate_anchor = load_alternate_anchor(
        CONVERGENCE_DIR / "independent-review-work" / "alternate-decomposition-check.json"
    )
    predicted_all = {}
    rows = []
    for study, source in sources.items():
        predicted_all[study], study_rows = predict_study(
            study, source, scipy_anchor, alternate_anchor
        )
        rows.extend(study_rows)
    check(len(rows) == 144000, "Expected 144,000 prediction rows")
    prediction_payload = prediction_bytes(rows)
    prediction_parts = write_or_verify_parts(
        args.output / "prediction-parts", prediction_payload, args.verify_existing
    )
    results = {
        "predeclaration_commit": "34df480ca8a90b47a62c6f2ed23188300a2acd4d",
        "parent_commit": "b628df40c4099f89c236a4cd8ca1e0b48152866d",
        "task_commit": "f37b6048a071ee81280b05e4b5c582903fa6287b",
        "max_iter": 5000, "tolerances": TOLERANCES,
        "algorithms": list(ALGORITHMS), "component_counts": list(COMPONENT_COUNTS),
        "prediction_archive": {
            "sha256": hashlib.sha256(prediction_payload).hexdigest(),
            "bytes": len(prediction_payload), "part_bytes": PREDICTION_PART_BYTES,
            "parts": prediction_parts,
        },
        "inputs": {study: {"sha256": spec["sha256"], "dataset_id": spec["dataset_id"]}
                   for study, spec in STUDIES.items()},
        "software": {
            "python": platform.python_version(), "numpy": np.__version__,
            "scipy": scipy.__version__, "scikit_learn": sklearn.__version__,
            "h5py": h5py.__version__, "threadpoolctl": threadpoolctl.__version__,
            "blas_threads": 1,
        },
        "prediction_diagnostics": prediction_diagnostics(predicted_all),
        "datasets": {},
    }
    for study, source in sources.items():
        results["datasets"][study] = score_study(study, source, predicted_all[study])
    results["sign_summary"] = {
        "retained_by_algorithm": {
            algorithm: sum(results["datasets"][study]["retained_signs_by_algorithm"][algorithm]
                           for study in sources)
            for algorithm in ALGORITHMS
        },
        "retained_total": sum(
            results["datasets"][study]["retained_signs_total"] for study in sources
        ),
        "total_comparisons": sum(
            results["datasets"][study]["total_sign_comparisons"] for study in sources
        ),
    }
    write_or_verify(args.output / "results.json", render_json(results), args.verify_existing)
    write_or_verify(args.output / "summary.csv", summary_bytes(results), args.verify_existing)
    action = "Verified" if args.verify_existing else "Wrote"
    print(f"{action} 144,000 predictions across 720 Logistic Regression fits")
    print("All frozen default-tolerance prediction anchors match")
    print(f"Prediction gzip SHA-256 {hashlib.sha256(prediction_payload).hexdigest()} "
          f"across {len(prediction_parts)} parts")


if __name__ == "__main__":
    with threadpool_limits(limits=1, user_api="blas"):
        main()
