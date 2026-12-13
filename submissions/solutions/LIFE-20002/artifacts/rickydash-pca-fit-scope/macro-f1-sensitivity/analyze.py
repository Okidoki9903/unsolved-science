"""Audit the class universe used for macro-F1 in the frozen PCA-scope study."""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import tarfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

import h5py
import numpy as np
import sklearn
from sklearn.metrics import f1_score


METHODS = ("logistic_regression", "knn")
ARMS = ("all_cells", "training_cells")
STUDIES = {
    "human_immune": {
        "dataset_id": "cxg_immune_cell_atlas_subsample",
        "sha256": "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c",
    },
    "mouse_pancreatic_islet": {
        "dataset_id": "cxg_mouse_pancreas_atlas_subsample",
        "sha256": "a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e",
    },
}
EVIDENCE_SHA256 = {
    "human_immune": {
        "predictions.csv.gz": "fbc891c76da165e4e52e76552f3839f20e278f4dcaaa6cf72c1c09662ca4feb2",
        "results.json": "98fd5d465f7ec135a491bcac75831f1434b9603137f09d4b27b396a357449eb7",
        "raw-evidence.tar.gz": "837c3a487f3e3ce26a679ae56090b5362abf86c595fc15b007921ad0109a1f54",
    },
    "mouse_pancreatic_islet": {
        "predictions.csv.gz": "2f7ea799df54818d11b4338db424b7435e6b0608d23d2650edea8641469b899c",
        "results.json": "c1727febf02ed11a6dca3d9849f5a0644f2acf3f24b6a5f5b07c60fdcfb069e9",
        "raw-evidence.tar.gz": "dcc6f265b7f4423d240201199536a5df52f0494d7e7edd89ef9d7dfebe231cde",
    },
}


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def labels(column: h5py.Dataset | h5py.Group) -> np.ndarray:
    if isinstance(column, h5py.Group):
        codes = column["codes"][:]
        check(np.all(codes >= 0), "Missing category code")
        return column["categories"].asstr()[:][codes]
    return column.asstr()[:]


def fraction_record(value: Fraction) -> dict[str, int | float]:
    return {
        "numerator": value.numerator,
        "denominator": value.denominator,
        "value": float(value),
    }


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def validate_evidence_identity(study: str, evidence: Path) -> None:
    for name, expected in EVIDENCE_SHA256[study].items():
        check(file_sha256(evidence / name) == expected, f"{study}: {name} SHA-256 mismatch")


def class_counts(truth: list[str], prediction: list[str], universe: list[str]) -> list[dict]:
    actual = Counter(truth)
    predicted = Counter(prediction)
    hits = Counter(a for a, p in zip(truth, prediction, strict=True) if a == p)
    rows = []
    for label in universe:
        tp = hits[label]
        fp = predicted[label] - tp
        fn = actual[label] - tp
        denominator = 2 * tp + fp + fn
        f1 = Fraction(2 * tp, denominator) if denominator else Fraction(0)
        rows.append({
            "label": label,
            "tp": tp,
            "fp": fp,
            "fn": fn,
            "support": actual[label],
            "f1": f1,
        })
    return rows


def macro_f1(truth: list[str], prediction: list[str], universe: list[str]) -> tuple[Fraction, list[dict]]:
    check(bool(universe), "Macro-F1 class universe is empty")
    rows = class_counts(truth, prediction, universe)
    exact = sum((row["f1"] for row in rows), Fraction(0)) / len(rows)
    sklearn_value = f1_score(
        truth,
        prediction,
        labels=universe,
        average="macro",
        zero_division=0,
    )
    check(math.isclose(float(exact), sklearn_value, abs_tol=1e-12, rel_tol=0),
          "Exact and scikit-learn macro-F1 differ")
    return exact, rows


def read_rows(evidence: Path) -> list[dict[str, str]]:
    with gzip.open(evidence / "predictions.csv.gz", "rt", newline="") as stream:
        rows = list(csv.DictReader(stream))
    check(len(rows) == 600, f"{evidence}: expected 600 prediction rows")
    ids = [row["cell_id"] for row in rows]
    validate_unique_cells(ids, str(evidence))
    check(len({row["batch"] for row in rows}) == 3, f"{evidence}: expected three batches")
    for arm in ARMS:
        for method in METHODS:
            check(all(row.get(f"{arm}_{method}") for row in rows),
                  f"{evidence}: missing {arm}/{method} prediction")
    return rows


def validate_unique_cells(ids: list[str], context: str) -> None:
    check(len(ids) == len(set(ids)), f"{context}: duplicate cell ID")


def validate_source_rows(
    rows: list[dict[str, str]], ids: list[str], batches: list[str], truth: list[str], context: str
) -> None:
    by_id = {row["cell_id"]: row for row in rows}
    check(len(by_id) == len(rows), f"{context}: duplicate cell ID")
    check(set(by_id) == set(ids), f"{context}: prediction CSV has missing or extra cells")
    for cell_id, batch, label in zip(ids, batches, truth, strict=True):
        check(by_id[cell_id]["batch"] == batch, f"{context}/{cell_id}: batch differs from source")
        check(by_id[cell_id]["truth"] == label, f"{context}/{cell_id}: truth differs from source")


def validate_raw_prediction(
    raw_ids: list[str], raw_prediction: list[str], rows: list[dict[str, str]], column: str, context: str
) -> None:
    cell_ids = [row["cell_id"] for row in rows]
    prediction = [row[column] for row in rows]
    check(raw_ids == cell_ids, f"{context}: raw cell order differs")
    check(raw_prediction == prediction, f"{context}: raw predictions differ")


def validate_published_macro(exact: Fraction, observed: float, context: str) -> None:
    check(math.isclose(float(exact), observed, abs_tol=1e-12, rel_tol=0),
          f"{context}: published macro-F1 differs from counts")


def validate_primary_universe(
    universe: list[str], truth: list[str], all_cells: list[str], training_cells: list[str], context: str
) -> None:
    expected = set(truth) | set(all_cells) | set(training_cells)
    check(len(universe) == len(set(universe)) and set(universe) == expected,
          f"{context}: primary universe omits or adds a class")


def validate_source(study: str, source_path: Path, rows: list[dict[str, str]]) -> tuple[str, list[str]]:
    spec = STUDIES[study]
    with source_path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    check(digest == spec["sha256"], f"{study}: source SHA-256 mismatch")
    with h5py.File(source_path, "r") as source:
        check(source["uns/dataset_id"].asstr()[()] == spec["dataset_id"],
              f"{study}: dataset ID mismatch")
        obs = source["obs"]
        ids = obs[obs.attrs["_index"]].asstr()[:].tolist()
        batches = labels(obs["batch"]).tolist()
        truth = labels(obs["cell_type"]).tolist()
    check(len(ids) == 600 and len(set(ids)) == 600, f"{study}: unexpected source cells")
    validate_source_rows(rows, ids, batches, truth, study)
    return spec["dataset_id"], sorted(set(truth))


def archived_h5ad(archive: tarfile.TarFile, path: str) -> h5py.File:
    member = archive.extractfile(path)
    check(member is not None, f"Archive member is missing: {path}")
    return h5py.File(io.BytesIO(member.read()), "r")


def validate_raw_and_results(
    study: str,
    evidence: Path,
    rows: list[dict[str, str]],
    dataset_id: str,
) -> dict[tuple[str, str, str], dict]:
    report = json.loads((evidence / "results.json").read_text())
    published = {(r["batch"], r["arm"], r["method"]): r for r in report["arms"]}
    expected = {(b, a, m) for b in {row["batch"] for row in rows} for a in ARMS for m in METHODS}
    check(expected <= published.keys(), f"{study}: published arms are incomplete")
    by_batch = {}
    for row in rows:
        by_batch.setdefault(row["batch"], []).append(row)
    with tarfile.open(evidence / "raw-evidence.tar.gz", "r:gz") as archive:
        members = {m.name for m in archive if m.isfile() and m.name.endswith(".h5ad")}
        check(len(members) == 54, f"{study}: expected 54 archived prediction/score H5ADs")
        for batch, arm, method in sorted(expected):
            batch_rows = by_batch[batch]
            cell_ids = [row["cell_id"] for row in batch_rows]
            truth = [row["truth"] for row in batch_rows]
            prediction = [row[f"{arm}_{method}"] for row in batch_rows]
            base = f"{batch}/{arm}/{method}"
            with archived_h5ad(archive, base + ".h5ad") as raw:
                obs = raw["obs"]
                raw_ids = obs[obs.attrs["_index"]].asstr()[:].tolist()
                raw_prediction = labels(obs["label_pred"]).tolist()
                validate_raw_prediction(raw_ids, raw_prediction, batch_rows, f"{arm}_{method}",
                                        f"{study}/{base}")
                check(raw["uns/dataset_id"].asstr()[()] == dataset_id,
                      f"{study}/{base}: raw dataset metadata differs")
            official_universe = sorted(set(truth) | set(prediction))
            official, _ = macro_f1(truth, prediction, official_universe)
            published_value = published[(batch, arm, method)]["f1_macro"]
            validate_published_macro(official, published_value, f"{study}/{base}")
            with archived_h5ad(archive, base + "_f1.h5ad") as raw:
                metric_ids = np.atleast_1d(raw["uns/metric_ids"].asstr()[()]).tolist()
                metric_values = np.atleast_1d(raw["uns/metric_values"][()]).tolist()
                values = dict(zip(metric_ids, metric_values, strict=True))
                check("f1_macro" in values and math.isclose(float(official), values["f1_macro"],
                                                              abs_tol=1e-12, rel_tol=0),
                      f"{study}/{base}: raw macro-F1 differs from counts")
    return published


def analyze_study(study: str, evidence: Path, source_path: Path) -> tuple[dict, list[dict]]:
    validate_evidence_identity(study, evidence)
    rows = read_rows(evidence)
    dataset_id, dataset_truth_universe = validate_source(study, source_path, rows)
    published = validate_raw_and_results(study, evidence, rows, dataset_id)
    by_batch = {}
    for row in rows:
        by_batch.setdefault(row["batch"], []).append(row)
    pairs, all_per_class = [], []
    for batch in sorted(by_batch):
        batch_rows = by_batch[batch]
        truth = [row["truth"] for row in batch_rows]
        truth_set = set(truth)
        for method in METHODS:
            predictions = {
                arm: [row[f"{arm}_{method}"] for row in batch_rows]
                for arm in ARMS
            }
            prediction_sets = {arm: set(values) for arm, values in predictions.items()}
            official_universes = {arm: sorted(truth_set | prediction_sets[arm]) for arm in ARMS}
            primary_universe = sorted(truth_set | prediction_sets["all_cells"] |
                                      prediction_sets["training_cells"])
            validate_primary_universe(primary_universe, truth, predictions["all_cells"],
                                      predictions["training_cells"], f"{study}/{batch}/{method}")
            scores = {"official": {}, "primary_fixed": {}, "dataset_truth_fixed": {}}
            primary_rows = {}
            for arm in ARMS:
                official, _ = macro_f1(truth, predictions[arm], official_universes[arm])
                primary, primary_counts = macro_f1(truth, predictions[arm], primary_universe)
                dataset_fixed, _ = macro_f1(truth, predictions[arm], dataset_truth_universe)
                scores["official"][arm] = official
                scores["primary_fixed"][arm] = primary
                scores["dataset_truth_fixed"][arm] = dataset_fixed
                primary_rows[arm] = primary_counts
                validate_published_macro(official, published[(batch, arm, method)]["f1_macro"],
                                         f"{study}/{batch}/{arm}/{method}")
                for row in primary_counts:
                    all_per_class.append({
                        "dataset": study,
                        "batch": batch,
                        "method": method,
                        "arm": arm,
                        **row,
                    })
            deltas = {
                name: values["training_cells"] - values["all_cells"]
                for name, values in scores.items()
            }
            pair = {
                "batch": batch,
                "method": method,
                "query_cells": len(truth),
                "set_sizes": {
                    "truth": len(truth_set),
                    "all_cells_predictions": len(prediction_sets["all_cells"]),
                    "training_cells_predictions": len(prediction_sets["training_cells"]),
                    "all_cells_official": len(official_universes["all_cells"]),
                    "training_cells_official": len(official_universes["training_cells"]),
                    "primary_fixed": len(primary_universe),
                    "dataset_truth_fixed": len(dataset_truth_universe),
                },
                "labels_only_in_all_cells_official": sorted(
                    set(official_universes["all_cells"]) - set(official_universes["training_cells"])
                ),
                "labels_only_in_training_cells_official": sorted(
                    set(official_universes["training_cells"]) - set(official_universes["all_cells"])
                ),
                "scores": {
                    name: {
                        "all_cells": fraction_record(values["all_cells"]),
                        "training_cells": fraction_record(values["training_cells"]),
                        "delta": fraction_record(deltas[name]),
                    }
                    for name, values in scores.items()
                },
                "class_set_component": fraction_record(
                    deltas["official"] - deltas["primary_fixed"]
                ),
            }
            pairs.append(pair)
    means = {}
    for method in METHODS:
        selected = [pair for pair in pairs if pair["method"] == method]
        means[method] = {}
        for name in ("official", "primary_fixed", "dataset_truth_fixed"):
            values = [Fraction(pair["scores"][name]["delta"]["numerator"],
                               pair["scores"][name]["delta"]["denominator"])
                      for pair in selected]
            means[method][name] = fraction_record(sum(values, Fraction(0)) / len(values))
        components = [Fraction(pair["class_set_component"]["numerator"],
                               pair["class_set_component"]["denominator"])
                      for pair in selected]
        means[method]["class_set_component"] = fraction_record(
            sum(components, Fraction(0)) / len(components)
        )
    return {
        "dataset_id": dataset_id,
        "source_sha256": STUDIES[study]["sha256"],
        "dataset_truth_universe": dataset_truth_universe,
        "pairs": pairs,
        "equal_batch_means": means,
    }, all_per_class


def write_outputs(output: Path, results: dict, per_class: list[dict]) -> None:
    output.mkdir(parents=True, exist_ok=True)
    (output / "results.json").write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    with (output / "per-class.csv").open("w", newline="") as stream:
        fields = ["dataset", "batch", "method", "arm", "label", "tp", "fp", "fn",
                  "support", "f1_numerator", "f1_denominator", "f1"]
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        for row in per_class:
            f1 = row["f1"]
            writer.writerow({
                **{k: row[k] for k in fields[:9]},
                "f1_numerator": f1.numerator,
                "f1_denominator": f1.denominator,
                "f1": format(float(f1), ".17g"),
            })
    with (output / "pairs.csv").open("w", newline="") as stream:
        fields = ["dataset", "batch", "method", "query_cells", "official_delta",
                  "primary_fixed_delta", "dataset_truth_fixed_delta", "class_set_component",
                  "all_official_classes", "training_official_classes", "primary_classes",
                  "dataset_truth_classes", "only_all", "only_training"]
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        for study, study_result in results["datasets"].items():
            for pair in study_result["pairs"]:
                sizes = pair["set_sizes"]
                writer.writerow({
                    "dataset": study,
                    "batch": pair["batch"],
                    "method": pair["method"],
                    "query_cells": pair["query_cells"],
                    "official_delta": format(pair["scores"]["official"]["delta"]["value"], ".17g"),
                    "primary_fixed_delta": format(pair["scores"]["primary_fixed"]["delta"]["value"], ".17g"),
                    "dataset_truth_fixed_delta": format(pair["scores"]["dataset_truth_fixed"]["delta"]["value"], ".17g"),
                    "class_set_component": format(pair["class_set_component"]["value"], ".17g"),
                    "all_official_classes": sizes["all_cells_official"],
                    "training_official_classes": sizes["training_cells_official"],
                    "primary_classes": sizes["primary_fixed"],
                    "dataset_truth_classes": sizes["dataset_truth_fixed"],
                    "only_all": "|".join(pair["labels_only_in_all_cells_official"]),
                    "only_training": "|".join(pair["labels_only_in_training_cells_official"]),
                })


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--human-input", type=Path, required=True)
    parser.add_argument("--mouse-input", type=Path, required=True)
    parser.add_argument("--artifact-root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    sources = {"human_immune": args.human_input, "mouse_pancreatic_islet": args.mouse_input}
    evidence = {"human_immune": args.artifact_root,
                "mouse_pancreatic_islet": args.artifact_root / "replication"}
    results = {
        "predeclared_after_commit": "6aaa252a6bf05bac311033a72c72e65200c1bc09",
        "predeclaration_commit": "3da7a21aa1e00a3767bfcfb15ce908e3c8e7fe02",
        "change_direction": "training_cells minus all_cells",
        "software": {
            "python": ".".join(map(str, __import__("sys").version_info[:3])),
            "h5py": h5py.__version__,
            "numpy": np.__version__,
            "scikit_learn": sklearn.__version__,
        },
        "datasets": {},
    }
    per_class = []
    for study in ("human_immune", "mouse_pancreatic_islet"):
        results["datasets"][study], rows = analyze_study(study, evidence[study], sources[study])
        per_class.extend(rows)
    write_outputs(args.output, results, per_class)
    print("Verified 1,200 source cells, 24 frozen arms and 24 raw score H5ADs")
    print("Wrote 12 pairwise sensitivities and 24 primary-universe per-class tables")


if __name__ == "__main__":
    main()
