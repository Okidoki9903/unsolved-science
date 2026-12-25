#!/usr/bin/env python3
"""Independently verify a completed batch-integrity campaign, entirely offline.

Example after running the published reproduction:
  python verify_campaign.py --work-dir /tmp/batch-run --input /tmp/dataset.h5ad

The work directory must retain the full split H5AD files and derived inputs.
This verifier does not import the campaign runner or scikit-learn metrics.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import random

import anndata as ad
import numpy as np
import pandas as pd
from scipy import sparse

DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
CASES = (
    ("canonical_123", "canonical", 123, 1),
    ("canonical_9", "canonical", 9, 1),
    ("padded_9", "padded", 9, 1),
    ("plain_123", "plain", 123, 1),
    ("zero", "canonical", 123, 0),
    ("all", "canonical", 123, 3),
    ("missing", "missing", 123, 1),
)


def checksum(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def dense(x):
    return x.toarray() if sparse.issparse(x) else np.asarray(x)


def assert_matrix_equal(left, right):
    assert np.array_equal(dense(left), dense(right))


def manual_scores(truth, predictions):
    labels = sorted(set(truth) | set(predictions))
    supports = Counter(truth)
    predicted = Counter(predictions)
    true_positives = Counter(t for t, p in zip(truth, predictions) if t == p)
    f1s, counts = {}, {}
    for label in labels:
        tp = true_positives[label]
        fp, fn = predicted[label] - tp, supports[label] - tp
        denominator = 2 * tp + fp + fn
        f1s[label] = 2 * tp / denominator if denominator else 0.0
        counts[label] = {"tp": tp, "fp": fp, "fn": fn, "support": supports[label]}
    correct, n = sum(true_positives.values()), len(truth)
    total_fp = sum(x["fp"] for x in counts.values())
    total_fn = sum(x["fn"] for x in counts.values())
    return {
        "accuracy": correct / n,
        "f1_macro": math.fsum(f1s.values()) / len(labels),
        "f1_micro": 2 * correct / (2 * correct + total_fp + total_fn),
        "f1_weighted": math.fsum(supports[x] * f1s[x] for x in labels) / n,
    }, counts, correct


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", required=True, type=Path)
    parser.add_argument("--input", required=True, type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    work, results = args.work_dir.resolve(), args.work_dir.resolve() / "results"
    assert read(results / "verification.json")["completed"] is True
    assert checksum(args.input) == DATA_SHA
    canonical = ad.read_h5ad(args.input)
    assert canonical.shape == (600, 1500)
    assert canonical.obs_names.is_unique and canonical.var_names.is_unique
    assert canonical.obs.batch.cat.categories.tolist() == ["A29", "A31", "A35"]

    data = {"canonical": canonical}
    provenance = read(results / "dataset.json")
    for name in ("padded", "plain", "missing"):
        path = work / (name + ".h5ad")
        assert checksum(path) == provenance["variants"][name]["sha256"]
        obj = data[name] = ad.read_h5ad(path)
        pd.testing.assert_frame_equal(obj.obs.drop(columns="batch"), canonical.obs.drop(columns="batch"))
        pd.testing.assert_frame_equal(obj.var, canonical.var)
        for slot in ("layers", "obsm", "obsp", "varm", "varp"):
            assert set(getattr(obj, slot)) == set(getattr(canonical, slot))
            for key in getattr(canonical, slot):
                assert_matrix_equal(getattr(obj, slot)[key], getattr(canonical, slot)[key])
        np.testing.assert_equal(dict(obj.uns), dict(canonical.uns))
        if name != "missing":
            assert obj.obs.batch.tolist() == canonical.obs.batch.tolist()
        else:
            assert pd.isna(obj.obs.batch.iloc[0])
            assert obj.obs.batch.iloc[1:].tolist() == canonical.obs.batch.iloc[1:].tolist()
    assert data["padded"].obs.batch.cat.categories.tolist() == ["A29", "A31", "A35", "__UNUSED_BATCH__"]
    assert data["plain"].obs.batch.dtype == object

    commands = read(results / "commands.json")
    assert len(commands) == 34
    assert all(x["exit_code"] == x["expected_exit_code"] for x in commands)
    assert sum(x["exit_code"] != 0 for x in commands) == 5
    commands_by_name = {x["name"]: x for x in commands}
    command_order = {x["name"]: i for i, x in enumerate(commands)}
    prediction_names = [v + "_" + m for v in ("original", "candidate")
                        for m in ("logistic_regression", "knn")]
    assert max(command_order[x] for x in prediction_names) < min(
        command_order[x + "_" + metric] for x in prediction_names for metric in ("accuracy", "f1"))

    reports, recorded_outcomes = read(results / "split_reports.json"), read(results / "outcomes.json")
    assert len(recorded_outcomes) == 14
    outcomes = {(x["variant"], x["case"]): x for x in recorded_outcomes}
    split_details = []
    for variant in ("original", "candidate"):
        for case, source, seed, k in CASES:
            key, input_data = variant + "_" + case, data[source]
            folder = work / "splits" / variant / case
            failed = (variant == "original" and case == "plain_123") or (
                variant == "candidate" and case in ("zero", "all", "missing"))
            assert commands_by_name[key]["exit_code"] == int(failed)
            assert outcomes[variant, case]["exit_code"] == int(failed)
            files = {part: folder / (part + ".h5ad") for part in ("train", "test", "solution")}
            if failed:
                assert not any(path.exists() for path in files.values())
                split_details.append({"case": key, "rejected_without_outputs": True})
                continue
            # An independently specified draw from each protocol's eligible groups.
            population = (input_data.obs.batch.cat.categories.tolist()
                          if variant == "original" else ["A29", "A31", "A35"])
            selected = random.Random(seed).sample(population, k)
            expected_test = np.array([x in selected for x in input_data.obs.batch], dtype=bool)
            expected_ids = {
                "train": input_data.obs_names[~expected_test].tolist(),
                "test": input_data.obs_names[expected_test].tolist(),
                "solution": input_data.obs_names[expected_test].tolist(),
            }
            output_objects = {}
            for part, path in files.items():
                obj = output_objects[part] = ad.read_h5ad(path)
                assert obj.obs_names.tolist() == expected_ids[part]
                report = reports[key]["parts"][part]
                assert report["cell_ids"] == expected_ids[part]
                assert report["file_sha256"] == checksum(path)
                assert report["n_cells"] == len(expected_ids[part])
                assert obj.var_names.equals(canonical.var_names)
                pd.testing.assert_frame_equal(obj.var, canonical.var[obj.var.columns])
                rows = canonical.obs_names.get_indexer(obj.obs_names)
                for field in ("counts", "normalized"):
                    assert_matrix_equal(obj.layers[field], canonical.layers[field][rows])
                assert_matrix_equal(obj.obsm["X_pca"], canonical.obsm["X_pca"][rows])
                pd.testing.assert_series_equal(obj.obs.batch, input_data.obs.batch.loc[obj.obs_names],
                                               check_categorical=False, check_dtype=False)
                if part == "test":
                    assert obj.obs.columns.tolist() == ["batch"]
                else:
                    assert obj.obs.label.astype(str).tolist() == canonical.obs.cell_type.loc[obj.obs_names].astype(str).tolist()
            train, test, solution = (output_objects[x] for x in ("train", "test", "solution"))
            supports = {"train": Counter(train.obs.label.astype(str)), "query": Counter(solution.obs.label.astype(str))}
            expected_support = {label: {p: supports[p][label] for p in supports}
                                for label in sorted(set(supports["train"]) | set(supports["query"]))}
            assert reports[key]["label_support"] == expected_support
            assert reports[key]["unseen_query_labels"] == sorted(set(supports["query"]) - set(supports["train"]))
            assert set(train.obs_names).isdisjoint(test.obs_names)
            assert set(train.obs_names) | set(test.obs_names) == set(canonical.obs_names)
            if variant == "candidate":
                assert min(train.n_obs, test.n_obs) > 0
            split_details.append({"case": key, "train_cells": train.n_obs, "test_cells": test.n_obs,
                                  "selected_batches": selected})

    metrics_rows = {(r["variant"], r["method"]): r for r in read(results / "metrics.json")}
    metric_checks, predictions = [], {}
    truth_ids = canonical.obs_names[canonical.obs.batch == "A29"]
    truth = canonical.obs.cell_type.loc[truth_ids].astype(str).tolist()
    training_vocabulary = set(canonical.obs.cell_type.loc[~canonical.obs_names.isin(truth_ids)].astype(str))
    for variant in ("original", "candidate"):
        for method in ("logistic_regression", "knn"):
            stem = variant + "_" + method
            pred_file = results / (stem + "_prediction.h5ad")
            pred = ad.read_h5ad(pred_file)
            assert pred.obs_names.equals(truth_ids)
            labels = pred.obs.label_pred.astype(str).tolist()
            assert set(labels) <= training_vocabulary
            predictions[variant, method] = labels
            scores, counts, correct = manual_scores(truth, labels)
            # Cell IDs are opaque strings even when their text is all digits.
            csv_rows = pd.read_csv(results / (stem + "_predictions.csv"), dtype=str, keep_default_na=False)
            assert csv_rows.cell_id.tolist() == truth_ids.tolist()
            assert csv_rows.truth.tolist() == truth
            assert csv_rows.prediction.tolist() == labels
            for metric_component in ("accuracy", "f1"):
                raw = ad.read_h5ad(results / (stem + "_" + metric_component + ".h5ad"))
                assert raw.uns["method_id"] == method
                assert raw.uns["dataset_id"] == canonical.uns["dataset_id"]
                for name, value in zip(np.atleast_1d(raw.uns["metric_ids"]), np.atleast_1d(raw.uns["metric_values"])):
                    assert abs(scores[str(name)] - float(value)) <= 2e-15
                    assert abs(scores[str(name)] - metrics_rows[variant, method][str(name)]) <= 2e-15
            for field in ("wall_seconds", "max_rss_kib"):
                assert metrics_rows[variant, method][field] == commands_by_name[stem][field]
            metric_checks.append({"variant": variant, "method": method, "n_query": len(truth),
                                  "correct": correct, "scores": scores, "class_counts": counts,
                                  "prediction_sha256": checksum(pred_file)})
    for method in ("logistic_regression", "knn"):
        assert predictions["original", method] == predictions["candidate", method]
    result = {"passed": True, "official_cases_reconstructed": len(split_details),
              "full_split_h5ad_checked": 30, "prediction_h5ad_checked": 4,
              "official_metric_values_checked": 16, "manual_score_tolerance": 2e-15,
              "split_details": split_details, "metric_checks": metric_checks,
              "scope": "Independent offline verification of completed outputs; no biological-generalization claim"}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("split_details", "metric_checks")}, indent=2))


if __name__ == "__main__":
    main()
