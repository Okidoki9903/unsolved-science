#!/usr/bin/env python3
"""Independently audit a completed metric-input-pair campaign, without rerunning it.

Uses raw H5AD files and elementary confusion counts. Does not import the campaign
runner, task code, sklearn metrics, or its reported split/metric calculations.
Requires the pinned analysis dependencies in metric_input_pairs/requirements.txt.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import random
import subprocess

import anndata as ad
import numpy as np
import pandas as pd
from scipy import sparse


DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
METHODS = ("logistic_regression", "knn")
METRICS = {"accuracy": ("accuracy",), "f1": ("f1_macro", "f1_micro", "f1_weighted")}
CASES = (
    "duplicate_both", "duplicate_prediction", "reordered_prediction", "missing_prediction_cell",
    "empty_both", "empty_prediction", "wrong_dataset", "wrong_normalization",
    "missing_dataset", "missing_normalization",
)
OLD_REJECTS = {"duplicate_prediction", "reordered_prediction", "missing_prediction_cell", "empty_prediction"}
CANDIDATE_ERRORS = {
    "duplicate_both": "obs_names not unique in solution input",
    "duplicate_prediction": "obs_names not unique in prediction input",
    "reordered_prediction": "obs_names not the same in prediction and solution inputs",
    "missing_prediction_cell": "obs_names not the same in prediction and solution inputs",
    "empty_both": "solution input must contain at least one cell",
    "empty_prediction": "prediction input must contain at least one cell",
    "wrong_dataset": "dataset_id not the same in prediction and solution inputs",
    "wrong_normalization": "normalization_id not the same in prediction and solution inputs",
    "missing_dataset": "Missing required dataset_id in prediction .uns",
    "missing_normalization": "Missing required normalization_id in prediction .uns",
}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load(path):
    return json.loads(Path(path).read_text())


def plain_array(value):
    return value.toarray() if sparse.issparse(value) else np.asarray(value)


def equal_value(left, right):
    if isinstance(left, dict) or isinstance(right, dict):
        assert set(left) == set(right)
        for key in left:
            equal_value(left[key], right[key])
    elif left is None or right is None:
        assert left is None and right is None
    else:
        np.testing.assert_array_equal(plain_array(left), plain_array(right))


def equal_adata(actual, expected):
    """Compare all retained fields, allowing AnnData's string-to-category storage."""
    assert actual.shape == expected.shape
    assert actual.obs_names.equals(expected.obs_names)
    assert actual.var_names.equals(expected.var_names)
    for attr in ("obs", "var"):
        pd.testing.assert_frame_equal(getattr(actual, attr), getattr(expected, attr),
                                      check_dtype=False, check_categorical=False)
    equal_value(actual.X, expected.X)
    for attr in ("layers", "obsm", "varm", "obsp", "varp", "uns"):
        left, right = getattr(actual, attr), getattr(expected, attr)
        assert set(left) == set(right), attr
        for key in left:
            equal_value(left[key], right[key])
    assert actual.raw is None and expected.raw is None


def manual_scores(truth, prediction):
    """Observed-label union, matching official default F1 support semantics."""
    assert len(truth) == len(prediction)
    n = len(truth)
    labels = sorted(set(truth) | set(prediction))
    actual, predicted = Counter(truth), Counter(prediction)
    correct_by_label = Counter(t for t, p in zip(truth, prediction) if t == p)
    counts, per_label = {}, {}
    for label in labels:
        tp = correct_by_label[label]
        fp, fn = predicted[label] - tp, actual[label] - tp
        counts[label] = {"tp": tp, "fp": fp, "fn": fn, "support": actual[label]}
        per_label[label] = 2 * tp / (2 * tp + fp + fn)
    correct = sum(correct_by_label.values())
    # Empty-output conventions are checked explicitly, not silently normalized.
    values = {
        "accuracy": correct / n if n else math.nan,
        "f1_macro": math.fsum(per_label.values()) / len(labels) if labels else math.nan,
        "f1_micro": correct / n if n else 0.0,
        "f1_weighted": math.fsum(actual[k] * v for k, v in per_label.items()) / n if n else math.nan,
    }
    return values, {"n": n, "correct": correct, "counts": counts}


def close(actual, expected):
    if math.isnan(expected):
        assert math.isnan(actual), (actual, expected)
    else:
        assert math.isfinite(actual)
        assert math.isclose(actual, expected, rel_tol=0, abs_tol=2e-15), (actual, expected)


def finite_json(values):
    return {key: val if math.isfinite(val) else None for key, val in values.items()}


def audit(work):
    results = work / "results"
    marker = load(results / "verification.json")
    assert marker["completed"] is True
    assert digest(work / "dataset.h5ad") == DATA_SHA
    environment = load(results / "environment.json")
    assert (environment["task_base"], environment["common"], environment["core"]) == (TASK, COMMON, CORE)
    for relative, revision in (("original", TASK), ("candidate", TASK), ("original/common", COMMON),
                               ("candidate/common", COMMON), ("core", CORE)):
        assert subprocess.check_output(["git", "-C", str(work / relative), "rev-parse", "HEAD"], text=True).strip() == revision
    reviewed_hashes = load(results / "source_hashes.json")
    for variant, files in reviewed_hashes.items():
        for path, expected_hash in files.items():
            assert digest(work / variant / path) == expected_hash, (variant, path)
    # The numerical/encoding path must remain exactly the original source text.
    for metric in METRICS:
        texts = [(work / variant / f"src/metrics/{metric}/script.py").read_text()
                 for variant in ("original", "candidate")]
        assert texts[0].split('print("Encode labels", flush=True)', 1)[1] == texts[1].split('print("Encode labels", flush=True)', 1)[1]

    data = ad.read_h5ad(work / "dataset.h5ad")
    assert data.shape == (600, 1500)
    categories = data.obs["batch"].cat.categories.tolist()
    held_out = random.Random(123).sample(categories, 1)
    is_query = data.obs["batch"].isin(held_out).to_numpy()
    splits = {part: ad.read_h5ad(work / f"split/{part}.h5ad") for part in ("train", "test", "solution")}
    assert (splits["train"].n_obs, splits["test"].n_obs, splits["solution"].n_obs) == (344, 256, 256)
    for part, output in splits.items():
        expected = data[~is_query if part == "train" else is_query]
        assert output.obs_names.is_unique and output.obs_names.equals(expected.obs_names)
        assert output.var_names.equals(data.var_names)
        for column in output.obs:
            original = "cell_type" if column == "label" else column
            assert output.obs[column].astype(str).tolist() == expected.obs[original].astype(str).tolist()
        pd.testing.assert_frame_equal(output.var, data.var[output.var.columns], check_dtype=False, check_categorical=False)
        for layer in ("counts", "normalized"):
            equal_value(output.layers[layer], expected.layers[layer])
        equal_value(output.obsm["X_pca"], expected.obsm["X_pca"])
        for key in output.uns:
            equal_value(output.uns[key], data.uns[key])
    assert "label" not in splits["test"].obs and "cell_type" not in splits["test"].obs
    assert set(splits["train"].obs_names).isdisjoint(splits["test"].obs_names)
    assert set(splits["train"].obs_names) | set(splits["test"].obs_names) == set(data.obs_names)

    truth = splits["solution"]
    support_train = Counter(splits["train"].obs["label"].astype(str))
    support_test = Counter(truth.obs["label"].astype(str))
    support = {label: {"train": support_train[label], "query": support_test[label]}
               for label in sorted(set(support_train) | set(support_test))}
    recorded_split = load(results / "split_report.json")
    assert recorded_split["label_support"] == support
    assert recorded_split["unseen_query_labels"] == sorted(set(support_test) - set(support_train))

    predicted = {}
    expected_pairs = {}
    confusion = {}
    for method in METHODS:
        prediction = ad.read_h5ad(results / f"{method}_prediction.h5ad")
        assert prediction.obs_names.equals(truth.obs_names) and prediction.obs_names.is_unique
        assert set(prediction.obs) == {"label_pred"}
        assert prediction.uns["method_id"] == method
        for key in ("dataset_id", "normalization_id"):
            assert prediction.uns[key] == truth.uns[key]
        # Preserve opaque numeric-looking observation identifiers as text.
        table = pd.read_csv(results / f"{method}_predictions.csv", dtype=str, keep_default_na=False)
        assert table.columns.tolist() == ["cell_id", "truth", "prediction"]
        assert table["cell_id"].tolist() == truth.obs_names.tolist()
        assert table["truth"].tolist() == truth.obs["label"].astype(str).tolist()
        assert table["prediction"].tolist() == prediction.obs["label_pred"].astype(str).tolist()
        predicted[method] = prediction
        expected_pairs[method] = (truth, prediction)
        _, confusion[method] = manual_scores(table["truth"].tolist(), table["prediction"].tolist())

    # Reconstruct each robustness input from its documented parent without using
    # the runner's transformation function or trusting the saved input manifest.
    for case in CASES:
        sol, pred = truth.copy(), predicted["logistic_regression"].copy()
        if case in ("duplicate_both", "duplicate_prediction"):
            duplicated = pd.Index([pred.obs_names[0], pred.obs_names[0], *pred.obs_names[2:]])
            pred.obs_names = duplicated
            if case == "duplicate_both":
                sol.obs_names = duplicated
        elif case == "reordered_prediction":
            pred = pred[np.arange(pred.n_obs - 1, -1, -1)].copy()
        elif case == "missing_prediction_cell":
            pred = pred[np.arange(1, pred.n_obs)].copy()
        elif case in ("empty_both", "empty_prediction"):
            pred = pred[[]].copy()
            if case == "empty_both":
                sol = sol[[]].copy()
        elif case in ("wrong_dataset", "wrong_normalization"):
            pred.uns["dataset_id" if case == "wrong_dataset" else "normalization_id"] = "deliberately_different_from_solution"
        else:
            del pred.uns["dataset_id" if case == "missing_dataset" else "normalization_id"]
        expected_pairs[case] = (sol, pred)
        equal_adata(ad.read_h5ad(work / f"pairs/{case}/solution.h5ad"), sol)
        equal_adata(ad.read_h5ad(work / f"pairs/{case}/prediction.h5ad"), pred)

    pair_records = load(results / "pair_inputs.json")
    assert set(pair_records) == set(expected_pairs)
    for case, sides in pair_records.items():
        for side, expected in zip(("solution", "prediction"), expected_pairs[case]):
            path = work / sides[side]["path"]
            assert digest(path) == sides[side]["sha256"]
            equal_adata(ad.read_h5ad(path), expected)

    commands = load(results / "commands.json")
    assert len(commands) == 62 and len({c["name"] for c in commands}) == 62
    assert sum(c["exit_code"] != 0 for c in commands) == 30
    assert all(c["exit_code"] == c["expected_exit_code"] for c in commands)
    assert all(c["wall_seconds"] > 0 and c["max_rss_kib"] > 0 for c in commands)
    setup = load(results / "setup_commands.json")
    assert len(setup) == 11 and all(c["exit_code"] == 0 for c in setup)
    by_name = {c["name"]: c for c in commands}
    names = [c["name"] for c in commands]
    predict_positions = [names.index("predict_" + method) for method in METHODS]
    score_positions = [i for i, name in enumerate(names) if name.startswith("score_")]
    assert len(score_positions) == 48 and max(predict_positions) < min(score_positions)
    for method in METHODS:
        argv = by_name["predict_" + method]["argv"]
        assert "--input_train" in argv and "--input_test" in argv
        assert "--input_solution" not in argv and not any("solution.h5ad" in arg for arg in argv)
    for metric in METRICS:
        log = (results / by_name[f"candidate_{metric}_tests"]["log"]).read_text()
        assert "SUCCESS! All 3 out of 3 test scripts succeeded!" in log
        assert log.count(">> Metric input-pair case:") == 16
        old_log = (results / by_name[f"original_{metric}_regression_expected_failure"]["log"]).read_text()
        assert "Metric input-pair case: duplicate-both" in old_log
        assert "Metric input-pair case: duplicate-solution" not in old_log
        assert "Only 2 out of 3 test scripts succeeded!" in old_log
        assert "Write output data" in old_log.split("Metric input-pair case: duplicate-both", 1)[1]

    outcomes = load(results / "outcomes.json")
    assert len(outcomes) == 48
    indexed = {(r["variant"], r["case"], r["component"]): r for r in outcomes}
    assert len(indexed) == 48
    checked_values, invalid_rejected, accepted_invalid = 0, 0, []
    primary = {}
    nonfinite = []
    stable_files = ["dataset.h5ad"]
    stable_files += [f"split/{part}.h5ad" for part in splits]
    stable_files += [f"results/{method}_{suffix}" for method in METHODS for suffix in ("prediction.h5ad", "predictions.csv")]
    stable_files += [f"pairs/{case}/{side}.h5ad" for case in CASES for side in ("solution", "prediction")]
    for variant in ("original", "candidate"):
        for case, (sol, pred) in expected_pairs.items():
            should_reject = case in CASES if variant == "candidate" else case in OLD_REJECTS
            expected_values = None if should_reject else manual_scores(sol.obs["label"].astype(str).tolist(), pred.obs["label_pred"].astype(str).tolist())[0]
            for metric, expected_ids in METRICS.items():
                record = indexed[variant, case, metric]
                command = by_name[f"score_{variant}_{case}_{metric}"]
                path = results / f"{variant}_{case}_{metric}.h5ad"
                assert record["exit_code"] == command["exit_code"] == int(should_reject)
                assert path.exists() == record["output_written"] == (not should_reject)
                log = (results / command["log"]).read_text()
                if should_reject:
                    if variant == "candidate":
                        invalid_rejected += 1
                        assert CANDIDATE_ERRORS[case] in log
                        assert "Encode labels" not in log and "Create output data" not in log
                    continue
                raw = ad.read_h5ad(path)
                ids = np.atleast_1d(raw.uns["metric_ids"]).tolist()
                values = np.atleast_1d(raw.uns["metric_values"]).astype(float).tolist()
                assert tuple(ids) == expected_ids and len(ids) == len(values)
                measured = dict(zip(ids, values))
                for key, value in measured.items():
                    close(value, expected_values[key])
                    checked_values += 1
                    if not math.isfinite(value):
                        nonfinite.append({"variant": variant, "case": case, "metric": key, "value": "NaN" if math.isnan(value) else str(value)})
                assert record["values"] == finite_json(measured)
                assert record["nonfinite_metrics"] == [key for key, value in measured.items() if not math.isfinite(value)]
                expected_metadata = {key: str(sol.uns[key]) for key in ("dataset_id", "normalization_id")}
                expected_metadata["method_id"] = str(pred.uns["method_id"])
                assert record["metadata"] == expected_metadata
                assert {key: str(raw.uns[key]) for key in expected_metadata} == expected_metadata
                assert record["sha256"] == digest(path)
                stable_files.append(str(path.relative_to(work)))
                if case in METHODS:
                    primary.setdefault(variant, {}).setdefault(case, {}).update(measured)
                else:
                    accepted_invalid.append({"variant": variant, "case": case, "component": metric, "values": finite_json(measured)})
    assert invalid_rejected == 20 and len(accepted_invalid) == 12 and checked_values == 40
    assert primary["original"] == primary["candidate"]
    metric_rows = load(results / "metrics.json")
    assert len(metric_rows) == 4 and len({(r["variant"], r["method"]) for r in metric_rows}) == 4
    for row in metric_rows:
        assert row["seed"] == 123
        assert {key: row[key] for key in ("accuracy", "f1_macro", "f1_micro", "f1_weighted")} == primary[row["variant"]][row["method"]]
    csv_rows = pd.read_csv(results / "metrics.csv").to_dict(orient="records")
    assert len(csv_rows) == 4
    for actual_row, expected_row in zip(csv_rows, metric_rows):
        assert set(actual_row) == set(expected_row)
        for key, value in expected_row.items():
            if key in ("variant", "method", "seed"):
                assert actual_row[key] == value
            else:
                close(actual_row[key], value)
    stable_files += ["results/metrics.csv", "results/metrics.json"]
    return {
        "independent_verification_passed": True,
        "work_dir": str(work), "review_method": "Raw-file reconstruction and manual confusion counts; no runner or sklearn.metrics import",
        "component_commands": 62, "component_successes": 32, "expected_nonzero_component_commands": 30,
        "setup_commands": 11, "pairs_reconstructed": 12, "scorer_invocations": 48,
        "candidate_invalid_rejections_without_score": 20, "old_accepted_invalid_scorer_invocations": 12,
        "raw_metric_values_checked": 40, "valid_metric_values_checked": 16,
        "held_out_batch_categories": held_out, "label_support": support,
        "unseen_query_labels": sorted(set(support_test) - set(support_train)),
        "valid_scores": primary, "confusion_counts": confusion,
        "accepted_old_robustness_outputs": accepted_invalid, "raw_nonfinite_values": nonfinite,
        "prediction_arguments_exclude_solution": True, "prediction_commands_before_scorers": True,
        "source_hashes_verified": reviewed_hashes,
        "stable_file_hashes": {path: digest(work / path) for path in sorted(stable_files)},
        "limits": ["Native Viash executable workflow, no Docker/Nextflow run", "Single official small resource, supplied PCA, one batch-category holdout", "Separate AI review, not human peer review", "Fit/predict isolation established by source and command/input inspection, not a sandbox access trace"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work_dir", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = audit(args.work_dir.resolve())
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n")
    print(json.dumps({key: report[key] for key in ("independent_verification_passed", "scorer_invocations", "raw_metric_values_checked", "candidate_invalid_rejections_without_score")}, indent=2))


if __name__ == "__main__":
    main()
