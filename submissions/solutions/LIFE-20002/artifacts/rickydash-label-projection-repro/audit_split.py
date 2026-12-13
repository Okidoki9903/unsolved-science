#!/usr/bin/env python3
"""Audit one existing Open Problems batch-held-out split, without changing it.

Run this diagnostic after predictions. It reads solution labels only to report
class support and check faithful serialization; its output must not guide fitting
or split selection. Prepared expression/PCA fields are not a leakage assessment.
"""

import argparse
import hashlib
import json
import random
from pathlib import Path

import anndata as ad
import pandas as pd


class AuditError(ValueError):
    """The files do not satisfy the declared split protocol."""


def _require(condition, message):
    if not condition:
        raise AuditError(message)


def _sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _ordered_hash(values):
    """Hash a UTF-8 JSON array, avoiding ambiguous newline-joined identifiers."""
    payload = json.dumps(values, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def audit_split(input_path, train_path, test_path, solution_path, parameters):
    """Return JSON-serializable evidence or raise AuditError on a broken invariant.

    Required parameters are protocol='batch_holdout', obs_batch, obs_label,
    num_test_batches, and seed (an integer or None). All supplied JSON parameters
    are retained. With a seed, selected batches must match Python's Random(seed)
    sampling of the input's ordered categorical levels. With None, the selection
    is audited but no claim is made about the unknowable incoming RNG state.
    """
    params = json.loads(json.dumps(parameters, allow_nan=False))
    required = {"protocol", "obs_batch", "obs_label", "num_test_batches", "seed"}
    _require(required.issubset(params), f"Missing parameters: {sorted(required - params.keys())}")
    _require(params["protocol"] == "batch_holdout", "Explicit protocol='batch_holdout' is required")
    batch_column, label_column = params["obs_batch"], params["obs_label"]
    _require(isinstance(batch_column, str) and isinstance(label_column, str),
             "obs_batch and obs_label must be column names")
    _require(batch_column != label_column, "Batch and label columns must differ")
    seed, count = params["seed"], params["num_test_batches"]
    _require(seed is None or type(seed) is int, "seed must be an integer or null")
    _require(type(count) is int and count > 0, "num_test_batches must be a positive integer")

    paths = {"input": input_path, "train": train_path, "test": test_path, "solution": solution_path}
    data = {name: ad.read_h5ad(path) for name, path in paths.items()}
    source = data["input"]
    _require(batch_column in source.obs, f"Input lacks batch column {batch_column!r}")
    _require(label_column in source.obs, f"Input lacks label column {label_column!r}")
    _require(isinstance(source.obs[batch_column].dtype, pd.CategoricalDtype),
             "Input batch column must be categorical, as required by the processor")
    _require(not source.obs[batch_column].isna().any(), "Input contains missing batch values")
    _require(not source.obs[label_column].isna().any(), "Input contains missing label values")
    categories = source.obs[batch_column].cat.categories.tolist()
    _require(count < len(categories), "Batch holdout must leave at least one training category")

    ids = {name: obj.obs_names.tolist() for name, obj in data.items()}
    for name, obj in data.items():
        _require(obj.obs_names.is_unique, f"{name}: duplicate cell IDs")
        _require(obj.var_names.is_unique, f"{name}: duplicate feature IDs")
        _require(obj.var_names.tolist() == source.var_names.tolist(),
                 f"{name}: feature IDs or order differ from input")
        if "feature_id" in source.var:
            _require("feature_id" in obj.var and obj.var["feature_id"].tolist() == source.var["feature_id"].tolist(),
                     f"{name}: feature_id values or order differ from input")
    _require(bool(ids["train"]) and bool(ids["test"]), "Train and test partitions must both be nonempty")
    train_set, test_set, input_set = set(ids["train"]), set(ids["test"]), set(ids["input"])
    _require(not train_set & test_set, "Train and test cell IDs overlap")
    _require(train_set | test_set == input_set, "Train and test do not form a full input partition")
    _require(ids["train"] == [cell for cell in ids["input"] if cell in train_set],
             "Train cell order differs from the input partition")
    _require(ids["test"] == [cell for cell in ids["input"] if cell in test_set],
             "Test cell order differs from the input partition")
    _require(ids["solution"] == ids["test"], "Test and solution cell IDs or order differ")

    checked_label_fields = sorted({"label", label_column})
    for field in checked_label_fields:
        _require(field not in data["test"].obs, f"Test retains label column {field!r}")
    for name in ("train", "test", "solution"):
        _require("batch" in data[name].obs, f"{name}: batch column is missing")
        expected = source.obs.loc[ids[name], batch_column].tolist()
        _require(data[name].obs["batch"].tolist() == expected,
                 f"{name}: batch values differ from input")
    for name in ("train", "solution"):
        _require("label" in data[name].obs, f"{name}: label column is missing")
        expected = source.obs.loc[ids[name], label_column].tolist()
        _require(data[name].obs["label"].tolist() == expected,
                 f"{name}: label values differ from input")

    train_batches = set(data["train"].obs["batch"])
    test_batches = set(data["test"].obs["batch"])
    _require(not train_batches & test_batches, "Train and test batch values overlap")
    _require(len(test_batches) == count, "Observed held-out batch count differs from num_test_batches")
    observed_test_batches = [batch for batch in categories if batch in test_batches]
    selected = observed_test_batches
    if seed is not None:
        selected = random.Random(seed).sample(categories, count)
        _require(set(selected) == test_batches, "Held-out batches do not match the declared seed")
    expected_test = source.obs[batch_column].isin(selected).tolist()
    _require(ids["test"] == [cell for cell, chosen in zip(ids["input"], expected_test) if chosen],
             "Test membership is not the complete ordered selected-batch partition")

    # Retain all observed classes, including ones absent in either partition.
    labels = source.obs[label_column].astype(object).drop_duplicates().tolist()
    train_counts = data["train"].obs["label"].astype(object).value_counts()
    query_counts = data["solution"].obs["label"].astype(object).value_counts()
    support = [{"label": label, "train": int(train_counts.get(label, 0)),
                "query": int(query_counts.get(label, 0))} for label in labels]
    report = {
        "schema_version": 1,
        "purpose": "post-prediction split-integrity and class-support audit",
        "parameters": params,
        "input_sha256": _sha256(input_path),
        "file_sha256": {name: _sha256(path) for name, path in paths.items()},
        "identity_hash_encoding": "SHA256 of UTF-8 compact JSON array; original order retained",
        "cells": {name: {"count": len(values), "ordered_ids_sha256": _ordered_hash(values)}
                  for name, values in ids.items()},
        "features": {"count": source.n_vars,
                     "ordered_ids_sha256": _ordered_hash(source.var_names.tolist()),
                     "feature_id_column_checked": "feature_id" in source.var},
        "batches": {
            "input_categories_ordered": categories,
            "selected_test_batches": selected,
            "selected_order": "seeded random.sample draw" if seed is not None else "input categorical order; RNG draw order unknown",
            "observed_test_batches_categorical_order": observed_test_batches,
            "observed_train_batches_categorical_order": [batch for batch in categories if batch in train_batches],
            "seed_selection_check": "passed" if seed is not None else "not_applicable_unseeded",
        },
        "checks": {
            "unique_cell_ids": True,
            "unique_feature_ids": True,
            "full_ordered_partition": True,
            "train_test_cell_disjoint": True,
            "train_test_batch_disjoint": True,
            "query_solution_order_identical": True,
            "feature_order_identical": True,
            "query_label_fields_absent": checked_label_fields,
            "train_solution_labels_faithful": True,
            "all_output_batches_faithful": True,
        },
        "class_support": support,
        "unseen_query_labels": [row["label"] for row in support if row["query"] and not row["train"]],
        "query_cells_with_unseen_labels": sum(row["query"] for row in support if not row["train"]),
        "limitations": [
            "Batch-held-out protocol; no donor- or study-independence claim.",
            "Known label columns are checked; expression/PCA provenance is not evaluated here.",
            "Class support is an evaluation diagnostic, not a fitting or split-selection input.",
        ],
    }
    # Validate the public return contract without coercing labels or parameters.
    json.dumps(report, allow_nan=False)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("input", "train", "test", "solution"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    parser.add_argument("--parameters", required=True, type=Path, help="JSON file with exact split parameters")
    args = parser.parse_args()
    with args.parameters.open() as handle:
        parameters = json.load(handle)
    report = audit_split(args.input, args.train, args.test, args.solution, parameters)
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
