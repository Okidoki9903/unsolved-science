#!/usr/bin/env python3
"""Independently inspect a completed source-label validity campaign.

This verifier reads saved evidence; it does not run components, import the
campaign runner, or call scikit-learn. F1 is reconstructed from integer
confusion counts over the union of labels actually observed in truth/prediction.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import json
import math
from pathlib import Path
import random
import subprocess
import sys

import anndata as ad
import numpy as np
import pandas as pd
from scipy import sparse

TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
VIASH_SHA = "63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4"
VARIANTS = ("original", "candidate")
METHODS = ("logistic_regression", "knn")
PARTS = ("train", "test", "solution")
METRICS = ("accuracy", "f1_macro", "f1_micro", "f1_weighted")
PROCESSOR = "src/data_processors/process_dataset/"


class VerificationError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read_json(path):
    with Path(path).open() as stream:
        return json.load(stream)


def git(repo, *arguments):
    return subprocess.check_output(["git", "-C", str(repo), *arguments], text=True).strip()


def dense(value):
    return value.toarray() if sparse.issparse(value) else np.asarray(value)


def same_array(actual, expected, context):
    require(actual is None or expected is not None, f"{context}: unexpected array")
    if actual is None or expected is None:
        require(actual is expected, f"{context}: missing array")
        return
    a, b = dense(actual), dense(expected)
    require(a.shape == b.shape and a.dtype == b.dtype, f"{context}: shape/dtype differ")
    require(np.array_equal(a, b, equal_nan=True), f"{context}: values differ")


def numeric_digest(value):
    """Check the recorded dtype/shape/C-order byte digest, separately from values."""
    array = np.ascontiguousarray(dense(value))
    payload = str(array.dtype).encode() + json.dumps(array.shape).encode() + array.tobytes()
    return hashlib.sha256(payload).hexdigest()


def same_series(actual, expected, context):
    try:
        pd.testing.assert_series_equal(
            actual.reset_index(drop=True).astype(object),
            expected.reset_index(drop=True).astype(object),
            check_names=False,
        )
    except AssertionError as error:
        raise VerificationError(f"{context}: values differ: {error}") from error


def same_frame(actual, expected, context):
    try:
        pd.testing.assert_frame_equal(actual, expected)
    except AssertionError as error:
        raise VerificationError(f"{context}: dataframe differs: {error}") from error


def same_metadata(actual, expected, context):
    require(set(actual) == set(expected), f"{context}: metadata keys differ")
    for key in actual:
        a, b = actual[key], expected[key]
        if isinstance(a, dict) or isinstance(b, dict):
            require(isinstance(a, dict) and isinstance(b, dict), f"{context}/{key}: type")
            same_metadata(a, b, f"{context}/{key}")
        else:
            require(np.array_equal(np.asarray(a), np.asarray(b)), f"{context}/{key}: differs")


def same_payload(actual, expected, context):
    """Derived invalid/alias inputs may change annotations, never measurements."""
    require(actual.obs_names.equals(expected.obs_names), f"{context}: cell order differs")
    same_frame(actual.var, expected.var, f"{context}/var")
    same_array(actual.X, expected.X, f"{context}/X")
    require(actual.raw is None and expected.raw is None, f"{context}: unexpected raw slot")
    for slot in ("layers", "obsm", "obsp", "varm", "varp"):
        a, b = getattr(actual, slot), getattr(expected, slot)
        require(set(a) == set(b), f"{context}/{slot}: keys differ")
        for key in a:
            same_array(a[key], b[key], f"{context}/{slot}/{key}")
    same_metadata(actual.uns, expected.uns, f"{context}/uns")


def values(series, context, allow_missing=False):
    if not allow_missing:
        require(not series.isna().any(), f"{context}: actual missing labels")
    result = series.tolist()
    require(all(pd.isna(x) or isinstance(x, str) for x in result), f"{context}: non-string label")
    return result


def metrics_from_labels(truth, prediction):
    """Single-label accuracy and official observed-union F1 definitions."""
    require(len(truth) == len(prediction) and len(truth) > 0, "Metric lengths/empty input")
    require(all(isinstance(x, str) for x in truth + prediction), "Metric labels must be strings")
    support = Counter(truth)
    predicted = Counter(prediction)
    confusion = Counter(zip(truth, prediction))
    labels = sorted(support.keys() | predicted.keys())
    rows = []
    for label in labels:
        tp = confusion[label, label]
        fp, fn = predicted[label] - tp, support[label] - tp
        denominator = 2 * tp + fp + fn
        rows.append({"label": label, "support": support[label], "predicted": predicted[label],
                     "tp": tp, "fp": fp, "fn": fn,
                     "f1": 2 * tp / denominator if denominator else 0.0})
    tp = sum(row["tp"] for row in rows)
    fp = sum(row["fp"] for row in rows)
    fn = sum(row["fn"] for row in rows)
    scores = {
        "accuracy": tp / len(truth),
        "f1_macro": sum(row["f1"] for row in rows) / len(rows),
        "f1_micro": 2 * tp / (2 * tp + fp + fn),
        "f1_weighted": sum(row["support"] * row["f1"] for row in rows) / len(truth),
    }
    return scores, rows, [{"truth": a, "prediction": b, "count": n}
                          for (a, b), n in sorted(confusion.items())]


def check_scores(actual, expected, context):
    require(set(actual) == set(expected), f"{context}: unexpected metric IDs")
    for key in expected:
        number = float(actual[key])
        require(math.isfinite(number) and math.isclose(number, expected[key], rel_tol=1e-12, abs_tol=1e-12),
                f"{context}/{key}: {number} != {expected[key]}")


def score_file(path, truth, prediction):
    score = ad.read_h5ad(path)
    names = np.atleast_1d(score.uns["metric_ids"]).tolist()
    numbers = np.atleast_1d(score.uns["metric_values"]).tolist()
    require(len(names) == len(numbers) == len(set(names)), f"{path.name}: metric IDs/values")
    require(score.shape == (0, 0), f"{path.name}: unexpected scored cell data")
    for key in ("dataset_id", "normalization_id"):
        require(score.uns[key] == truth.uns[key], f"{path.name}: {key}")
    require(score.uns["method_id"] == prediction.uns["method_id"], f"{path.name}: method_id")
    return dict(zip(names, map(float, numbers)))


def check_split(source, directory, label_column, held_out, context):
    output = {part: ad.read_h5ad(directory / f"{part}.h5ad") for part in PARTS}
    mask = source.obs["batch"].isin(held_out).to_numpy()
    require(source.obs_names.is_unique, f"{context}: source IDs not unique")
    for part, obj in output.items():
        selected = ~mask if part == "train" else mask
        expected = source[selected]
        require(obj.obs_names.is_unique and obj.obs_names.equals(expected.obs_names),
                f"{context}/{part}: ordered source partition differs")
        require(obj.var_names.equals(source.var_names), f"{context}/{part}: feature order")
        require(set(obj.obs) == ({"batch"} if part == "test" else {"label", "batch"}),
                f"{context}/{part}: unexpected observation columns / query label retained")
        same_series(obj.obs["batch"], expected.obs["batch"], f"{context}/{part}/batch")
        if part != "test":
            same_series(obj.obs["label"], expected.obs[label_column], f"{context}/{part}/label")
        same_frame(obj.var, source.var.loc[:, obj.var.columns], f"{context}/{part}/var")
        require(set(obj.var) == {"feature_id", "feature_name", "hvg", "hvg_score"},
                f"{context}/{part}: feature metadata columns")
        require(set(obj.layers) == {"counts", "normalized"} and set(obj.obsm) == {"X_pca"},
                f"{context}/{part}: numeric fields")
        for key in obj.layers:
            same_array(obj.layers[key], expected.layers[key], f"{context}/{part}/{key}")
        same_array(obj.obsm["X_pca"], expected.obsm["X_pca"], f"{context}/{part}/X_pca")
        require(obj.X is None and not obj.obsp and not obj.varp and not obj.varm,
                f"{context}/{part}: unexpected extra arrays")
        for key, value in obj.uns.items():
            require(key in source.uns and np.array_equal(np.asarray(value), np.asarray(source.uns[key])),
                    f"{context}/{part}/uns/{key}: metadata changed")
        for key in ("dataset_id", "normalization_id", "dataset_organism"):
            require(key in obj.uns, f"{context}/{part}: missing {key}")
    train, query, solution = (output[part] for part in PARTS)
    require(set(train.obs_names).isdisjoint(query.obs_names), f"{context}: overlapping IDs")
    require(len(train) + len(query) == len(source), f"{context}: lost source cells")
    require(query.obs_names.equals(solution.obs_names), f"{context}: query/solution order")
    require(set(train.obs["batch"]).isdisjoint(query.obs["batch"]), f"{context}: overlapping batches")
    return output


def cli_arguments(command):
    argv = command["argv"]
    require(isinstance(argv, list) and all(isinstance(x, str) for x in argv), "Bad argv record")
    arguments = {}
    index = 1
    while index < len(argv):
        key = argv[index]
        require(key.startswith("--") and index + 1 < len(argv), f"{command['name']}: malformed CLI")
        require(key not in arguments, f"{command['name']}: repeated option {key}")
        arguments[key] = argv[index + 1]
        index += 2
    return arguments


def check_path_argument(command, options, key, expected):
    require(key in options, f"{command['name']}: missing {key}")
    path = Path(options[key])
    if not path.is_absolute():
        path = Path(command["cwd"]) / path
    require(path.resolve() == expected.resolve(), f"{command['name']}: wrong {key}")


def check_executable(command, expected):
    actual = Path(command["argv"][0])
    if not actual.is_absolute():
        actual = Path(command["cwd"]) / actual
    require(actual.resolve() == expected.resolve() and expected.is_file(),
            f"{command['name']}: wrong or missing executable")


def check_commands(work):
    results = work / "results"
    commands = read_json(results / "commands.json")
    setup = read_json(results / "setup_commands.json")
    require(isinstance(commands, list) and isinstance(setup, list), "Command logs must be lists")
    names = [row["name"] for row in commands + setup]
    require(len(names) == len(set(names)), "Duplicate command names")
    by_name = {row["name"]: row for row in commands}
    intentional = {"process_candidate_synthetic", "process_candidate_null_train",
                   "process_candidate_null_query", "original_regression_expected_failure"}
    for row in commands + setup:
        expected = 1 if row["name"] in intentional else 0
        require(row["exit_code"] == row["expected_exit_code"] == expected,
                f"{row['name']}: unexpected exit status")
        require(math.isfinite(row["wall_seconds"]) and row["wall_seconds"] >= 0,
                f"{row['name']}: invalid duration")
        require(row["max_rss_kib"] >= 0, f"{row['name']}: invalid peak RSS")
        log = results / row["log"]
        require(log.is_file(), f"{row['name']}: missing log")
        if row["name"].startswith("process_candidate_") and expected:
            require("ValueError: Label column 'cell_type' contains missing values" in log.read_text(),
                    f"{row['name']}: rejection was not the intended label error")
    require(intentional <= by_name.keys(), "Missing intended negative-test command")
    old_log = (results / by_name["original_regression_expected_failure"]["log"]).read_text()
    require("training_null: processor accepted invalid labels" in old_log,
            "Original/new-regression failure did not demonstrate acceptance of null labels")
    for name in ("tests_original_processor", "tests_candidate_processor",
                 "tests_original_knn", "tests_original_logistic_regression"):
        require(name in by_name, f"Missing existing/native test {name}")
    candidate_log = (results / by_name["tests_candidate_processor"]["log"]).read_text()
    cases = ("valid_baseline", "training_null", "query_null", "literal_labels",
             "literal_and_null", "custom_label_unused_nulls", "absent_selected_label",
             "preserve_existing_outputs")
    for name in cases:
        require(f">> {name}:" in candidate_log, f"Registered regression case missing: {name}")
    require("Label validation regression checks passed" in candidate_log, "Regression did not finish")
    component_paths = {"processor": "src/data_processors/process_dataset",
                       **{name: f"src/methods/{name}" for name in METHODS},
                       **{name: f"src/metrics/{name}" for name in ("accuracy", "f1")},
                       **{name: f"src/control_methods/{name}" for name in ("majority_vote", "random_labels")}}
    for variant in VARIANTS:
        for component, source_path in component_paths.items():
            if variant == "candidate" and component != "processor":
                continue
            name = f"build_{variant}_{component}"
            require(name in by_name, f"Missing native build: {name}")
            row = by_name[name]
            check_executable(row, work / "viash")
            require(row["argv"][1:3] == ["build", source_path + "/config.vsh.yaml"] and
                    Path(row["cwd"]).resolve() == (work / variant).resolve(), f"{name}: source configuration")
            output_index = row["argv"].index("-o")
            require(Path(row["argv"][output_index + 1]).resolve() ==
                    (work / "executables" / variant / component).resolve(), f"{name}: executable destination")

    expected_direct = set()
    for variant in VARIANTS:
        for case in ("canonical", "label_alias", "null_train", "null_query", "synthetic"):
            name = f"process_{variant}_{case}"
            expected_direct.add(name)
            require(name in by_name, f"Missing processor command {name}")
            row = by_name[name]
            check_executable(row, work / "executables" / variant / "processor/process_dataset")
            options = cli_arguments(row)
            require(set(options) == {"--input", "--seed", "--num_test_batches", "--obs_batch", "--obs_label",
                                     "--output_train", "--output_test", "--output_solution"}, f"{name}: options")
            is_synthetic = case == "synthetic"
            source = (results / "synthetic/source.h5ad" if is_synthetic else
                      work / ("dataset.h5ad" if case == "canonical" else f"{case}.h5ad"))
            destination = results / "synthetic" if is_synthetic and variant == "original" else work / "splits" / variant / case
            check_path_argument(row, options, "--input", source)
            for part in PARTS:
                check_path_argument(row, options, f"--output_{part}", destination / f"{part}.h5ad")
            require(options["--seed"] == ("1" if is_synthetic else "123") and
                    options["--num_test_batches"] == "1" and options["--obs_batch"] == "batch" and
                    options["--obs_label"] == ("manual_annotation" if case == "label_alias" else "cell_type"),
                    f"{name}: split parameters changed")
    for variant in VARIANTS:
        for method in METHODS:
            name = f"predict_{variant}_{method}"
            expected_direct.add(name)
            require(name in by_name, f"Missing prediction command {name}")
            row = by_name[name]
            check_executable(row, work / "executables/original" / method / method)
            options = cli_arguments(row)
            require(set(options) == {"--input_train", "--input_test", "--output"},
                    f"{name}: method received extra arguments, potentially truth")
            for part in ("train", "test"):
                check_path_argument(row, options, f"--input_{part}", work / "splits" / variant / "canonical" / f"{part}.h5ad")
            check_path_argument(row, options, "--output", results / f"{variant}_{method}_prediction.h5ad")
            for metric in ("accuracy", "f1"):
                name = f"score_{variant}_{method}_{metric}"
                expected_direct.add(name)
                require(name in by_name, f"Missing score command {name}")
                row = by_name[name]
                check_executable(row, work / "executables/original" / metric / metric)
                options = cli_arguments(row)
                require(set(options) == {"--input_prediction", "--input_solution", "--output"}, f"{name}: options")
                check_path_argument(row, options, "--input_prediction", results / f"{variant}_{method}_prediction.h5ad")
                check_path_argument(row, options, "--input_solution", work / "splits" / variant / "canonical/solution.h5ad")
                check_path_argument(row, options, "--output", results / f"{variant}_{method}_{metric}.h5ad")
    for method in ("knn", "majority_vote", "random_labels"):
        name = f"synthetic_{method}"
        expected_direct.add(name)
        require(name in by_name, f"Missing synthetic prediction {name}")
        row = by_name[name]
        check_executable(row, work / "executables/original" / method / method)
        options = cli_arguments(row)
        allowed = {"--input_train", "--input_test", "--output"}
        if method != "knn":
            allowed.add("--input_solution")
            check_path_argument(row, options, "--input_solution", results / "synthetic/solution.h5ad")
        require(set(options) == allowed, f"{name}: unexpected input arguments")
        for part in ("train", "test"):
            check_path_argument(row, options, f"--input_{part}", results / "synthetic" / f"{part}.h5ad")
        check_path_argument(row, options, "--output", results / "synthetic" / f"{method}_prediction.h5ad")
    for row in commands:
        if any(key in row["argv"] for key in ("--input_train", "--input_test", "--input_prediction", "--input_solution")):
            require(row["name"] in expected_direct, f"Undeclared model/scoring execution: {row['name']}")
        if row["name"].startswith(("build_", "tests_")) or row["name"] == "original_regression_expected_failure":
            check_executable(row, work / "viash")
            require(".engines := []" in row["argv"], f"{row['name']}: native override missing")
            index = row["argv"].index("--runner")
            require(row["argv"][index + 1] == "executable", f"{row['name']}: non-native runner")
    prediction_positions = [commands.index(by_name[f"predict_{v}_{m}"]) for v in VARIANTS for m in METHODS]
    score_positions = [i for i, row in enumerate(commands) if row["name"].startswith("score_")]
    require(max(prediction_positions) < min(score_positions), "Scoring preceded completion of fixed comparator predictions")
    return {"component_commands": len(commands), "setup_commands": len(setup),
            "intentional_nonzero_exits": sorted(intentional), "registered_regression_cases": list(cases),
            "recorded_method_inputs_train_test_only": True,
            "no_recorded_invalid_official_copy_model_or_metric_run": True}, by_name


def verify_campaign(work_dir):
    work = Path(work_dir).resolve()
    results = work / "results"
    completion = read_json(results / "completion.json")
    require(completion.get("complete") is True, "Campaign is not marked complete")
    commands_report, commands = check_commands(work)
    for key in ("component_commands", "setup_commands"):
        require(completion[key] == commands_report[key], f"Completion {key} mismatch")
    require(completion["all_exit_codes_expected"] and completion["native_execution_only"], "Completion flags")
    environment = read_json(results / "environment.json")
    for key, value in (("task_base", TASK), ("common", COMMON), ("core", CORE), ("viash_sha256", VIASH_SHA)):
        require(environment[key] == value, f"Environment pin mismatch: {key}")
    require(environment["thread_limit"] == 1, "Thread limit differs from protocol")
    require(sha256(work / "viash") == VIASH_SHA, "Viash executable checksum")
    require(git(work / "core", "rev-parse", "HEAD") == CORE, "Core revision mismatch")
    for variant in VARIANTS:
        require(git(work / variant, "rev-parse", "HEAD") == TASK, f"{variant}: task revision")
        require(git(work / variant / "common", "rev-parse", "HEAD") == COMMON, f"{variant}: common revision")
    original_files = git(work / "original", "ls-files", "src", "_viash.yaml").splitlines()
    allowed = {PROCESSOR + "script.py", PROCESSOR + "config.vsh.yaml"}
    require(not git(work / "original", "diff", "HEAD", "--", "src", "_viash.yaml"), "Original production source modified")
    changed = set(git(work / "candidate", "diff", "--name-only", "HEAD", "--", "src", "_viash.yaml").splitlines())
    require(changed == allowed, f"Candidate tracked source changes outside minimal scope: {changed}")
    for path in original_files:
        if path not in allowed:
            require(sha256(work / "original" / path) == sha256(work / "candidate" / path), f"Unrelated source changed: {path}")
    require(sha256(work / "original-new-test" / PROCESSOR / "script.py") ==
            sha256(work / "original" / PROCESSOR / "script.py"), "Old/new-regression production script was altered")
    for path in ("config.vsh.yaml", "test_labels.py"):
        require(sha256(work / "original-new-test" / PROCESSOR / path) ==
                sha256(work / "candidate" / PROCESSOR / path), f"Old/new-regression did not use candidate {path}")
    source_manifest = read_json(results / "source_hashes.json")
    for variant, entries in source_manifest.items():
        require(variant in VARIANTS, "Unexpected source-manifest variant")
        for path, digest in entries.items():
            require(sha256(work / variant / path) == digest, f"Consumed source hash mismatch: {variant}/{path}")

    require(sha256(work / "dataset.h5ad") == DATA_SHA, "Official input checksum mismatch")
    data = ad.read_h5ad(work / "dataset.h5ad")
    require(data.shape == (600, 1500) and data.obsm["X_pca"].shape == (600, 50), "Official input dimensions")
    require(data.obs_names.is_unique and data.var_names.is_unique, "Official input identities not unique")
    values(data.obs["cell_type"], "Official source")
    batches = list(data.obs["batch"].cat.categories)
    require(random.Random(123).sample(batches, 1) == ["A29"], "Declared seed/category ordering does not select A29")
    query_mask = data.obs["batch"].eq("A29").to_numpy()
    require(int(query_mask.sum()) == 256, "Official query size differs")
    dataset_record = read_json(results / "dataset.json")
    require(dataset_record["sha256"] == DATA_SHA and dataset_record["source_missing_label_count"] == 0,
            "Dataset provenance summary differs")

    inputs = {"canonical": data}
    mutation_report = {}
    for case in ("label_alias", "null_train", "null_query"):
        path = work / f"{case}.h5ad"
        obj = ad.read_h5ad(path)
        inputs[case] = obj
        same_payload(obj, data, case)
        require(sha256(path) == dataset_record["derived_inputs_sha256"][case], f"{case}: input hash summary")
        if case == "label_alias":
            require(set(obj.obs) == set(data.obs) | {"manual_annotation"}, "Alias annotation keys")
            same_series(obj.obs["manual_annotation"], data.obs["cell_type"], "Alias selected labels")
            require(obj.obs["cell_type"].isna().all(), "Unused alias annotation was not missing")
        else:
            require(set(obj.obs) == set(data.obs), f"{case}: unexpected annotation keys")
            invalid = obj.obs["cell_type"].isna().to_numpy()
            require(int(invalid.sum()) == 1, f"{case}: not exactly one actual null")
            require(bool(query_mask[invalid][0]) == (case == "null_query"), f"{case}: wrong partition corrupted")
            same_series(obj.obs.loc[~invalid, "cell_type"], data.obs.loc[~invalid, "cell_type"], f"{case}: non-null labels")
            mutation_report[case] = {"cell_id": obj.obs_names[invalid][0], "missing_labels": 1}
        same_frame(obj.obs.drop(columns=["cell_type"] + (["manual_annotation"] if case == "label_alias" else [])),
                   data.obs.drop(columns="cell_type"), f"{case}: unused annotations")

    canonical = {}
    stable = {"dataset.h5ad": DATA_SHA, "viash": VIASH_SHA}
    for case in ("label_alias", "null_train", "null_query"):
        stable[f"{case}.h5ad"] = sha256(work / f"{case}.h5ad")
    for variant in VARIANTS:
        for case in ("canonical", "label_alias", "null_train", "null_query"):
            directory = work / "splits" / variant / case
            if variant == "candidate" and case.startswith("null_"):
                require(directory.is_dir() and not any(directory.iterdir()), f"{case}: rejection left partial outputs")
                continue
            split = check_split(inputs[case], directory, "manual_annotation" if case == "label_alias" else "cell_type",
                                ["A29"], f"{variant}/{case}")
            if case == "canonical":
                canonical[variant] = split
            for part in PARTS:
                relative = str((directory / f"{part}.h5ad").relative_to(work))
                stable[relative] = sha256(work / relative)
                if case in ("canonical", "label_alias"):
                    reference = work / "splits/original/canonical" / f"{part}.h5ad"
                    require(stable[relative] == sha256(reference), f"{variant}/{case}/{part}: valid bytes changed")
            if case.startswith("null_"):
                observed = {part: int(split[part].obs["label"].isna().sum()) for part in ("train", "solution")}
                expected = {"train": int(case == "null_train"), "solution": int(case == "null_query")}
                require(observed == expected, f"{case}: original did not preserve the one null as declared")

    train = values(canonical["original"]["train"].obs["label"], "Canonical training")
    truth_object = canonical["original"]["solution"]
    truth = values(truth_object.obs["label"], "Canonical solution")
    train_counts, truth_counts = Counter(train), Counter(truth)
    support = [{"label": label, "train": train_counts[label], "query": truth_counts[label]}
               for label in sorted(train_counts.keys() | truth_counts.keys())]
    unseen = sorted(truth_counts.keys() - train_counts.keys())
    require(len(train) == 344 and len(truth) == 256 and unseen == ["progenitor cell"], "Support/unseen-label invariant")
    with (results / "label_support.csv").open(newline="") as stream:
        actual_support = [{"label": row["label"], "train": int(row["train"]), "query": int(row["query"])}
                          for row in csv.DictReader(stream)]
    require(actual_support == support, "Published label support differs from raw labels")
    audit = read_json(results / "split_audit.json")
    for variant in VARIANTS:
        record = audit[variant]
        require(record["source_sha256"] == DATA_SHA and record["label_support"] == support and
                record["unseen_query_labels"] == unseen, f"{variant}: split audit summary")
        for part in PARTS:
            obj = canonical[variant][part]
            row = record["parts"][part]
            require(row["n_cells"] == len(obj) and row["ordered_cell_ids"] == obj.obs_names.tolist() and
                    row["observed_batches"] == sorted(set(obj.obs["batch"])), f"{variant}/{part}: split audit identities")
            path = work / "splits" / variant / "canonical" / f"{part}.h5ad"
            require(row["file_sha256"] == sha256(path), f"{variant}/{part}: split audit file hash")
            for field in ("counts", "normalized", "X_pca"):
                matrix = obj.obsm[field] if field == "X_pca" else obj.layers[field]
                require(row["numeric_sha256"][field] == numeric_digest(matrix), f"{variant}/{part}: {field} digest")

    metrics_rows = read_json(results / "metrics.json")
    require(len(metrics_rows) == 4, "Expected four comparator metric records")
    metrics_index = {(row["variant"], row["method"]): row for row in metrics_rows}
    require(set(metrics_index) == {(v, m) for v in VARIANTS for m in METHODS}, "Comparator metric keys")
    metric_report, expected_prediction_rows = [], []
    for variant in VARIANTS:
        truth_object = canonical[variant]["solution"]
        for method in METHODS:
            prediction_path = results / f"{variant}_{method}_prediction.h5ad"
            prediction = ad.read_h5ad(prediction_path)
            require(prediction.obs_names.equals(truth_object.obs_names) and prediction.obs_names.is_unique,
                    f"{variant}/{method}: prediction IDs/order")
            require(set(prediction.obs) == {"label_pred"}, f"{variant}/{method}: prediction columns")
            for key in ("dataset_id", "normalization_id"):
                require(prediction.uns[key] == truth_object.uns[key], f"{variant}/{method}: prediction {key}")
            require(prediction.uns["method_id"] == method, f"{variant}/{method}: method_id")
            predicted = values(prediction.obs["label_pred"], f"{variant}/{method}")
            require(set(predicted) <= set(train_counts), f"{variant}/{method}: predicted unseen training label")
            calculated, per_class, confusion = metrics_from_labels(truth, predicted)
            raw = {}
            for metric in ("accuracy", "f1"):
                path = results / f"{variant}_{method}_{metric}.h5ad"
                record = score_file(path, truth_object, prediction)
                require(set(record) == ({"accuracy"} if metric == "accuracy" else set(METRICS) - {"accuracy"}),
                        f"{variant}/{method}/{metric}: metric IDs")
                raw.update(record)
            check_scores(raw, calculated, f"{variant}/{method}/raw")
            row = metrics_index[variant, method]
            require(set(row) == {"variant", "method", *METRICS}, "Metric summary columns")
            check_scores({key: row[key] for key in METRICS}, calculated, f"{variant}/{method}/summary")
            metric_report.append({"variant": variant, "method": method, **calculated,
                                  "observed_metric_labels": len(per_class), "per_class": per_class,
                                  "confusion_counts": confusion})
            expected_prediction_rows.extend({"variant": variant, "method": method, "cell_id": cell,
                                             "truth": label, "prediction": guess}
                                            for cell, label, guess in zip(truth_object.obs_names, truth, predicted))
            for kind in ("prediction", "accuracy", "f1"):
                relative = f"results/{variant}_{method}_{kind}.h5ad"
                stable[relative] = sha256(work / relative)
                require(stable[relative] == sha256(results / f"original_{method}_{kind}.h5ad"),
                        f"{variant}/{method}/{kind}: original/candidate bytes differ")
    with (results / "predictions.csv").open(newline="") as stream:
        require(list(csv.DictReader(stream)) == expected_prediction_rows, "Prediction CSV differs from H5AD")
    with (results / "metrics.csv").open(newline="") as stream:
        csv_rows = list(csv.DictReader(stream))
    require(len(csv_rows) == 4, "Metric CSV row count")
    require({(row["variant"], row["method"]) for row in csv_rows} == set(metrics_index), "Metric CSV missing comparator")
    for row in csv_rows:
        expected = metrics_index[row["variant"], row["method"]]
        check_scores({key: row[key] for key in METRICS}, {key: expected[key] for key in METRICS}, "Metric CSV")
    compatibility = read_json(results / "compatibility.json")
    require(compatibility.get("models_fit_on_invalid_official_copies") is False and
            compatibility.get("invalid_inputs_scored") is False,
            "Compatibility summary must qualify invalid official-copy fitting separately from synthetic discovery")
    require("models_fit_on_invalid_inputs" not in compatibility, "Ambiguous invalid-input fitting claim remains")
    require(compatibility["canonical_split_bytes_equal"] and compatibility["label_alias_split_bytes_equal"],
            "Compatibility summary split flags")
    for method in METHODS:
        for kind in ("prediction", "accuracy", "f1"):
            require(compatibility["prediction_and_score_sha256"][f"{method}_{kind}"] ==
                    sha256(results / f"original_{method}_{kind}.h5ad"), "Compatibility prediction/score hash")

    synthetic = results / "synthetic"
    fixture = ad.read_h5ad(synthetic / "source.h5ad")
    require(fixture.shape == (12, 3), "Synthetic dimensions")
    require(fixture.obs_names.tolist() == [f"cell_{i:02}" for i in range(12)], "Synthetic ordered IDs")
    require(fixture.obs["cell_type"].isna().tolist() == [True] * 5 + [False] * 7, "Synthetic null pattern")
    require(fixture.obs["cell_type"].dropna().tolist() == ["A"] * 7, "Synthetic observed labels")
    require(fixture.obs["batch"].tolist() == ["train"] * 10 + ["query"] * 2, "Synthetic batch membership")
    require(random.Random(1).sample(list(fixture.obs["batch"].cat.categories), 1) == ["query"], "Synthetic seeded holdout")
    expected_pca = np.array([[i / 100, 0] for i in range(5)] +
                            [[100 + i / 100, 0] for i in range(5)] + [[0., 0.], [100., 0.]])
    same_array(fixture.obsm["X_pca"], expected_pca, "Synthetic PCA geometry")
    for key in ("counts", "normalized"):
        require(np.array_equal(dense(fixture.layers[key]), np.ones((12, 3))), "Synthetic expression fixture")
    synth_split = check_split(fixture, synthetic, "cell_type", ["query"], "synthetic")
    require(int(synth_split["train"].obs["label"].isna().sum()) == 5, "Synthetic training null count")
    require(synth_split["solution"].obs["label"].tolist() == ["A", "A"], "Synthetic query labels")
    synth_predictions = {}
    for method, expected in (("knn", ["nan", "A"]), ("majority_vote", ["A", "A"]), ("random_labels", ["A", "A"])):
        prediction = ad.read_h5ad(synthetic / f"{method}_prediction.h5ad")
        require(prediction.obs_names.equals(synth_split["test"].obs_names), f"Synthetic {method}: IDs/order")
        observed = values(prediction.obs["label_pred"], f"Synthetic {method}")
        require(observed == expected, f"Synthetic {method}: finding not reproduced")
        synth_predictions[method] = observed
    rejected = work / "splits/candidate/synthetic"
    require(rejected.is_dir() and not any(rejected.iterdir()), "Candidate synthetic rejection left output")
    finding = read_json(synthetic / "finding.json")
    require(finding["source_sha256"] == sha256(synthetic / "source.h5ad") and
            finding["predictions"] == synth_predictions and finding["missing_training_labels"] == 5 and
            finding["original_accepts_missing"] and finding["candidate_rejects_before_output"] and
            finding["synthetic_scores_computed"] is False, "Synthetic finding summary differs")
    expected_synthetic = {"source.h5ad", "train.h5ad", "test.h5ad", "solution.h5ad",
                          "knn_prediction.h5ad", "majority_vote_prediction.h5ad", "random_labels_prediction.h5ad"}
    require({path.name for path in synthetic.glob("*.h5ad")} == expected_synthetic, "Unexpected synthetic scored artifacts")
    for path in synthetic.glob("*.h5ad"):
        stable[str(path.relative_to(work))] = sha256(path)
    for relative in ("results/metrics.json", "results/metrics.csv", "results/predictions.csv",
                     "results/label_support.csv", "results/split_audit.json", "results/dataset.json",
                     "results/compatibility.json", "results/source_hashes.json", "results/synthetic/finding.json"):
        stable[relative] = sha256(work / relative)
    for variant, entries in source_manifest.items():
        for relative in entries:
            stable[f"{variant}/{relative}"] = sha256(work / variant / relative)
    runtime = [{"name": name, "wall_seconds": row["wall_seconds"], "max_rss_kib": row["max_rss_kib"]}
               for name, row in commands.items() if name.startswith("predict_")]
    return {"verified": True, "verifier_sha256": sha256(Path(__file__)),
            "work_dir": str(work), "command_verification": commands_report,
            "source_pins": {"task": TASK, "common": COMMON, "core": CORE},
            "input_sha256": DATA_SHA, "train_cells": len(train), "query_cells": len(truth),
            "selected_batch": "A29", "label_support": support, "unseen_query_labels": unseen,
            "derived_invalid_cells": mutation_report, "synthetic_predictions": synth_predictions,
            "metrics": metric_report, "model_runtime": runtime,
            "stable_artifact_sha256": dict(sorted(stable.items())),
            "scope": "Independent saved-file, source, command and confusion-count verification; no components rerun",
            "limitations": ["Recorded arguments and unchanged method sources support the information-flow check; this is not an OS access trace.",
                            "Native Viash evidence does not establish Docker or Nextflow execution.",
                            "Synthetic null handling and one small-resource compatibility check do not establish biological generalization."]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--compare", type=Path, help="Verify a second fresh campaign and require identical stable artifacts")
    parser.add_argument("--output", type=Path, help="Write verification JSON (failure JSON on a failed check)")
    args = parser.parse_args()
    try:
        report = verify_campaign(args.work_dir)
        if args.compare:
            other = verify_campaign(args.compare)
            first, second = report["stable_artifact_sha256"], other["stable_artifact_sha256"]
            differences = sorted(key for key in first.keys() | second.keys() if first.get(key) != second.get(key))
            require(not differences, f"Fresh campaign artifacts differ: {differences}")
            report["repeat_comparison"] = {"verified": True, "other_work_dir": str(args.compare.resolve()),
                                           "identical_stable_artifacts": len(first),
                                           "interpretation": "Repeated executions of the same fixed protocol, not biological replicates"}
        status = 0
    except Exception as error:
        report = {"verified": False, "error_type": type(error).__name__, "error": str(error)}
        status = 1
    text = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")
    return status


if __name__ == "__main__":
    sys.exit(main())
