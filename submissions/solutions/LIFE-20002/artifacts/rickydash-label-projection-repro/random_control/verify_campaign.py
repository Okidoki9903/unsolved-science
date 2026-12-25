#!/usr/bin/env python3
"""Independently audit one completed fixed-split random-control campaign.

Reads saved source/input/output files. Does not import the campaign runner,
task implementation, or sklearn.metrics, and does not run native components.
Seeded draws are reconstructed from MT19937 uniforms and the weighted CDF;
scores and analytic moments are derived from integer counts.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import statistics
import subprocess

import anndata as ad
import numpy as np
import pandas as pd
from scipy import sparse


TASK = "f37b6048a071ee81280b05e4b5c582903fa6287b"
COMMON = "d2678f23bc1ac2ec0a87574b6622bbbc00828e6f"
CORE = "1a25802f0a764a3edc7ec17947ac24c6d5c2a12d"
PROTOCOL = "7b8570f6d8559305063bd9e9148d4f9b60b034c6"
DATA_SHA = "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c"
CANDIDATE_HASHES = {
    "src/control_methods/random_labels/script.py": "ffa2ca2dc2c767029ad331bd5cf6a6ff487fe80cc2b1ce775cf79f6b1e170a63",
    "src/control_methods/random_labels/config.vsh.yaml": "4e0295b89022531f3efb153c7231533ffba5996ff779657dd18839657253cfa3",
    "src/control_methods/random_labels/test_seed.py": "c2e750836af56798e29bcfa5b195a44350b893b86dcafefeb66e7e84d2e92efa",
}
METHODS = ("logistic_regression", "knn")
FIXED_CONTROLS = ("majority_vote", "true_labels")
SCORE_IDS = ("accuracy", "f1_macro", "f1_micro", "f1_weighted")
COMPONENT_IDS = {"accuracy": ("accuracy",), "f1": SCORE_IDS[1:]}
SEEDS = tuple(range(32))
REPEATS = (0, 31)


def load(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def dense(value):
    return value.toarray() if sparse.issparse(value) else np.asarray(value)


def equal_value(left, right):
    if isinstance(left, dict) or isinstance(right, dict):
        assert set(left) == set(right)
        for key in left:
            equal_value(left[key], right[key])
    elif left is None or right is None:
        assert left is None and right is None
    else:
        np.testing.assert_array_equal(dense(left), dense(right))


def equal_adata(left, right):
    assert left.shape == right.shape
    assert left.obs_names.equals(right.obs_names) and left.var_names.equals(right.var_names)
    for slot in ("obs", "var"):
        pd.testing.assert_frame_equal(getattr(left, slot), getattr(right, slot),
                                      check_dtype=False, check_categorical=False)
    equal_value(left.X, right.X)
    for slot in ("uns", "layers", "obsm", "varm", "obsp", "varp"):
        a, b = getattr(left, slot), getattr(right, slot)
        assert set(a) == set(b)
        for key in a:
            equal_value(a[key], b[key])
    assert left.raw is None and right.raw is None


def close(actual, expected):
    assert math.isfinite(actual) and math.isfinite(expected), (actual, expected)
    assert math.isclose(actual, expected, rel_tol=0, abs_tol=3e-15), (actual, expected)


def scores_from_counts(truth, prediction):
    """Official observed-label union, using exact rational confusion arithmetic."""
    assert len(truth) == len(prediction) and len(truth) > 0
    support, predicted = Counter(truth), Counter(prediction)
    tp = Counter(a for a, b in zip(truth, prediction) if a == b)
    labels = sorted(set(support) | set(predicted))
    counts, f1 = {}, {}
    for label in labels:
        fp, fn = predicted[label] - tp[label], support[label] - tp[label]
        counts[label] = {"tp": tp[label], "fp": fp, "fn": fn, "support": support[label]}
        f1[label] = Fraction(2 * tp[label], 2 * tp[label] + fp + fn)
    correct = sum(tp.values())
    fp_total = sum(c["fp"] for c in counts.values())
    fn_total = sum(c["fn"] for c in counts.values())
    values = {
        "accuracy": Fraction(correct, len(truth)),
        "f1_macro": sum(f1.values(), Fraction()) / len(labels),
        "f1_micro": Fraction(2 * correct, 2 * correct + fp_total + fn_total),
        "f1_weighted": sum((support[k] * v for k, v in f1.items()), Fraction()) / len(truth),
    }
    return values, {"n": len(truth), "correct": correct, "counts": counts}


def mean_sd(values):
    return {
        "mean": statistics.mean(values),
        "sample_sd": statistics.stdev(values) if len(values) > 1 else None,
        "minimum": min(values), "maximum": max(values),
    }


def seed_from_csv(text):
    if text == "":
        return None
    number = float(text)
    assert number.is_integer()
    return int(number)


def audit(work):
    results = work / "results"
    marker = load(results / "verification.json")
    assert marker["completed"] is True
    assert digest(work / "dataset.h5ad") == DATA_SHA
    environment = load(results / "environment.json")
    assert (environment["task_base"], environment["common"], environment["core"], environment["protocol_commit"]) == (TASK, COMMON, CORE, PROTOCOL)
    for relative, revision in (("original", TASK), ("candidate", TASK), ("original/common", COMMON),
                               ("candidate/common", COMMON), ("core", CORE)):
        assert subprocess.check_output(["git", "-C", str(work / relative), "rev-parse", "HEAD"], text=True).strip() == revision
    source_hashes = load(results / "source_hashes.json")
    for variant, files in source_hashes.items():
        for path, expected in files.items():
            assert digest(work / variant / path) == expected, (variant, path)
    for path, expected in CANDIDATE_HASHES.items():
        assert digest(work / "candidate" / path) == expected
    for metric in COMPONENT_IDS:
        assert (work / "original" / f"src/metrics/{metric}/script.py").read_bytes() == (work / "candidate" / f"src/metrics/{metric}/script.py").read_bytes()

    source = ad.read_h5ad(work / "dataset.h5ad")
    assert source.shape == (600, 1500)
    held_out = random.Random(123).sample(source.obs["batch"].cat.categories.tolist(), 1)
    mask = source.obs["batch"].isin(held_out).to_numpy()
    splits = {part: ad.read_h5ad(work / f"split/{part}.h5ad") for part in ("train", "test", "solution")}
    train, query, truth = (splits[p] for p in ("train", "test", "solution"))
    assert (train.n_obs, query.n_obs, truth.n_obs) == (344, 256, 256)
    for part, output in splits.items():
        expected = source[~mask if part == "train" else mask]
        assert output.obs_names.equals(expected.obs_names) and output.obs_names.is_unique
        assert output.var_names.equals(source.var_names)
        for column in output.obs:
            original = "cell_type" if column == "label" else column
            assert output.obs[column].astype(str).tolist() == expected.obs[original].astype(str).tolist()
        pd.testing.assert_frame_equal(output.var, source.var[output.var.columns], check_dtype=False, check_categorical=False)
        for layer in ("counts", "normalized"):
            equal_value(output.layers[layer], expected.layers[layer])
        equal_value(output.obsm["X_pca"], expected.obsm["X_pca"])
        for key in output.uns:
            equal_value(output.uns[key], source.uns[key])
    assert query.obs_names.equals(truth.obs_names)
    assert set(train.obs_names).isdisjoint(query.obs_names)
    assert set(train.obs_names) | set(query.obs_names) == set(source.obs_names)
    assert "label" not in query.obs and "cell_type" not in query.obs
    training = Counter(train.obs["label"].astype(str))
    truth_values = truth.obs["label"].astype(str).tolist()
    query_counts = Counter(truth_values)
    support = {label: {"train": training[label], "query": query_counts[label]}
               for label in sorted(set(training) | set(query_counts))}
    split_record = load(results / "split_report.json")
    assert split_record["label_support"] == support
    assert split_record["unseen_query_labels"] == sorted(set(query_counts) - set(training))

    # The pinned component uses pandas value_counts order, including its tie
    # ordering. Derive weights independently from integer observed counts.
    population = train.obs["label"].value_counts().index.astype(str).to_numpy()
    probabilities = np.array([float(Fraction(training[label], train.n_obs)) for label in population])
    cdf = np.cumsum(probabilities)
    cdf /= cdf[-1]
    seeded_expectations = {}
    for seed in SEEDS:
        # NumPy 2.2.6 RandomState.choice(replace=True, p=...) uses inverse-CDF
        # sampling of random_sample uniforms. No choice/task call is used here.
        uniforms = np.random.RandomState(seed).random_sample(query.n_obs)
        seeded_expectations[seed] = population[np.searchsorted(cdf, uniforms, side="right")].tolist()

    base_cases = []
    for method in METHODS:
        base_cases.append({"case": method, "method": method, "role": "method", "seed": None})
    for method in FIXED_CONTROLS:
        base_cases.append({"case": method, "method": method, "role": "control", "seed": None})
    for seed in SEEDS:
        base_cases.append({"case": f"random_seed_{seed:02d}", "method": "random_labels", "role": "control", "seed": seed})
    scored_cases = base_cases + [{"case": f"random_repeat_{seed:02d}", "method": "random_labels", "role": "repeat", "seed": seed} for seed in REPEATS]
    predictions = {}

    def inspect_prediction(case, method, expected=None):
        path = results / f"{case}_prediction.h5ad"
        output = ad.read_h5ad(path)
        assert output.n_vars == 0 and output.obs_names.equals(query.obs_names)
        assert set(output.obs) == {"label_pred"} and not output.obs["label_pred"].isna().any()
        assert output.uns["method_id"] == method
        for key in ("dataset_id", "normalization_id"):
            assert output.uns[key] == query.uns[key]
        values = output.obs["label_pred"].astype(str).tolist()
        if expected is not None:
            assert values == expected, case
        predictions[case] = {"data": output, "values": values, "path": path, "sha256": digest(path)}
        return values

    majority = str(population[0])
    for case in scored_cases:
        expected = None
        if case["method"] == "random_labels":
            expected = seeded_expectations[case["seed"]]
        elif case["method"] == "majority_vote":
            expected = [majority] * query.n_obs
        elif case["method"] == "true_labels":
            expected = truth_values
        values = inspect_prediction(case["case"], case["method"], expected)
        if case["method"] != "true_labels":
            assert set(values).issubset(training)
    prediction_csv = pd.read_csv(results / "predictions.csv", dtype=str, keep_default_na=False)
    assert prediction_csv.shape[0] == 36 * query.n_obs
    assert set(prediction_csv["case"]) == {r["case"] for r in base_cases}
    for case in base_cases:
        table = prediction_csv[prediction_csv["case"] == case["case"]]
        for key in ("method", "role"):
            assert table[key].tolist() == [case[key]] * query.n_obs
        assert [seed_from_csv(v) for v in table["seed"]] == [case["seed"]] * query.n_obs
        assert table["cell_id"].tolist() == query.obs_names.tolist()
        assert table["truth"].tolist() == truth_values
        assert table["prediction"].tolist() == predictions[case["case"]]["values"]

    rotated_values = truth_values[-1:] + truth_values[:-1]
    rotated = truth.copy()
    rotated.obs["label"] = pd.Categorical(rotated_values, categories=truth.obs["label"].cat.categories)
    equal_adata(ad.read_h5ad(work / "solution_rotated.h5ad"), rotated)
    changed = sum(a != b for a, b in zip(truth_values, rotated_values))
    assert changed > 0
    intervention = load(results / "solution_intervention.json")
    assert intervention["changed_labels"] == changed and intervention["query_cells"] == query.n_obs
    assert intervention["used_as_scaling_anchor"] is False
    assert intervention["solution_sha256"] == digest(work / "solution_rotated.h5ad")
    dependency_records = {r["method"]: r for r in intervention["predictions"]}
    assert set(dependency_records) == {"random_labels", "majority_vote", "true_labels"}
    for method, base in (("random_labels", "random_seed_00"), ("majority_vote", "majority_vote"), ("true_labels", "true_labels")):
        case = method + "_rotated_truth"
        expected = rotated_values if method == "true_labels" else predictions[base]["values"]
        inspect_prediction(case, method, expected)
        actual_match = predictions[case]["sha256"] == predictions[base]["sha256"]
        record = dependency_records[method]
        assert record["matches_unperturbed_prediction"] == actual_match == (method != "true_labels")
        assert record["prediction_sha256"] == predictions[case]["sha256"]
        assert record["copies_supplied_solution"] == (method == "true_labels")
    references = {r["seed"]: r for r in load(results / "original_reference.json")}
    assert set(references) == set(REPEATS)
    for seed in REPEATS:
        case = f"original_controlled_{seed:02d}"
        inspect_prediction(case, "random_labels", seeded_expectations[seed])
        assert predictions[case]["sha256"] == predictions[f"random_seed_{seed:02d}"]["sha256"]
        assert references[seed]["sha256"] == predictions[case]["sha256"]
        assert references[seed]["matches_candidate"] is True
    inspect_prediction("original_undefined_seed", "random_labels")
    undefined = load(results / "undefined_option_probe.json")
    assert undefined["exit_code"] == 0 and undefined["warned_undefined_seed"] is True
    assert undefined["seed_honored"] is False
    assert undefined["excluded_from_seeded_equality_and_score_analysis"] is True
    assert undefined["prediction_sha256"] == predictions["original_undefined_seed"]["sha256"]

    commands = load(results / "commands.json")
    setup = load(results / "setup_commands.json")
    assert len(commands) == 134 and len({c["name"] for c in commands}) == 134
    assert len(setup) == 11 and all(c["exit_code"] == c["expected_exit_code"] == 0 for c in commands + setup)
    assert all(c["wall_seconds"] > 0 and c["max_rss_kib"] > 0 for c in commands)
    names = [c["name"] for c in commands]
    by_name = {c["name"]: c for c in commands}
    score_names = [name for name in names if name.startswith("score_")]
    assert len(score_names) == 76
    assert max(names.index("predict_" + c["case"]) for c in base_cases) < min(names.index(n) for n in score_names)
    for method in METHODS:
        argv = by_name["predict_" + method]["argv"]
        assert "--input_train" in argv and "--input_test" in argv and "--input_solution" not in argv
        assert not any("solution" in arg for arg in argv)
    for seed in SEEDS:
        argv = by_name[f"predict_random_seed_{seed:02d}"]["argv"]
        assert argv[argv.index("--seed") + 1] == str(seed)
        assert "candidate" in argv[0]
    for method in ("random_labels", *FIXED_CONTROLS):
        log = (results / by_name[f"tests_original_{method}"]["log"]).read_text()
        assert "SUCCESS! All 2 out of 2 test scripts succeeded!" in log
    log = (results / by_name["tests_candidate_random_labels"]["log"]).read_text()
    assert "SUCCESS! All 3 out of 3 test scripts succeeded!" in log
    assert log.count(">> Controlled case:") == 6 and log.count(">> Independent CLI case:") == 6
    assert ">> Random-label seed checks passed" in log
    old_log = (results / by_name["original_undefined_seed_option"]["log"]).read_text()
    assert "not a defined parameter" in old_log and "positional argument" in old_log
    assert "Write output data" in old_log
    assert not any("undefined" in name or "rotated" in name or "controlled" in name for name in score_names)

    outcomes = load(results / "outcomes.json")
    rows = load(results / "metrics.json")
    assert len(outcomes) == 76 and len(rows) == 38
    indexed = {(r["case"], r["component"]): r for r in outcomes}
    by_case = {r["case"]: r for r in rows}
    assert len(indexed) == 76 and set(by_case) == {r["case"] for r in scored_cases}
    measured, rational, confusion = {}, {}, {}
    written_scores = []
    for case in scored_cases:
        name = case["case"]
        expected, counts = scores_from_counts(truth_values, predictions[name]["values"])
        rational[name], confusion[name] = expected, counts
        measured[name] = {}
        for component, expected_ids in COMPONENT_IDS.items():
            path = results / f"{name}_{component}.h5ad"
            record = indexed[name, component]
            for key, value in case.items():
                assert record[key] == by_case[name][key] == value
            raw = ad.read_h5ad(path).uns
            ids = tuple(np.atleast_1d(raw["metric_ids"]).tolist())
            values = np.atleast_1d(raw["metric_values"]).astype(float).tolist()
            assert ids == expected_ids and len(ids) == len(values)
            current = dict(zip(ids, values))
            for key, value in current.items():
                close(value, float(expected[key]))
                assert by_case[name][key] == value
            assert record["values"] == current and record["nonfinite_metrics"] == []
            metadata = {"dataset_id": str(truth.uns["dataset_id"]), "normalization_id": str(truth.uns["normalization_id"]), "method_id": case["method"]}
            assert record["metadata"] == {key: str(raw[key]) for key in metadata} == metadata
            assert record["sha256"] == digest(path)
            measured[name].update(current)
            written_scores.append(path)
    assert all(value == 1.0 for value in measured["true_labels"].values())
    score_csv = pd.read_csv(results / "metrics.csv", dtype=str, keep_default_na=False)
    assert score_csv.shape[0] == 38
    for actual, expected in zip(score_csv.to_dict(orient="records"), rows):
        assert set(actual) == set(expected)
        for key, value in expected.items():
            if key == "seed":
                assert seed_from_csv(actual[key]) == value
            elif key in ("case", "method", "role"):
                assert actual[key] == value
            else:
                close(float(actual[key]), value)
    repeat_records = {r["seed"]: r for r in load(results / "seed_repeats.json")}
    assert set(repeat_records) == set(REPEATS)
    for seed in REPEATS:
        base, repeated = f"random_seed_{seed:02d}", f"random_repeat_{seed:02d}"
        assert predictions[base]["sha256"] == predictions[repeated]["sha256"]
        assert measured[base] == measured[repeated]
        for component in COMPONENT_IDS:
            assert digest(results / f"{base}_{component}.h5ad") == digest(results / f"{repeated}_{component}.h5ad")
        record = repeat_records[seed]
        assert record["prediction_sha256"] == predictions[base]["sha256"]
        assert record["identical_prediction"] and record["identical_scores"]

    # Exact analytic moments derived from counts, not the runner's probabilities.
    m, n = train.n_obs, query.n_obs
    expectation = sum((Fraction(query_counts[label] * training[label], m * n) for label in query_counts), Fraction())
    variance = sum((Fraction(query_counts[label] * training[label] * (m - training[label]), m * m * n * n) for label in query_counts), Fraction())
    analysis = load(results / "analysis.json")
    assert analysis["seeds"] == list(SEEDS)
    analytic = analysis["analytical_accuracy"]
    assert analytic["mean_exact"] == str(expectation) and analytic["variance_exact"] == str(variance)
    close(analytic["mean"], float(expectation))
    close(analytic["variance"], float(variance))
    close(analytic["sd_one_draw"], math.sqrt(float(variance)))
    close(analytic["sd_of_32_draw_mean"], math.sqrt(float(variance) / len(SEEDS)))
    for label, counts in support.items():
        assert analytic["support"][label] == {**counts, "probability_exact": str(Fraction(counts["train"], m))}
    assert set(analytic["support"]) == set(support)
    assert (analytic["training_cells"], analytic["query_cells"]) == (m, n)
    expected_raw_summary = {}
    for metric in SCORE_IDS:
        values = [measured[f"random_seed_{seed:02d}"][metric] for seed in SEEDS]
        expected_raw_summary[metric] = mean_sd(values)
        reported = analysis["random_raw_summary"][metric]
        assert reported["n_seeds"] == 32
        for key, value in expected_raw_summary[metric].items():
            close(reported[key], value)
    close(analytic["observed_mean_minus_expectation"], expected_raw_summary["accuracy"]["mean"] - float(expectation))
    exact_random_accuracy_mean = sum((rational[f"random_seed_{seed:02d}"]["accuracy"] for seed in SEEDS), Fraction()) / len(SEEDS)
    exact_random_accuracy_sample_variance = sum(((rational[f"random_seed_{seed:02d}"]["accuracy"] - exact_random_accuracy_mean) ** 2 for seed in SEEDS), Fraction()) / (len(SEEDS) - 1)
    close(expected_raw_summary["accuracy"]["mean"], float(exact_random_accuracy_mean))
    close(expected_raw_summary["accuracy"]["sample_sd"], math.sqrt(float(exact_random_accuracy_sample_variance)))

    # Reconstruct each range from exactly the three controls for that seed.
    scaled_records = {(r["seed"], r["metric"], r["method"]): r for r in analysis["scaled_rows"]}
    assert len(scaled_records) == len(analysis["scaled_rows"]) == 256
    reconstructed_scaled = []
    lower_owners, upper_owners = {metric: Counter() for metric in SCORE_IDS}, {metric: Counter() for metric in SCORE_IDS}
    for seed in SEEDS:
        for metric in SCORE_IDS:
            controls = {"random_labels": measured[f"random_seed_{seed:02d}"][metric],
                        **{control: measured[control][metric] for control in FIXED_CONTROLS}}
            lo, hi = min(controls.values()), max(controls.values())
            lower = sorted(name for name, value in controls.items() if value == lo)
            upper = sorted(name for name, value in controls.items() if value == hi)
            lower_owners[metric]["|".join(lower)] += 1
            upper_owners[metric]["|".join(upper)] += 1
            for method in METHODS:
                raw = measured[method][metric]
                value = None if hi == lo else float((Fraction.from_float(raw) - Fraction.from_float(lo)) / (Fraction.from_float(hi) - Fraction.from_float(lo)))
                reported = scaled_records[seed, metric, method]
                assert reported["lower_controls"] == lower and reported["upper_controls"] == upper
                for field, expected in (("raw", raw), ("lo", lo), ("hi", hi)):
                    assert reported[field] == expected
                if value is None:
                    assert reported["scaled"] is None
                else:
                    close(reported["scaled"], value)
                reconstructed_scaled.append({"seed": seed, "metric": metric, "method": method,
                                             "raw": raw, "lo": lo, "hi": hi, "lower_controls": lower,
                                             "upper_controls": upper, "scaled": value})
            if hi != lo:
                raw_difference = measured[METHODS[0]][metric] - measured[METHODS[1]][metric]
                scaled_difference = scaled_records[seed, metric, METHODS[0]]["scaled"] - scaled_records[seed, metric, METHODS[1]]["scaled"]
                assert (raw_difference > 0) == (scaled_difference > 0)
                assert (raw_difference < 0) == (scaled_difference < 0)
    for method in METHODS:
        for metric in SCORE_IDS:
            values = [r["scaled"] for r in reconstructed_scaled if r["method"] == method and r["metric"] == metric]
            defined = [v for v in values if v is not None]
            reported = analysis["scaled_summary"][method][metric]
            assert reported["defined"] == len(defined) and reported["undefined"] == len(values) - len(defined)
            for key, value in (mean_sd(defined) if defined else dict.fromkeys(("mean", "sample_sd", "minimum", "maximum"))).items():
                if value is None:
                    assert reported[key] is None
                else:
                    close(reported[key], value)
    scaled_csv = pd.read_csv(results / "scaled_scores.csv", dtype=str, keep_default_na=False)
    assert scaled_csv.shape[0] == 256
    for row in scaled_csv.to_dict(orient="records"):
        key = int(row["seed"]), row["metric"], row["method"]
        expected = scaled_records[key]
        for field in ("lower_controls", "upper_controls"):
            assert row[field] == "|".join(expected[field])
        for field in ("raw", "lo", "hi", "scaled"):
            if expected[field] is None:
                assert row[field] == ""
            else:
                close(float(row[field]), expected[field])
    assert analysis["scaling"]["source_commit"] == "b8223c2edcc67106f44b43e7e3fb68fcc1d5873b"
    assert analysis["scaling"]["one_random_realization_per_anchor_set"] is True

    stable = [work / "dataset.h5ad", work / "solution_rotated.h5ad"]
    stable += [work / f"split/{part}.h5ad" for part in splits]
    stable += [p["path"] for case, p in predictions.items() if case != "original_undefined_seed"]
    stable += written_scores
    stable += [results / name for name in (
        "predictions.csv", "metrics.csv", "metrics.json", "scaled_scores.csv", "analysis.json", "outcomes.json",
        "dataset.json", "seed_repeats.json", "original_reference.json", "solution_intervention.json",
        "split_report.json", "source_hashes.json", "verification.json",
    )]
    assert len(stable) == len(set(stable))
    report = {
        "passed": True, "work_dir": str(work),
        "review_method": "Raw-file reconstruction, inverse-CDF seed reconstruction, exact rational confusion/analytic arithmetic; no task/runner/sklearn.metrics import",
        "top_level_commands": 134, "setup_commands": 11, "all_top_level_statuses_zero": True,
        "scored_cases": 38, "scorer_invocations": 76, "metric_values_independently_checked": 152,
        "unique_seed_draws": 32, "seeded_predictions_reconstructed": 32,
        "repeated_seed_predictions_and_scores_identical": list(REPEATS),
        "controlled_original_references_match": list(REPEATS),
        "old_unknown_seed_warns_and_succeeds": True, "old_unknown_seed_probe_excluded_from_analysis": True,
        "held_out_batch_categories": held_out, "label_support": support,
        "unseen_query_labels": sorted(set(query_counts) - set(training)),
        "truth_intervention_changed_labels": changed, "negative_controls_invariant": True,
        "positive_control_copies_supplied_truth": True, "prediction_commands_exclude_solution_for_regular_methods": True,
        "analytical_accuracy": {"mean_exact": str(expectation), "variance_exact": str(variance),
                                "mean": float(expectation), "variance": float(variance),
                                "sample_mean_exact": str(exact_random_accuracy_mean),
                                "sample_variance_exact": str(exact_random_accuracy_sample_variance),
                                "observed_mean_minus_expectation": float(exact_random_accuracy_mean - expectation)},
        "random_summary": expected_raw_summary,
        "baseline_scores": {case: measured[case] for case in (*METHODS, *FIXED_CONTROLS)},
        "per_case_confusion_counts": confusion,
        "lower_bound_ownership_per_metric": {k: dict(v) for k, v in lower_owners.items()},
        "upper_bound_ownership_per_metric": {k: dict(v) for k, v in upper_owners.items()},
        "scaled_values_independently_checked": 256, "within_metric_order_preserved": True,
        "scaling_summary": analysis["scaled_summary"],
        "source_hashes_verified": source_hashes,
        "stable_file_hashes": {str(path.relative_to(work)): digest(path) for path in sorted(stable)},
        "excluded_unseeded_outputs": ["results/original_undefined_seed_prediction.h5ad", "results/undefined_option_probe.json"],
        "limits": ["32 fixed pseudorandom seeds on one split; repeat campaign is not 32 more MC draws",
                   "Conditional algorithmic variation, not biological uncertainty",
                   "Native Viash components; no Docker, Nextflow or R report execution",
                   "Prepared PCA retained; no claim of training-fitted preprocessing",
                   "Source/input/command inspection, not OS-level filesystem isolation", "Separate AI review, not human peer review"],
    }
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work_dir", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = audit(args.work_dir.resolve())
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n")
    print(json.dumps({key: report[key] for key in ("passed", "scored_cases", "metric_values_independently_checked", "scaled_values_independently_checked")}, indent=2))


if __name__ == "__main__":
    main()
