"""Independently audit the LIFE-20002 logistic-regression budget comparison."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import math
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
from scipy.linalg import eigh, svd
from scipy.sparse import csr_matrix
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import f1_score

STUDIES = {
    "human_immune": ("ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c",
                     "cxg_immune_cell_atlas_subsample", ("A29", "A31", "A35")),
    "mouse_pancreatic_islet": ("a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e",
                              "cxg_mouse_pancreas_atlas_subsample",
                              tuple("mouse_pancreatic_islet_atlas_Hrovatin__Fltp_2y__" + s
                                    for s in ("MUC13974", "MUC13975", "MUC13976"))),
}
PANELS = ("all_prepared", "frozen_hvg")
COUNTS = (10, 20, 30, 40, 50)
BUDGETS = {"default": 100, "higher_iteration": 5000}
ARMS = ("all_cells", "training_cells")
METRICS = ("accuracy", "official_f1_macro", "fixed_f1_macro")
PRIMARY = ("accuracy", "fixed_f1_macro")


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def decode(column, select=slice(None)):
    if isinstance(column, h5py.Group):
        codes = column["codes"][select]
        assert np.all(codes >= 0)
        return column["categories"].asstr()[:][codes]
    return column.asstr()[select]


def components(x, fit, algorithm):
    center = x[fit].mean(axis=0)
    centered = x[fit] - center
    if algorithm in ("scipy_gram", "numpy_gram"):
        solver = eigh if algorithm == "scipy_gram" else np.linalg.eigh
        eigen, left = solver(centered @ centered.T)
        eigen = eigen[::-1]
        loads = {k: (centered.T @ left[:, -k:][:, ::-1]) / np.sqrt(eigen[:k]) for k in COUNTS}
    else:
        _, singular, vt = svd(centered, full_matrices=False, lapack_driver="gesdd")
        eigen = singular**2
        loads = {k: vt[:k].T for k in COUNTS}
    assert all(eigen[k - 1] > eigen[k] > 0 for k in COUNTS)
    return {k: (x - center) @ loads[k] for k in COUNTS}, {k: (float(eigen[k - 1]), float(eigen[k])) for k in COUNTS}


def fraction_scores(truth, predictions, universe):
    true, chosen = Counter(truth), Counter(predictions)
    correct = Counter(t for t, p in zip(truth, predictions, strict=True) if t == p)
    accuracy = Fraction(sum(correct.values()), len(truth))
    f1 = sum((Fraction(2 * correct[t], true[t] + chosen[t]) if true[t] + chosen[t]
              else Fraction(0)) for t in universe) / len(universe)
    sklearn_f1 = f1_score(truth, predictions, labels=sorted(universe), average="macro", zero_division=0)
    assert abs(sklearn_f1 - float(f1)) < 1.0e-12
    return accuracy, f1


def sign(v):
    return int(v > 0) - int(v < 0)


def compare_geometry(location, by_k, algorithm, registered, residuals):
    for k, scores in by_k.items():
        key = (*location, k)
        if algorithm == "scipy_gram":
            registered[key] = scores
            continue
        baseline = registered[key] @ registered[key].T
        difference = scores @ scores.T - baseline
        residuals[algorithm][key] = np.linalg.norm(difference) / np.linalg.norm(baseline)


def main():
    ap = argparse.ArgumentParser()
    for name in ("human", "mouse", "evidence", "output"):
        ap.add_argument("--" + name, type=Path, required=True)
    args = ap.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    inputs = dict(zip(STUDIES, (args.human, args.mouse), strict=True))
    frozen = args.evidence.parent / "component-count-sensitivity"
    assert sha(frozen / "predictions.csv.gz") == "15c58abf22d0aeb5890b894951f664edfda73fa9f42feefcaa85d79301021ed2"
    assert sha(frozen / "results.json") == "2348c46ebe2ca4ee5291091befa3c6d315b992515d776a3111624cc61a99c2e5"
    base = LogisticRegression().get_params()
    high = LogisticRegression(max_iter=5000).get_params()
    assert base["max_iter"] == 100 and {k for k in base if base[k] != high[k]} == {"max_iter"}
    predictions, warned, iterations, bounds, samples = {}, {}, {}, {}, {}
    alternate = {"numpy_gram": {}, "feature_svd": {}}
    alternate_warnings = {"numpy_gram": {}, "feature_svd": {}}
    registered_geometry = {}
    geometry_residuals = {alg: {} for alg in alternate}

    for study, path in inputs.items():
        digest, identifier, batches = STUDIES[study]
        assert sha(path) == digest
        with h5py.File(path, "r") as h:
            assert decode(h["uns/dataset_id"], ()) == identifier
            ids = decode(h["obs"][h["obs"].attrs["_index"]])
            groups = decode(h["obs/batch"])
            feature_ids = decode(h["var"][h["var"].attrs["_index"]])
            hvg = h["var/hvg"][:]
            assert len(ids) == len(set(ids)) == 600 and set(groups) == set(batches)
            assert len(set(feature_ids)) == len(feature_ids) == 1500
            assert hvg.shape == (1500,) and hvg.dtype == np.dtype(bool) and hvg.sum() == 1000
            group = h["layers/normalized"]
            assert group.attrs["encoding-type"] == "csr_matrix"
            x = csr_matrix((group["data"][:], group["indices"][:], group["indptr"][:]),
                           shape=group.attrs["shape"]).toarray().astype(np.float64)
            assert x.shape == (600, 1500) and np.isfinite(x).all()
            samples[study] = (ids, groups)
            for panel in PANELS:
                xp = x if panel == PANELS[0] else x[:, hvg]
                for alg in ("scipy_gram", "numpy_gram", "feature_svd"):
                    all_coords, all_eigen = components(xp, np.arange(len(ids)), alg)
                    compare_geometry((study, panel, None, "all_cells"), all_coords, alg,
                                     registered_geometry, geometry_residuals)
                    for k, eigen in all_eigen.items():
                        bounds[study, panel, None, "all_cells", k, alg] = eigen
                    for batch in batches:
                        train, test = np.flatnonzero(groups != batch), np.flatnonzero(groups == batch)
                        train_y = decode(h["obs/cell_type"], train)
                        ref_coords, ref_eigen = components(xp, train, alg)
                        compare_geometry((study, panel, batch, "training_cells"), ref_coords, alg,
                                         registered_geometry, geometry_residuals)
                        for k, eigen in ref_eigen.items():
                            bounds[study, panel, batch, "training_cells", k, alg] = eigen
                        for arm, coords in zip(ARMS, (all_coords, ref_coords), strict=True):
                            for k in COUNTS:
                                for budget in BUDGETS:
                                    model = (LogisticRegression() if budget == "default"
                                             else LogisticRegression(max_iter=5000))
                                    key = study, batch, panel, k, budget, arm
                                    with warnings.catch_warnings(record=True) as caught:
                                        warnings.simplefilter("always")
                                        labels = model.fit(coords[k][train], train_y).predict(coords[k][test])
                                    warning = any(issubclass(w.category, ConvergenceWarning) for w in caught)
                                    iterations.setdefault(key, {})[alg] = int(model.n_iter_.max())
                                    if alg == "scipy_gram":
                                        predictions[key], warned[key] = labels, warning
                                    else:
                                        alternate[alg][key], alternate_warnings[alg][key] = labels, warning

    expected_keys = {(s, b, p, k, v, a) for s, (_, _, bb) in STUDIES.items()
                     for b in bb for p in PANELS for k in COUNTS for v in BUDGETS for a in ARMS}
    assert set(predictions) == set(warned) == set(iterations) == expected_keys
    combinations = [(p, k, v, a) for p in PANELS for k in COUNTS for v in BUDGETS for a in ARMS]
    buffer = io.StringIO(newline="")
    writer = csv.writer(buffer, lineterminator="\n")
    writer.writerow(["dataset", "batch", "cell_id"] + [f"{p}_{k}_{v}_{a}" for p, k, v, a in combinations])
    n_labels = 0
    for s, (_, _, batches) in STUDIES.items():
        ids, groups = samples[s]
        for b in batches:
            cells = ids[groups == b]
            for q in combinations:
                assert len(predictions[(s, b) + q]) == len(cells)
            for i, cell in enumerate(cells):
                labels = [predictions[(s, b) + q][i] for q in combinations]
                writer.writerow([s, b, cell] + labels)
                n_labels += len(labels)
    assert n_labels == 48000
    raw = buffer.getvalue().encode()
    preds_path = args.output / "independent-predictions.csv.gz"
    preds_path.write_bytes(gzip.compress(raw, mtime=0))
    assert preds_path.read_bytes() == (args.evidence / "predictions.csv.gz").read_bytes()

    # Every prediction at both budgets has been made and written before scoring.
    with gzip.open(frozen / "predictions.csv.gz", "rt", newline="") as f:
        anchor_rows = list(csv.DictReader(f))
    anchor = {(r["dataset"], r["cell_id"]): r for r in anchor_rows}
    assert len(anchor) == len(anchor_rows) == 1200
    prior = json.loads((frozen / "results.json").read_text())
    default_anchor_count = 0
    for s, (_, _, batches) in STUDIES.items():
        ids, groups = samples[s]
        for b in batches:
            rows = [anchor[s, i] for i in ids[groups == b]]
            assert all(row["batch"] == b for row in rows)
            for p in PANELS:
                for k in COUNTS:
                    for a in ARMS:
                        expect = [row[f"{p}_{k}_{a}_logistic_regression"] for row in rows]
                        assert np.array_equal(expect, predictions[s, b, p, k, "default", a])
                        default_anchor_count += len(expect)
    assert default_anchor_count == 24000

    scores, deltas, exact_deltas, switches, heldout_sizes = {}, {}, {}, {}, {}
    warning_groups = {}
    for s, path in inputs.items():
        with h5py.File(path, "r") as h:
            targets = decode(h["obs/cell_type"])
        ids, groups = samples[s]
        warning_groups[s] = {g: {"fits": 0, "changed_predictions": 0, "query_predictions": 0}
                             for g in ("default_warned", "default_not_warned")}
        for b in STUDIES[s][-1]:
            truth = targets[groups == b]
            for p in PANELS:
                for k in COUNTS:
                    fold = s, b, p, k
                    heldout_sizes[fold] = len(truth)
                    for a in ARMS:
                        dkey, hkey = fold + ("default", a), fold + ("higher_iteration", a)
                        changed = int(np.sum(predictions[dkey] != predictions[hkey]))
                        switches[fold + (a,)] = changed
                        g = warning_groups[s]["default_warned" if warned[dkey] else "default_not_warned"]
                        g["fits"] += 1
                        g["changed_predictions"] += changed
                        g["query_predictions"] += len(truth)
                    for v in BUDGETS:
                        comparison = fold + (v,)
                        ys = [predictions[comparison + (a,)] for a in ARMS]
                        fixed = set(truth) | set(ys[0]) | set(ys[1])
                        for a, guess in zip(ARMS, ys, strict=True):
                            own = set(truth) | set(guess)
                            acc, official = fraction_scores(truth, guess, own)
                            _, fixed_f1 = fraction_scores(truth, guess, fixed)
                            key = comparison + (a,)
                            scores[key] = dict(zip(METRICS, (acc, official, fixed_f1))) | {
                                "convergence_warning": warned[key], "official_class_count": len(own),
                                "fixed_class_count": len(fixed)}
                        exact_deltas[comparison], deltas[comparison] = {}, {}
                        for metric in METRICS:
                            all_v, ref_v = (scores[comparison + (a,)][metric] for a in ARMS)
                            exact_deltas[comparison][metric] = ref_v - all_v
                            deltas[comparison][metric] = float(ref_v) - float(all_v)

    # Check the native 50/10/20/30/40 default arm values as well as the published label anchor.
    default_anchor_scores = 0
    for s, source in prior["datasets"].items():
        for fold in source["folds"]:
            if fold["method"] != "logistic_regression":
                continue
            key = s, fold["batch"], fold["panel"], fold["components"], "default"
            for a, observed in fold["arms"].items():
                own = scores[key + (a,)]
                assert observed == {q: (float(r) if q in METRICS else r) for q, r in own.items()}
                default_anchor_scores += len(METRICS)
            assert fold["training_minus_all"] == deltas[key]
        for rec in source["pca_component_boundaries"]:
            key = s, rec["panel"], rec["batch"], rec["arm"], rec["components"]
            reference = rec["smallest_included_eigenvalue"], rec["excluded_eigenvalue"]
            for alg in ("scipy_gram", "numpy_gram", "feature_svd"):
                pair = bounds[key + (alg,)]
                assert np.allclose(pair, reference, atol=0, rtol=1.e-11)
                assert abs((pair[0] - pair[1]) - rec["absolute_gap"]) / rec["absolute_gap"] < 1.e-10

    evidence = json.loads((args.evidence / "results.json").read_text())
    assert set(evidence) == {"task_commit", "predeclaration_commit", "iteration_budgets",
                             "inputs", "component_counts", "datasets", "software"}
    assert evidence["predeclaration_commit"] == "fc29747aabbfec965ae9f8dd8a1756a0815d76b5"
    assert evidence["task_commit"] == "f37b6048a071ee81280b05e4b5c582903fa6287b"
    assert evidence["iteration_budgets"] == BUDGETS and tuple(evidence["component_counts"]) == COUNTS
    assert evidence["inputs"] == {s: {"sha256": d[0], "dataset_id": d[1]} for s, d in STUDIES.items()}
    env = {"blas_threads": 1, "h5py": h5py.__version__, "numpy": np.__version__,
           "python": platform.python_version(), "scikit_learn": sklearn.__version__,
           "scipy": scipy.__version__, "threadpoolctl": threadpoolctl.__version__}
    assert evidence["software"] == env and set(evidence["datasets"]) == set(STUDIES)
    seen, summary, retained, sign_details, check_counts, exceptions = set(), {}, 0, [], Counter(), []
    warning_totals = {}
    for s, payload in evidence["datasets"].items():
        assert set(payload) == {"all_higher_iteration_fits_warning_free", "default_to_higher_changes_by_default_warning",
                                "equal_batch_means", "folds", "retained_signs", "sign_comparisons",
                                "total_sign_comparisons", "warning_counts"}
        current_warnings = {v: sum(w for key, w in warned.items() if key[0] == s and key[-2] == v) for v in BUDGETS}
        warning_totals[s] = current_warnings
        assert current_warnings == payload["warning_counts"]
        assert payload["all_higher_iteration_fits_warning_free"] == (current_warnings["higher_iteration"] == 0)
        assert payload["default_to_higher_changes_by_default_warning"] == warning_groups[s]
        for rec in payload["folds"]:
            assert set(rec) == {"batch", "budgets", "components", "dataset", "default_to_higher_changed_predictions",
                                "panel", "query_cells"}
            fold = s, rec["batch"], rec["panel"], rec["components"]
            assert rec["dataset"] == s and fold not in seen and rec["query_cells"] == heldout_sizes[fold]
            seen.add(fold)
            assert set(rec["budgets"]) == set(BUDGETS)
            assert rec["default_to_higher_changed_predictions"] == {a: switches[fold + (a,)] for a in ARMS}
            for v, block in rec["budgets"].items():
                comp = fold + (v,)
                assert set(block) == {"arms", "training_minus_all"} and set(block["arms"]) == set(ARMS)
                for a, observed in block["arms"].items():
                    expect = {q: (float(j) if q in METRICS else j) for q, j in scores[comp + (a,)].items()}
                    assert observed == expect, (comp, a, observed, expect)
                    check_counts["arm_scores"] += 3
                    check_counts["arm_warning_flags"] += 1
                    check_counts["arm_class_counts"] += 2
                assert block["training_minus_all"] == deltas[comp]
                check_counts["paired_fold_differences"] += 3
        assert set(payload["equal_batch_means"]) == set(payload["sign_comparisons"]) == set(PANELS)
        study_retained = 0
        for p in PANELS:
            assert set(payload["equal_batch_means"][p]) == set(payload["sign_comparisons"][p]) == set(map(str, COUNTS))
            for k in COUNTS:
                expected_means, exact_means = {}, {}
                for v in BUDGETS:
                    keys = [(s, b, p, k, v) for b in STUDIES[s][-1]]
                    expected_means[v] = {q: math.fsum(deltas[key][q] for key in keys) / 3 for q in METRICS}
                    exact_means[v] = {q: sum(exact_deltas[key][q] for key in keys) / 3 for q in METRICS}
                    summary[s, p, k, v] = expected_means[v]
                    check_counts["equal_batch_means"] += 3
                    assert all(sign(expected_means[v][q]) == sign(exact_means[v][q]) for q in METRICS)
                assert payload["equal_batch_means"][p][str(k)] == expected_means
                observed = payload["sign_comparisons"][p][str(k)]
                assert set(observed) == set(PRIMARY)
                for q in PRIMARY:
                    ds = sign(exact_means["default"][q])
                    hs = sign(exact_means["higher_iteration"][q])
                    md = expected_means["higher_iteration"][q] - expected_means["default"][q]
                    assert observed[q] == {"default_sign": ds, "higher_iteration_sign": hs,
                                           "retained": ds == hs, "higher_minus_default_mean_difference": md}
                    row = {"dataset": s, "panel": p, "components": k, "metric": q, "default_sign": ds,
                           "higher_sign": hs, "default_mean": expected_means["default"][q],
                           "higher_mean": expected_means["higher_iteration"][q],
                           "higher_minus_default_mean": md}
                    sign_details.append(row)
                    if ds == hs:
                        study_retained += 1
                    else:
                        exceptions.append(row)
        assert (payload["retained_signs"], payload["total_sign_comparisons"]) == (study_retained, 20)
        retained += study_retained
    assert seen == heldout_sizes.keys()
    with (args.evidence / "summary.csv").open(newline="") as stream:
        published_summary = list(csv.DictReader(stream))
    distinct = set()
    for row in published_summary:
        assert set(row) == {"dataset", "panel", "components", "budget", *METRICS}
        key = row["dataset"], row["panel"], int(row["components"]), row["budget"]
        assert key not in distinct and {q: float(row[q]) for q in METRICS} == summary[key]
        distinct.add(key)
    assert distinct == set(summary)

    alternative_report = {}
    for alg, alt in alternate.items():
        different = []
        by_budget = {v: {"changed_cells": 0, "changed_fits": 0, "warning_flag_differences": 0} for v in BUDGETS}
        for key, values in alt.items():
            s, b, p, k, v, a = key
            changed = np.flatnonzero(predictions[key] != values)
            by_budget[v]["warning_flag_differences"] += int(alternate_warnings[alg][key] != warned[key])
            if changed.size:
                ids, groups = samples[s]
                different.append({"dataset": s, "batch": b, "panel": p, "components": k, "budget": v, "arm": a,
                                  "cell_ids": ids[groups == b][changed].tolist()})
                by_budget[v]["changed_cells"] += len(changed)
                by_budget[v]["changed_fits"] += 1
        alt_retained, alt_exceptions, opposite_higher = 0, [], []
        for s, path in inputs.items():
            with h5py.File(path, "r") as h:
                all_truth = decode(h["obs/cell_type"])
            ids, groups = samples[s]
            for p in PANELS:
                for k in COUNTS:
                    av = {}
                    for v in BUDGETS:
                        by_batch = {q: [] for q in METRICS}
                        for b in STUDIES[s][-1]:
                            truth = all_truth[groups == b]
                            guesses = [alt[s,b,p,k,v,a] for a in ARMS]
                            universe = set(truth) | set(guesses[0]) | set(guesses[1])
                            arm_scores = []
                            for guess in guesses:
                                ac, of = fraction_scores(truth, guess, set(truth) | set(guess))
                                _, fi = fraction_scores(truth, guess, universe)
                                arm_scores.append(dict(zip(METRICS, (ac, of, fi))))
                            for q in METRICS:
                                by_batch[q].append(arm_scores[1][q] - arm_scores[0][q])
                        av[v] = {q: sum(delta)/3 for q,delta in by_batch.items()}
                    for q in PRIMARY:
                        ds, hs = sign(av["default"][q]), sign(av["higher_iteration"][q])
                        entry = [s,p,k,q,ds,hs,float(av["default"][q]),float(av["higher_iteration"][q])]
                        if ds == hs:
                            alt_retained += 1
                        else:
                            alt_exceptions.append(entry)
                        if hs != sign(summary[s,p,k,"higher_iteration"][q]):
                            opposite_higher.append(entry)
        alternative_report[alg] = {"differences_from_registered": by_budget, "fits_with_label_differences": different,
                                   "retained_of_40": alt_retained, "exceptions": alt_exceptions,
                                   "higher_signs_different_from_registered": opposite_higher,
                                   "projected_gram_max_relative_frobenius_error": max(geometry_residuals[alg].values()),
                                   "projected_gram_matrices_compared": len(geometry_residuals[alg])}
    (args.output / "alternate-decomposition-check.json").write_text(json.dumps(alternative_report, indent=2, sort_keys=True) + "\n")
    report = {"predictions_checked": n_labels, "frozen_default_predictions_checked": default_anchor_count,
              "frozen_default_arm_scores_checked": default_anchor_scores, "checks": dict(check_counts),
              "distinct_prediction_cells": len(anchor), "folds": len(seen), "summary_rows": len(summary),
              "fits_per_reconstruction": len(expected_keys), "pca_boundaries_per_reconstruction": len(bounds)//3,
              "heldout_scorings_after_prediction_file": True, "signs_retained": retained,
              "sign_series": sign_details, "exceptions": exceptions, "warnings": warning_totals,
              "warning_strata": warning_groups, "software": env, "source_hashes": {s: sha(f) for s, f in inputs.items()},
              "alternative_decompositions": {a: {k: j for k, j in detail.items() if k != "fits_with_label_differences"}
                                            for a, detail in alternative_report.items()},
              "evidence_hashes": {n: sha(args.evidence / n) for n in
                                  ("PROTOCOL.md", "predictions.csv.gz", "results.json", "summary.csv")},
              "independent_prediction_sha256": sha(preds_path),
              "per_fit": [{"dataset": s, "batch": b, "panel": p, "components": k, "arm": a, "budget": v,
                           "warning": warned[s,b,p,k,v,a], "iterations": it}
                          for (s,b,p,k,v,a), it in iterations.items()]}
    (args.output / "independent-results.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("per_fit", "sign_series")}, indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the independent verifier with Python assertions enabled.")
    with threadpoolctl.threadpool_limits(limits=1):
        main()

