#!/usr/bin/env python3
"""Independent numerical check, requiring original local MAT files.

No EEG data, epoch features, prototypes or original labels are redistributed.
"""

from pathlib import Path
from collections import Counter
import argparse, json, hashlib, math
import numpy as np
from scipy.io import loadmat
from scipy.signal import butter, sosfiltfilt
from scipy.linalg import logm

MODELS = [
    "transfer_only",
    "transfer_plus_48",
    "target_only_48",
    "full_target_T_reference",
]
WINDOWS = {"imagery": (875, 1375), "pre_cue": (0, 500)}


def sha(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def unvector(v):
    i, j = np.triu_indices(22)
    m = np.zeros((22, 22))
    m[i, j] = v / np.where(i == j, 1, np.sqrt(2))
    m[j, i] = m[i, j]
    return m


def independent_feature(x):
    # Separate covariance/logarithm implementation: np.cov and scipy.linalg.logm.
    f = sosfiltfilt(
        butter(4, [8, 30], btype="bandpass", fs=250, output="sos"),
        x - x.mean(axis=1, keepdims=True),
        axis=1,
    )
    cov = np.cov(f)
    cov = 0.9 * cov / np.trace(cov) + 0.1 * np.identity(22) / 22
    matrix = logm(cov)
    assert np.max(np.abs(np.imag(matrix))) < 1e-10
    return np.real(matrix)


def classmeans(x, y):
    # Explicit per-class member indexes; no E session is accepted here.
    return np.vstack(
        [
            np.sum(x[np.flatnonzero(y == c)], axis=0) / np.sum(y == c)
            for c in [1, 2, 3, 4]
        ]
    )


def stats(y, p):
    c = Counter(zip(y.tolist(), p.tolist()))
    cm = np.array([[c[a, b] for b in [1, 2, 3, 4]] for a in [1, 2, 3, 4]], dtype=int)
    acc = sum(c[k, k] for k in [1, 2, 3, 4]) / len(y)
    ba = sum(c[k, k] / sum(c[k, j] for j in [1, 2, 3, 4]) for k in [1, 2, 3, 4]) / 4
    exp = sum(cm[k, :].sum() * cm[:, k].sum() for k in range(4)) / len(y) ** 2
    return acc, ba, (acc - exp) / (1 - exp), cm


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", type=Path, default=Path(__file__).parent / "data")
    ap.add_argument("--features", type=Path, default=Path(__file__).parent / "features")
    ap.add_argument(
        "--manifest", type=Path, default=Path(__file__).with_name("data_manifest.json")
    )
    ap.add_argument("--results", type=Path, default=Path(__file__).parent / "results")
    ap.add_argument(
        "--receipt", type=Path, default=Path(__file__).with_name("verification.json")
    )
    a = ap.parse_args()
    manifest = json.loads(a.manifest.read_text())
    features = {}
    sampled_features = 0
    maxdiff = 0.0
    checked_files = 0
    for row in manifest["files"]:
        path = a.data / row["filename"]
        assert sha(path) == row["sha256"] and path.stat().st_size == row["bytes"]
        name = path.stem
        cached = dict(np.load(a.features / (name + ".npz")))
        features[name] = cached
        runs = np.atleast_1d(
            loadmat(path, struct_as_record=False, squeeze_me=True)["data"]
        )
        raw_labels = []
        raw_flags = []
        raw_runs = []
        raw_onsets = []
        imagery = 0
        position = 0
        for r in runs:
            t = np.atleast_1d(r.trial).ravel()
            if not len(t):
                continue
            imagery += 1
            y = np.atleast_1d(r.y).astype(int).ravel()
            flags = np.atleast_1d(r.artifacts).astype(int).ravel()
            assert len(t) == 48 and r.X.shape[1] == 25 and float(r.fs) == 250
            raw_labels.extend(y.tolist())
            raw_flags.extend(flags.tolist())
            raw_runs.extend([imagery] * 48)
            raw_onsets.extend((t.astype(int) - 1).tolist())
            for k in [0, 47]:
                start = int(t[k]) - 1
                for window, (lo, hi) in WINDOWS.items():
                    raw = np.asarray(r.X[start + lo : start + hi, :22]).T
                    assert raw.shape == (22, 500) and np.isfinite(raw).all()
                    m = independent_feature(raw)
                    c = unvector(cached[window][position + k])
                    diff = float(np.max(np.abs(m - c)))
                    maxdiff = max(maxdiff, diff)
                    assert diff < 1e-8, (name, imagery, k, window, diff)
                    sampled_features += 1
            position += 48
        assert imagery == 6 and position == 288
        for name_key, values in [
            ("labels", raw_labels),
            ("artifacts", raw_flags),
            ("run", raw_runs),
            ("onset_sample", raw_onsets),
        ]:
            assert np.array_equal(cached[name_key], values)
        checked_files += 1
        print("Checked original", path.name, flush=True)
    # Reconstruct every model independently from T-session cache features.
    observed = np.load(a.results / "trial_predictions_LOCAL_ONLY.npz")
    saved = np.load(a.results / "fitted_centroids_LOCAL_ONLY.npz")
    scores = json.loads((a.results / "scores_with_confusions.json").read_text())
    checked_predictions = 0
    maximum_centroid_difference = 0.0
    for subject in range(1, 10):
        target = features[f"A{subject:02d}T"]
        held = features[f"A{subject:02d}E"]
        cal = np.flatnonzero(target["run"] == 1)
        assert np.array_equal(cal, np.arange(48))
        assert len(target["labels"][cal]) == 48 and np.array_equal(
            np.bincount(target["labels"][cal], minlength=5)[1:], [12] * 4
        )
        assert np.array_equal(observed[f"A{subject:02d}__truth"], held["labels"])
        for window in WINDOWS:
            donors = []
            for donor in range(1, 10):
                if donor == subject:
                    continue
                t = features[f"A{donor:02d}T"]
                donors.append(classmeans(t[window], t["labels"]))
            group = sum(donors) / 8
            small = classmeans(target[window][cal], target["labels"][cal])
            full = classmeans(target[window], target["labels"])
            refs = [group, (group + small) / 2, small, full]
            for model, centers in zip(MODELS, refs):
                key = f"A{subject:02d}__{window}__{model}"
                maximum_centroid_difference = max(
                    maximum_centroid_difference,
                    float(np.max(np.abs(centers - saved[key]))),
                )
                assert np.max(np.abs(centers - saved[key])) < 1e-10
                # Algebraically independent distance computation.
                x = held[window]
                dist = (
                    (x * x).sum(axis=1)[:, None]
                    - 2 * x @ centers.T
                    + (centers * centers).sum(axis=1)[None, :]
                )
                predicted = np.argmin(dist, axis=1) + 1
                assert np.array_equal(predicted, observed[key])
                checked_predictions += len(predicted)
                for cohort, mask in [
                    ("all", np.ones(288, dtype=bool)),
                    ("source_artifact_free", held["artifacts"] == 0),
                ]:
                    acc, ba, kappa, cm = stats(held["labels"][mask], predicted[mask])
                    r = next(
                        r
                        for r in scores
                        if r["subject"] == subject
                        and r["window"] == window
                        and r["model"] == model
                        and r["cohort"] == cohort
                    )
                    assert r["n"] == int(mask.sum()) and np.array_equal(
                        cm, r["confusion"]
                    )
                    assert (
                        max(
                            abs(acc - r["accuracy"]),
                            abs(ba - r["balanced_accuracy"]),
                            abs(kappa - r["kappa"]),
                        )
                        < 1e-12
                    )
    summary = json.loads((a.results / "summary.json").read_text())
    primary = []
    for subject in range(1, 10):
        rs = [
            r
            for r in scores
            if r["subject"] == subject
            and r["window"] == "imagery"
            and r["cohort"] == "all"
        ]
        primary.append(
            100
            * (
                next(r["accuracy"] for r in rs if r["model"] == "transfer_plus_48")
                - next(r["accuracy"] for r in rs if r["model"] == "transfer_only")
            )
        )
    assert np.allclose(
        primary, summary["participant_gains_percentage_points"], rtol=0, atol=1e-12
    )
    rng = np.random.default_rng(20059)
    p = np.array(primary)
    draws = np.mean(p[rng.integers(0, 9, size=(10000, 9))], axis=1)
    for key, value in [
        ("mean", math.fsum(primary) / 9),
        ("lower95", np.quantile(draws, 0.025)),
        ("upper95", np.quantile(draws, 0.975)),
    ]:
        assert abs(float(value) - summary["primary"][key]) < 1e-12
    receipt = dict(
        status="PASS",
        source_files_sha256_checked=checked_files,
        original_trial_metadata_checked=5184,
        raw_window_features_independently_checked=sampled_features,
        maximum_feature_matrix_difference=maxdiff,
        independently_refitted_model_conditions=72,
        model_trial_predictions_checked=checked_predictions,
        score_and_confusion_rows_checked=len(scores),
        maximum_centroid_difference=maximum_centroid_difference,
        method="Original MAT trial indexes/labels/flags; separate numpy.cov + scipy.linalg.logm feature calculation for first/last trial of every imagery run; independent T-only centroid refit and algebraically different distances; Counter-based scoring; paired whole-person bootstrap replay.",
        limits="Numerical and split-integrity checks on a public offline benchmark; no clinical validation, artifact-independence proof, or generalization guarantee.",
    )
    a.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
