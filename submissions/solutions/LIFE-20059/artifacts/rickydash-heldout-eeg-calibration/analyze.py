"""Decode left vs right hand imagery after a separate, unlabeled calibration minute."""
import argparse
import csv
import hashlib
import json
from pathlib import Path

import edfio
import numpy as np
from scipy.linalg import eigh
from scipy.signal import butter, sosfilt
from sklearn.discriminant_analysis import LinearDiscriminantAnalysis

from fetch import MANIFEST_HASH, RUNS

CHANNELS = ("fc3", "fcz", "fc4", "c3", "cz", "c4", "cp3", "cpz", "cp4")
ARMS = ("uncalibrated", "eyes_open", "eyes_closed", "task_unlabeled")
SEED = 20261202


class Ineligible(Exception):
    """The public recording fails a prespecified eligibility rule."""


def load_signal(path, expected_digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected_digest:
        raise RuntimeError(f"Integrity check failed for {path}")
    recording = edfio.read_edf(raw)
    names = {s.label.rstrip(".").lower(): s for s in recording.signals}
    if not set(CHANNELS) <= set(names):
        raise Ineligible(f"{path.stem} is missing required electrodes")
    signals = [names[name] for name in CHANNELS]
    rates = {s.sampling_frequency for s in signals}
    units = {s.physical_dimension for s in signals}
    if len(rates) != 1 or units != {"uV"}:
        raise Ineligible(f"{path.stem} has inconsistent rates or physical units")
    rate = rates.pop()
    x = np.stack([s.data for s in signals])
    if not np.isfinite(x).all():
        raise Ineligible(f"{path.stem} contains a nonfinite signal")
    bandpass = butter(4, (8, 30), btype="bandpass", fs=rate, output="sos")
    return sosfilt(bandpass, x, axis=1), rate, recording.annotations


def shrink(covariance):
    dim = covariance.shape[0]
    return 0.99 * covariance + 0.01 * np.eye(dim) * (np.trace(covariance) / dim)


def aligner(signal, rate):
    if signal.shape[1] < round(60 * rate):
        raise Ineligible("less than 60 seconds of calibration")
    covariance = np.cov(signal[:, round(2 * rate):round(60 * rate)])
    if np.trace(covariance) <= 0:
        raise Ineligible("zero total calibration variance")
    values, vectors = eigh(shrink(covariance))
    return (vectors * (values ** -0.5)) @ vectors.T


def participant(data, number, checksums):
    sid = f"S{number:03}"
    references = [np.eye(len(CHANNELS))]
    covariances, labels, runs, onsets = [], [], [], []
    for run in RUNS:
        rel = f"{sid}/{sid}R{run:02}.edf"
        x, rate, cues = load_signal(data / rel, checksums[rel])
        if run in (1, 2, 4):
            try:
                references.append(aligner(x, rate))
            except Ineligible as exc:
                raise Ineligible(f"run {run}: {exc}") from exc
            continue
        classes = set()
        for event in cues:
            if event.text not in ("T1", "T2") or event.duration is None or event.duration < 3.5:
                continue
            start = round((event.onset + 0.5) * rate)
            stop = round((event.onset + 3.5) * rate)
            if start < 0 or stop > x.shape[1]:
                continue
            cov = np.cov(x[:, start:stop])
            if np.trace(cov) <= 0:
                continue
            label = int(event.text == "T2")
            covariances.append(cov)
            labels.append(label)
            runs.append(run)
            onsets.append(event.onset)
            classes.add(label)
        if classes != {0, 1}:
            raise Ineligible(f"run {run} lacks valid trials of both classes")
    return np.stack(covariances), np.array(references), labels, runs, onsets


def csp_predict(train_c, y_train, test_c):
    normalized = train_c / np.trace(train_c, axis1=1, axis2=2)[:, None, None]
    c0, c1 = [shrink(normalized[y_train == label].mean(axis=0)) for label in (0, 1)]
    _, vectors = eigh(c1, c0 + c1)
    filters = vectors[:, [0, 1, -2, -1]]

    def features(covariances):
        variance = np.einsum("ik,nij,jk->nk", filters, covariances, filters, optimize=True)
        proportions = variance / variance.sum(axis=1, keepdims=True)
        return np.log(np.maximum(proportions, np.finfo(float).tiny))

    model = LinearDiscriminantAnalysis(solver="lsqr", shrinkage="auto", priors=[0.5, 0.5])
    model.fit(features(train_c), y_train)
    return model.predict(features(test_c)).astype(int)


def subject_accuracy(y, predictions, people, ids):
    return np.array([
        np.mean([(predictions[(people == p) & (y == c)] == c).mean() for c in (0, 1)])
        for p in ids
    ])


def quantiles(values):
    return [float(v) for v in np.quantile(values, [0.025, 0.975])]


def write_csv(path, header, rows):
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--quality-sensitivity", action="store_true",
                        help="Repeat the fit without six participants flagged in prior work.")
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    manifest = (args.data / "SHA256SUMS.txt").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != MANIFEST_HASH:
        raise RuntimeError("Source manifest digest does not match the pinned PhysioNet release")
    checksums = {p.strip().lstrip("*"): h for h, p in (line.split(None, 1) for line in manifest.decode().splitlines())}
    features = {name: [] for name in ARMS}
    labels, subjects, runs, onsets, exclusions = [], [], [], [], {}
    for sid in range(1, 110):
        if args.quality_sensitivity and sid in {38, 88, 89, 92, 100, 104}:
            exclusions[str(sid)] = "published recording-quality sensitivity"
            continue
        try:
            covs, references, local_y, local_runs, local_onsets = participant(args.data, sid, checksums)
        except Ineligible as exc:
            exclusions[str(sid)] = str(exc)
            continue
        for name, matrix in zip(ARMS, references, strict=True):
            features[name].append(matrix @ covs @ matrix.T)
        subjects.extend([sid] * len(local_y))
        labels.extend(local_y)
        runs.extend(local_runs)
        onsets.extend(local_onsets)
    y, people, runs, onsets = map(np.array, (labels, subjects, runs, onsets))
    test = (people % 3) == 0
    train = ~test
    test_ids = np.unique(people[test])
    if np.intersect1d(people[train], people[test]).size:
        raise RuntimeError("Subject split overlaps")

    scores, predictions = {}, {}
    for name in ARMS:
        features[name] = np.concatenate(features[name])
        cs = features[name]
        pred = csp_predict(cs[train], y[train], cs[test])
        predictions[name] = pred
        scores[name] = subject_accuracy(y[test], pred, people[test], test_ids)

    rng = np.random.default_rng(SEED)
    bootstrap_ids = rng.integers(len(test_ids), size=(20000, len(test_ids)))
    means = {key: {"mean": float(a.mean()), "ci95": quantiles(a[bootstrap_ids].mean(axis=1))}
             for key, a in scores.items()}
    contrasts = {}
    for a, b in (("eyes_open", "uncalibrated"), ("eyes_closed", "uncalibrated"),
                 ("task_unlabeled", "uncalibrated"), ("task_unlabeled", "eyes_open"), ("eyes_closed", "eyes_open")):
        delta = scores[a] - scores[b]
        contrasts[f"{a}_minus_{b}"] = {
            "mean": float(delta.mean()), "ci95": quantiles(delta[bootstrap_ids].mean(axis=1)),
            "improved": int(np.sum(delta > 1e-10)), "tied": int(np.sum(abs(delta) <= 1e-10)),
            "worsened": int(np.sum(delta < -1e-10)),
        }

    delta = scores["eyes_open"] - scores["uncalibrated"]
    rng = np.random.default_rng(SEED)
    flips = rng.choice([-1, 1], size=(100000, len(delta)))
    sign_p = (1 + np.sum(np.abs((flips * delta).mean(axis=1)) >= abs(delta.mean()) - 1e-14)) / 100001

    rng = np.random.default_rng(SEED)
    group_keys = people[train] * 100 + runs[train]
    group_indices = [np.flatnonzero(group_keys == key) for key in np.unique(group_keys)]
    train_cov = features["eyes_open"][train]
    test_cov = features["eyes_open"][test]
    perm_scores = []
    for _ in range(100):
        shuffled = y[train].copy()
        for ix in group_indices:
            shuffled[ix] = rng.permutation(shuffled[ix])
        pred = csp_predict(train_cov, shuffled, test_cov)
        perm_scores.append(subject_accuracy(y[test], pred, people[test], test_ids).mean())

    out = {
        "problem_id": "LIFE-20059", "source_version": "PhysioNet EEGMMIDB 1.0.0",
        "seed": SEED, "eligible_train_subjects": sorted(map(int, np.unique(people[train]))),
        "eligible_test_subjects": list(map(int, test_ids)), "excluded": exclusions,
        "train_trials": int(train.sum()), "test_trials": int(test.sum()),
        "accuracy": means, "paired_contrasts": contrasts, "primary_sign_flip_p": float(sign_p),
        "shuffled_training_label_control": {
            "permutations": 100, "mean": float(np.mean(perm_scores)), "central95": quantiles(perm_scores),
            "minimum": float(min(perm_scores)), "maximum": float(max(perm_scores)),
        },
    }
    (args.output / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    write_csv(args.output / "participants.csv", ["participant", "test_trials", *ARMS],
              ((int(p), int((people[test] == p).sum()), *(scores[k][i] for k in ARMS)) for i, p in enumerate(test_ids)))
    write_csv(args.output / "predictions.csv", ["participant", "run", "cue_onset_s", "true_right", *ARMS],
              zip(people[test], runs[test], onsets[test], y[test], *(predictions[k] for k in ARMS), strict=True))
    print(json.dumps({k: v for k, v in out.items() if not k.startswith("eligible")}, indent=2))


if __name__ == "__main__":
    main()
