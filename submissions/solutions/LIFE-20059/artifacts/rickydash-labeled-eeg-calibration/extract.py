#!/usr/bin/env python3
"""Extract strictly window-local log-covariance features from original MAT files.

Derived participant features are a local intermediate and must not be redistributed.
"""

from pathlib import Path
import argparse, json, hashlib
import numpy as np
from scipy.io import loadmat
from scipy.signal import butter, sosfiltfilt

FS = 250
WINDOWS = {"imagery": (3.5, 5.5), "pre_cue": (0.0, 2.0)}
SHRINKAGE = 0.1
CHANNELS = 22
SOS = butter(4, [8, 30], btype="bandpass", fs=FS, output="sos")
TRIU = np.triu_indices(CHANNELS)
WEIGHTS = np.where(TRIU[0] == TRIU[1], 1.0, np.sqrt(2.0))


def logcov(window):
    """Accept only the 22 x 500 samples belonging to this window."""
    assert window.shape == (22, 500) and np.isfinite(window).all()
    x = np.asarray(window, dtype=np.float64)
    x = x - x.mean(axis=1, keepdims=True)
    x = sosfiltfilt(SOS, x, axis=1)
    x = x - x.mean(axis=1, keepdims=True)
    c = x @ x.T / (x.shape[1] - 1)
    trace = np.trace(c)
    assert np.isfinite(trace) and trace > 0
    c = (1 - SHRINKAGE) * (c / trace) + (SHRINKAGE / CHANNELS) * np.eye(CHANNELS)
    eig, v = np.linalg.eigh(c)
    assert eig.min() > 0
    log = (v * np.log(eig)) @ v.T
    return log[TRIU] * WEIGHTS


def file_sha(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def extract_file(path, expected_sha=None):
    if expected_sha:
        assert file_sha(path) == expected_sha, f"Unexpected input {path.name}"
    runs = np.atleast_1d(loadmat(path, struct_as_record=False, squeeze_me=True)["data"])
    feature = {w: [] for w in WINDOWS}
    labels = []
    flags = []
    run_ids = []
    onsets = []
    raw_run_ids = []
    audit = []
    dropped = []
    imagery_runs = 0
    calibration_seconds = None
    for physical_idx, run in enumerate(runs):
        assert float(run.fs) == FS
        trial = np.atleast_1d(run.trial).ravel()
        if len(trial) == 0:
            audit.append(
                {
                    "physical_run": physical_idx + 1,
                    "type": "non-imagery calibration",
                    "trials": 0,
                    "samples": int(np.asarray(run.X).shape[0]),
                }
            )
            continue
        imagery_runs += 1
        starts = trial.astype(np.int64) - 1
        assert np.array_equal(starts + 1, trial) and (np.diff(starts) > 0).all()
        y = np.atleast_1d(run.y).astype(int).ravel()
        artifact = np.atleast_1d(run.artifacts).astype(int).ravel()
        assert len(starts) == len(y) == len(artifact) == 48
        assert np.array_equal(np.bincount(y, minlength=5)[1:], [12] * 4)
        assert set(artifact) <= {0, 1}
        x = np.asarray(run.X)
        assert x.ndim == 2 and x.shape[1] == 25
        kept = 0
        for ti, (start, label, flag) in enumerate(zip(starts, y, artifact)):
            segments = {
                w: x[start + int(lo * FS) : start + int(hi * FS), :CHANNELS].T
                for w, (lo, hi) in WINDOWS.items()
            }
            if any(
                z.shape != (22, 500) or not np.isfinite(z).all()
                for z in segments.values()
            ):
                dropped.append(
                    dict(
                        physical_run=physical_idx + 1,
                        imagery_run=imagery_runs,
                        trial_in_run=ti + 1,
                        reason="incomplete or nonfinite paired window",
                    )
                )
                continue
            for w, z in segments.items():
                feature[w].append(logcov(z))
            labels.append(int(label))
            flags.append(int(flag))
            run_ids.append(imagery_runs)
            raw_run_ids.append(physical_idx + 1)
            onsets.append(int(start))
            kept += 1
        if imagery_runs == 1:
            calibration_seconds = float((starts[-1] - starts[0]) / FS + 6)
        audit.append(
            dict(
                physical_run=physical_idx + 1,
                imagery_run=imagery_runs,
                type="imagery",
                trials=48,
                kept=kept,
                artifact_flags=int(artifact.sum()),
                class_counts=[int(v) for v in np.bincount(y, minlength=5)[1:]],
                samples=int(x.shape[0]),
                first_trial_matlab_index=int(trial[0]),
            )
        )
    assert imagery_runs == 6
    out = {w: np.asarray(v) for w, v in feature.items()}
    out.update(
        labels=np.array(labels),
        artifacts=np.array(flags),
        run=np.array(run_ids),
        physical_run=np.array(raw_run_ids),
        onset_sample=np.array(onsets),
    )
    assert len(labels) + len(dropped) == 288
    record = dict(
        filename=path.name,
        imagery_runs=imagery_runs,
        raw_trials=288,
        retained_trials=len(labels),
        dropped=dropped,
        artifact_flags_retained=int(sum(flags)),
        calibration_run_seconds=calibration_seconds,
        runs=audit,
    )
    return out, record


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", type=Path, default=Path(__file__).parent / "data")
    ap.add_argument(
        "--manifest", type=Path, default=Path(__file__).with_name("data_manifest.json")
    )
    ap.add_argument("--cache", type=Path, default=Path(__file__).parent / "features")
    ap.add_argument(
        "--audit", type=Path, default=Path(__file__).with_name("data_audit.json")
    )
    a = ap.parse_args()
    a.cache.mkdir(exist_ok=True, parents=True)
    manifest = json.loads(a.manifest.read_text())
    records = []
    for f in manifest["files"]:
        out, rec = extract_file(a.data / f["filename"], f["sha256"])
        np.savez_compressed(a.cache / (Path(f["filename"]).stem + ".npz"), **out)
        records.append(rec)
        print(
            "Extracted",
            f["filename"],
            rec["retained_trials"],
            "trials;",
            rec["artifact_flags_retained"],
            "flags",
            flush=True,
        )
    result = dict(
        protocol="protocol.md",
        channels=22,
        excluded_eog_channels=3,
        sampling_rate=250,
        windows=WINDOWS,
        bandpass=[8, 30],
        butterworth_order=4,
        shrinkage=SHRINKAGE,
        files=records,
        total_raw_trials=sum(x["raw_trials"] for x in records),
        total_retained_trials=sum(x["retained_trials"] for x in records),
    )
    a.audit.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
