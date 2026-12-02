#!/usr/bin/env python3
"""Bounded leakage checks using an original raw run; no classifier scores."""

from pathlib import Path
import json, argparse
import numpy as np
from scipy.io import loadmat
from extract import logcov, WINDOWS, FS


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", type=Path, default=Path(__file__).parent / "data")
    ap.add_argument(
        "--receipt",
        type=Path,
        default=Path(__file__).with_name("preprocessing_verification.json"),
    )
    a = ap.parse_args()
    runs = np.atleast_1d(
        loadmat(a.data / "A01T.mat", struct_as_record=False, squeeze_me=True)["data"]
    )
    r = next(r for r in runs if len(np.atleast_1d(r.trial).ravel()) > 0)
    x = np.asarray(r.X)
    start = int(np.atleast_1d(r.trial)[0]) - 1
    assert start == 250 and FS == 250
    pre = logcov(x[start : start + 500, :22].T)
    altered = x.copy()
    altered[start + 500 :, :] += 123456.789
    assert np.array_equal(pre, logcov(altered[start : start + 500, :22].T))
    altered = x.copy()
    altered[:, 22:] = 987654.321
    assert np.array_equal(pre, logcov(altered[start : start + 500, :22].T))
    post = logcov(x[start + 875 : start + 1375, :22].T)
    altered = x.copy()
    altered[start + 1375 :, :] -= 222222.22
    assert np.array_equal(post, logcov(altered[start + 875 : start + 1375, :22].T))
    assert np.max(np.abs(pre - logcov(10 * x[start : start + 500, :22].T))) < 1e-10
    # The weighted triangular representation preserves full-matrix distance.
    rng = np.random.default_rng(20059)
    m = rng.normal(size=(22, 22))
    m = (m + m.T) / 2
    i, j = np.triu_indices(22)
    v = m[i, j] * np.where(i == j, 1, np.sqrt(2))
    assert abs(np.sum(m * m) - np.sum(v * v)) < 1e-10
    receipt = dict(
        status="PASS",
        source="A01T.mat first imagery run, first trial",
        matlab_trial_index=int(np.atleast_1d(r.trial)[0]),
        python_zero_based_trial_index=start,
        control_sample_interval=[start, start + 500],
        cue_sample_index=start + 500,
        imagery_sample_interval=[start + 875, start + 1375],
        interval_convention="half open",
        checks=[
            "post-cue/future samples cannot change pre-cue features",
            "EOG-channel perturbation cannot change EEG features",
            "samples after imagery-window end cannot change imagery features",
            "trace-normalized features invariant to global unit scaling",
            "weighted triangular log-covariance distance equals full Frobenius distance",
        ],
        limits="Confirms bounded window implementation; does not establish absence of physiologic artifacts or anticipatory/order information.",
    )
    a.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
