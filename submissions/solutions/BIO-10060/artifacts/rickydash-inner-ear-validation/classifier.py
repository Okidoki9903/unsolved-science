"""Canonical variates and Mahalanobis classification in the reported historical convention."""

import numpy as np


def cva(train, labels, test, prior=None, canonical=False):
    groups = np.unique(labels)
    counts = np.array([sum(labels == g) for g in groups])
    means = np.array([train[labels == g].mean(axis=0) for g in groups])
    residual = train - means[np.searchsorted(groups, labels)]
    u, s, vt = np.linalg.svd(residual, full_matrices=False)
    eigen = s * s / (len(train) - len(groups))
    keep = eigen >= 1e-10
    whitening = vt[keep].T / np.sqrt(eigen[keep])
    white_means = means @ whitening
    white_tests = test @ whitening
    if canonical:
        grand = counts @ white_means / counts.sum()
        between = np.sqrt(counts)[:, None] * (white_means - grand)
        _, _, axes = np.linalg.svd(between, full_matrices=False)
        basis = axes[: len(groups) - 1].T
        white_means = white_means @ basis
        white_tests = white_tests @ basis
    differences = white_tests[:, None] - white_means[None, :]
    distances = (differences * differences).sum(axis=2)
    priors = (
        counts / sum(counts) if prior is None else np.array([prior[g] for g in groups])
    )
    return groups[np.argmin(distances - 2 * np.log(priors), axis=1)], int(keep.sum())
