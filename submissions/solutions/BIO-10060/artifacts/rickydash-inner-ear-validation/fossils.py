"""Fossil analogue sensitivity and nonparametric ranks in the sampled reference taxa."""

import numpy as np
from scipy.spatial.distance import cdist

from classifier import cva
from validation import pc_classifier, ridge
from shapes import aligned


def fossil_checks(ids, raw, eco):
    labels = np.array([eco[k]["ecology"] for k in ids])
    f = int(np.flatnonzero(labels == "Unknown")[0])
    mask = np.arange(len(labels)) != f
    full = aligned(raw)
    u, s, _ = np.linalg.svd(full - full.mean(axis=0), full_matrices=False)
    spaces = {
        "first_2_shape_PCs": u[:, :2] * s[:2],
        "first_10_geometry_PCs": u[:, :10] * s[:10],
        "full_labyrinth": full,
    }
    info = {}
    for mode, X in spaces.items():
        D = cdist(X, X)
        np.fill_diagonal(D, np.inf)
        ordered = np.argsort(D[f])[:7]
        details = {}
        for label in np.unique(labels[mask]):
            assigned = labels.copy()
            assigned[f] = label
            within = assigned[:, None] == assigned[None, :]
            score = np.where(within, D, np.inf).min(1) / np.where(
                ~within, D, np.inf
            ).min(1)
            group = assigned == label
            numer = int(sum(group & (score >= score[f] - 1e-12)))
            denom = int(sum(group))
            details[label] = dict(
                numerator=numer, denominator=denom, rank_fraction=numer / denom
            )
        isolation = D.min(1)
        info[mode] = dict(
            nearest=[
                dict(
                    code=ids[i],
                    species=eco[ids[i]]["species"],
                    habitat=labels[i],
                    distance=float(D[f, i]),
                )
                for i in ordered
            ],
            pooled_isolation_rank=int(sum(isolation >= isolation[f] - 1e-12)),
            pooled_rank_denominator=len(labels),
            classwise_distance_ranks=details,
        )
    projection = aligned(raw[mask], raw[f : f + 1])
    train, test = projection[:-1], projection[-1:]
    y = labels[mask]
    calls = dict(
        full_historical_distance=cva(train, y, test)[0][0],
        ten_training_shape_PCs=pc_classifier(train, y, test, 10)[0],
        ridge_0_1=ridge(train, y, test, 0.1)[0],
        ridge_0_5=ridge(train, y, test, 0.5)[0],
        ridge_1=ridge(train, y, test, 1)[0],
    )
    return dict(
        fossil=eco[ids[f]]["species"],
        reference_count=int(mask.sum()),
        classifiers=calls,
        reference_spaces=info,
    )
