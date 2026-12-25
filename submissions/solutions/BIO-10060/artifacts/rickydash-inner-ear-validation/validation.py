"""Compare held-out habitats with the published in-sample classification."""

from collections import Counter
import io
from itertools import combinations

from Bio import Phylo
import numpy as np

from classifier import cva
from shapes import aligned


def ridge(train, labels, test, shrinkage):
    groups = np.unique(labels)
    n = np.array([sum(labels == g) for g in groups])
    means = np.array([train[labels == g].mean(axis=0) for g in groups])
    rows = train - means[np.searchsorted(groups, labels)]
    _, s, v = np.linalg.svd(rows, full_matrices=False)
    eigen = s * s / (len(labels) - len(groups))
    scale = eigen.sum() / train.shape[1]
    penalty = shrinkage * scale

    def distance(row):
        d = row - means
        sub = d @ v.T
        residual = np.maximum(0, (d * d).sum(1) - (sub * sub).sum(1))
        return (sub * sub / ((1 - shrinkage) * eigen + penalty)).sum(
            1
        ) + residual / penalty

    D = np.array([distance(t) for t in test])
    return groups[np.argmin(D - 2 * np.log(n / sum(n)), axis=1)]


def pc_classifier(train, labels, test, n_components):
    mean = train.mean(axis=0)
    axes = np.linalg.svd(train - mean, full_matrices=False)[2][:n_components].T
    return cva((train - mean) @ axes, labels, (test - mean) @ axes)[0]


def summary(actual, predicted):
    actual = np.asarray(actual)
    predicted = np.asarray(predicted)
    groups = np.unique(actual)
    recall = {
        k: sum((actual == k) & (predicted == k)) / sum(actual == k) for k in groups
    }
    return dict(
        n=len(actual),
        correct=int(sum(actual == predicted)),
        accuracy=float(np.mean(actual == predicted)),
        balanced_accuracy=float(np.mean(list(recall.values()))),
        recall={k: float(v) for k, v in recall.items()},
    )


def topology(ids, trees):
    for newick in trees:
        tree = Phylo.read(io.StringIO(newick), "newick")
        tips = {t.name for t in tree.get_terminals()}
        if set(ids) <= tips:
            return np.array([[tree.distance(a, b) for b in ids] for a in ids])
    raise ValueError("Published phylogenies do not contain the required taxa")


def expanded_cross_validation(ids, raw, ecology, trees, extant_only=False):
    known = [
        i
        for i, k in enumerate(ids)
        if ecology[k]["ecology"] != "Unknown" and (not extant_only or k != "Platec")
    ]
    names = np.array(ids)[known]
    labels = np.array([ecology[k]["ecology"] for k in names])
    shape = raw[known]
    phy = topology(names, trees)
    np.fill_diagonal(phy, np.inf)
    records = []
    for k in [0, 1, 3, 5]:
        for i, testid in enumerate(names):
            in_train = np.ones(len(names), dtype=bool)
            if k:
                cutoff = np.partition(phy[i], k - 1)[k - 1]
                # Dated tree lengths were rounded. Retain identical-depth ties as one neighborhood.
                in_train = phy[i] > cutoff + 1e-4
            in_train[i] = False
            lab = labels[in_train]
            if len(np.unique(lab)) < 2:
                single_label = lab[0] if len(lab) else "No reference taxa"
                predictions = {
                    m: single_label
                    for m in (
                        "historical_metric",
                        "ten_training_shape_PCs",
                        "ridge_0.1",
                        "ridge_0.5",
                        "ridge_1",
                        "nearest_shape",
                        "nearest_tree_tip",
                    )
                }
            else:
                coord = aligned(shape[in_train], shape[i : i + 1])
                train = coord[:-1]
                test = coord[-1:]
                guess, _ = cva(train, lab, test)
                predictions = {
                    "historical_metric": guess[0],
                    "ten_training_shape_PCs": pc_classifier(train, lab, test, 10)[0],
                    "ridge_0.1": ridge(train, lab, test, 0.1)[0],
                    "ridge_0.5": ridge(train, lab, test, 0.5)[0],
                    "ridge_1": ridge(train, lab, test, 1)[0],
                }
                nearest = np.linalg.norm(test - train, axis=1).argmin()
                predictions["nearest_shape"] = lab[nearest]
                nearest_phy = phy[i, in_train]
                near = lab[nearest_phy <= nearest_phy.min() + 1e-4]
                counts = Counter(near)
                predictions["nearest_tree_tip"] = min(
                    counts, key=lambda g: (-counts[g], g)
                )
            for model, call in predictions.items():
                records.append(
                    dict(
                        specimen=testid,
                        historical_habitat=labels[i],
                        neighbours_removed=k,
                        train_n=int(in_train.sum()),
                        model=model,
                        predicted=call,
                    )
                )
    performance = {}
    for k in [0, 1, 3, 5]:
        performance[str(k)] = {}
        for model in sorted({r["model"] for r in records}):
            rows = [
                r
                for r in records
                if r["neighbours_removed"] == k and r["model"] == model
            ]
            performance[str(k)][model] = summary(
                [r["historical_habitat"] for r in rows], [r["predicted"] for r in rows]
            )
            performance[str(k)][model]["with_reference_taxa"] = sum(
                r["train_n"] > 0 for r in rows
            )
            performance[str(k)][model]["training_sizes"] = [
                min(r["train_n"] for r in rows),
                max(r["train_n"] for r in rows),
            ]
    return records, performance


def historical_scores(ids, raw, ecology, arch):
    full, steps = aligned(raw, return_steps=True)
    u, s, _ = np.linalg.svd(full - full.mean(axis=0), full_matrices=False)
    pca = None
    if arch:
        reference = np.array([arch[k] for k in ids])
        pc = u[:, :10] * s[:10]
        signs = np.sign((pc * reference).sum(axis=0))
        rms = np.linalg.norm(pc * signs - reference) / np.linalg.norm(reference)
        pca = dict(
            specimens=len(ids),
            published_entries=reference.size,
            max_absolute_error=float(np.abs(pc * signs - reference).max()),
            relative_RMS_error=float(rms),
        )
        assert rms < 1e-11
    labels = np.array([ecology[k]["ecology"] for k in ids])
    known = labels != "Unknown"
    names = np.array(ids)[known]
    train = full[known]
    lab = labels[known]
    group, n = np.unique(lab, return_counts=True)
    priors = dict(zip(group, n / sum(n)))
    res, rank = cva(train, lab, train, priors)
    res_can, _ = cva(train, lab, train, priors, True)
    assert np.array_equal(res, res_can)
    hold = []
    for i in range(len(lab)):
        mask = np.arange(len(lab)) != i
        p, _ = cva(train[mask], lab[mask], train[i : i + 1], priors)
        c, _ = cva(train[mask], lab[mask], train[i : i + 1], priors, True)
        assert p[0] == c[0]
        hold.append(p[0])
    rows = [
        dict(specimen=k, ecology=g, apparent=p, leave_one_out=v)
        for k, g, p, v in zip(names, lab, res, hold)
    ]
    sval = np.linalg.svd(train - train.mean(axis=0), compute_uv=False)
    info = dict(
        apparent=summary(lab, res),
        leave_one_out=summary(lab, hold),
        within_covariance_rank=rank,
        affine_design_rank=int(
            np.linalg.matrix_rank(np.column_stack((np.ones(len(train)), train)))
        ),
        smallest_nonzero_centered_singular_value=float(sval[-2]),
        alignment_steps=steps,
        archived_PCs=pca,
    )
    return rows, info, train, lab
