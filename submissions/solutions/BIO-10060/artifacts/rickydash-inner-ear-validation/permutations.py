"""Check how easily the historical scorer fits randomly permuted habitat labels."""

import numpy as np
from classifier import cva


def label_control(
    train, labels, seed, apparent_permutations=999, held_out_permutations=199
):
    rng = np.random.default_rng(seed)
    groups, counts = np.unique(labels, return_counts=True)
    prior = dict(zip(groups, counts / len(labels)))
    masks = [np.arange(len(labels)) != i for i in range(len(labels))]
    apparent = []
    held = []
    for j in range(apparent_permutations):
        y = rng.permutation(labels)
        pred, _ = cva(train, y, train, prior)
        apparent.append(int(sum(pred == y)))
        if j < held_out_permutations:
            correct = 0
            for i, mask in enumerate(masks):
                call, _ = cva(train[mask], y[mask], train[i : i + 1], prior)
                correct += int(call[0] == y[i])
            held.append(correct)

    def report(v):
        return dict(
            repetitions=len(v),
            minimum=min(v),
            median=float(np.median(v)),
            maximum=max(v),
            mean=float(np.mean(v)),
            quantiles_025_975=[float(i) for i in np.quantile(v, [0.025, 0.975])],
            counts={str(n): v.count(n) for n in sorted(set(v))},
        )

    return dict(seed=seed, apparent=report(apparent), leave_one_out=report(held))
