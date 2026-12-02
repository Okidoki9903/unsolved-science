"""Independent Newick recount with Biopython and rational finite-tree moment verification."""

from collections import Counter, defaultdict
import csv
from fractions import Fraction as F
from io import StringIO
import itertools
import json
from pathlib import Path
import sys

from Bio import Phylo
import numpy as np
from data import ARCHIVES, newicks, sampled_mammals
from shapes import (
    IDS,
    SIZE,
    LABEL,
    critical_visits,
    critical_count_variance,
    conditional_shapes,
)


def independent_count(line, allowed=None):
    root = Phylo.read(StringIO(line), "newick").root
    order = [root]
    for node in order:
        order.extend(node.clades)
    subs = {}
    count = Counter()
    possible = Counter()
    for node in reversed(order):
        if not node.clades:
            subs[node] = (
                (1, ".") if allowed is None or node.name in allowed else (0, "")
            )
            continue
        children = [subs[ch] for ch in node.clades if subs[ch][0]]
        if len(children) < 2:
            subs[node] = children[0] if children else (0, "")
            continue
        size = sum(n for n, _ in children)
        signature = ""
        if len(children) == 2 and size <= 6 and all(shape for _, shape in children):
            signature = "(" + "".join(sorted(shape for _, shape in children)) + ")"
            count[signature] += 1
        elif 2 <= size <= 6:
            possible[size] += 1
        if len(children) > 2:
            for m in range(2, 7):
                if m < size:
                    leaves = sum(n for n, _ in children if n < m)
                    possible[m] += min(leaves // m, len(children) - 2)
        subs[node] = size, signature
    return subs[root], count, possible


def model(n, beta):
    # Enumerate all ordered splits and aggregate at unordered-shape level.
    probs = {1: {".": F(1)}}
    for m in range(2, n + 1):
        if beta == "critical":
            weights = [F(1, i * (m - i)) for i in range(1, m)]
        elif beta == "yule":
            weights = [F(1) for i in range(1, m)]
        else:
            w = [0.0, 1.0]
            for j in range(1, m):
                w.append(w[-1] * (j + beta + 1) / (j + 1))
            weights = [w[i] * w[m - i] for i in range(1, m)]
        total = sum(weights)
        d = defaultdict(lambda: F(0))
        for i, split in enumerate(weights, 1):
            for left, lp in probs[i].items():
                for right, rp in probs[m - i].items():
                    d["(" + "".join(sorted((left, right))) + ")"] += (
                        split / total * lp * rp
                    )
        probs[m] = dict(d)
    return probs


def direct_moments(p, size, nmax):
    ex = [F(0)] * (nmax + 1)
    second = ex.copy()
    ex[size] = p
    second[size] = p
    for n in range(size + 1, nmax + 1):
        split = [F(1, i * (n - i)) for i in range(1, n)]
        total = sum(split)
        ex[n] = sum((ex[i] + ex[n - i]) * w for i, w in enumerate(split, 1)) / total
        second[n] = (
            sum(
                (second[i] + second[n - i] + 2 * ex[i] * ex[n - i]) * w
                for i, w in enumerate(split, 1)
            )
            / total
        )
    return ex, [s - a * a for s, a in zip(second, ex, strict=True)]


def main(source, dest):
    rows = {
        (r["panel"], int(r["tree_index"])): r
        for r in csv.DictReader((dest / "per-tree-counts.csv").open())
    }
    codes = [independent_count(LABEL[k] + ";")[0][1] for k in IDS]
    allowed = sampled_mammals(source)
    checks = 0
    for panel in ARCHIVES:
        for index, tree in newicks(source, panel):
            (n, _), counts, poss = independent_count(
                tree, allowed if panel.startswith("mammal") else None
            )
            previous = rows[panel, index]
            assert n == int(previous["retained_leaves"])
            assert [counts[c] for c in codes] == [
                int(previous[f"shape_{k}"]) for k in IDS
            ]
            assert [poss[m] for m in range(2, 7)] == [
                int(previous[f"max_additional_clades_size_{m}"]) for m in range(2, 7)
            ]
            checks += 1
    assert checks == len(rows) == 402

    nmax = 42
    visits = critical_visits(nmax)
    variance = critical_count_variance(visits)
    laws = model(6, "critical")
    for j, (c, k) in enumerate(zip(codes, IDS, strict=True)):
        m = SIZE[k]
        p = laws[m][c]
        expected, var = direct_moments(p, m, nmax)
        for n in range(1, nmax + 1):
            assert abs(float(expected[n]) - visits[n, m - 2] * float(p) * n / m) < 1e-10
            assert abs(float(var[n]) - variance[n, j]) < 1e-9
        for beta, name in ((-1, "critical"), (0, "yule")):
            assert (
                abs(conditional_shapes(beta)[j] - float(model(6, name)[m][c])) < 1e-12
            )
    # Bring the fast divide-and-conquer solver through many splitting boundaries.
    for n in (80, 127, 245, 511, 701):
        upto = critical_visits(n)
        kernel = 1 / np.arange(n - 1, 0, -1)
        assert np.max(abs(upto[n] - kernel @ upto[1:n] / sum(kernel))) < 1e-12

    summary = json.loads((dest / "summary.json").read_text())
    score_checks = 0
    for tests in summary["six_tip_transfer"].values():
        for panel, metric in tests.items():
            beta = metric["held_out_beta"]
            probs = model(6, beta)[6]
            scores = np.log2(
                [probs[c] for c, k in zip(codes, IDS, strict=True) if SIZE[k] == 6]
            )
            observed = summary["panels"][panel]["six_tip_distribution"]["mean"]
            assert (
                abs(-np.dot(observed, scores) - metric["test_logloss_fitted_bits"])
                < 1e-10
            )
            score_checks += 1
    receipt = {
        "biopython_recounted_topologies": checks,
        "shapes_per_topology": len(codes),
        "exact_mean_and_variance_comparisons": nmax * len(codes),
        "independent_transfer_scores": score_checks,
    }
    (dest / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
