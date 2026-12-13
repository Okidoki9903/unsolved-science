# PCA fitting-population sensitivity depends on the feature panel

The direction of the PCA fitting-population effect is not fully invariant to
the feature panel. In the human immune resource, changing from all 1,500
prepared features to the 1,000 frozen HVGs reverses the equal-batch mean
Logistic Regression accuracy difference from −2.92 to +1.70 percentage points.
Its fixed-class macro-F1 difference remains negative, but shrinks from
`-0.0876` to `-0.0047`.

This comparison was [registered before any HVG-only classifier prediction or
score was computed](https://github.com/RickyDash/unsolved-science/commit/7636ca1b2306c5c32478172b05ccbae7ba96a8c3).
The previously published all-feature outcomes were known and are the fixed
anchor. Both frozen H5ADs, all folds, PCA dimensions, classifiers and scoring
rules were held fixed.

## Equal-batch mean results

Values are training-only PCA minus all-cells PCA. Accuracy is expressed in
percentage points below; F1 remains on its 0–1 scale.

| Resource | Method | Feature panel | Accuracy | Official macro-F1 | Pairwise-fixed macro-F1 | Changed labels / 600 |
|---|---|---|---:|---:|---:|---:|
| Human immune | Logistic Regression | All 1,500 | −2.92 pp | −0.0876 | −0.0876 | 222 |
| Human immune | Logistic Regression | 1,000 HVGs | +1.70 pp | −0.0019 | −0.0047 | 219 |
| Human immune | KNN | All 1,500 | −4.62 pp | −0.0728 | −0.0748 | 214 |
| Human immune | KNN | 1,000 HVGs | −1.94 pp | −0.0142 | −0.0142 | 202 |
| Mouse islet | Logistic Regression | All 1,500 | +0.87 pp | +0.0577 | +0.0299 | 21 |
| Mouse islet | Logistic Regression | 1,000 HVGs | +2.25 pp | +0.1618 | +0.1206 | 23 |
| Mouse islet | KNN | All 1,500 | −3.98 pp | −0.0891 | −0.0891 | 39 |
| Mouse islet | KNN | 1,000 HVGs | −4.02 pp | −0.0968 | −0.0968 | 35 |

Three of four mean accuracy directions and all four fixed-class macro-F1
directions are retained. The accuracy interaction is largest for human
Logistic Regression (`+0.0462`). The fixed-class macro-F1 interaction is
largest for mouse Logistic Regression (`+0.0907`, versus `+0.0829` for human);
its accuracy interaction is `+0.0138`. Mouse KNN changes little.

The official macro-F1 class universe differs between fitting arms in five of
24 dataset-by-fold-by-panel-by-method pairs. Those official scores remain the
benchmark outputs. The fixed-class values isolate the averaging-set effect and
do not replace them.

## Execution and verification

The analyzer reads the two hash-pinned public H5ADs directly and uses each
file's exact 1,000-entry `var/hvg` mask. For both feature panels it performs a
one-thread float64 Gram eigendecomposition, checks separation of the 50th
component, and fits the unchanged task-default scikit-learn classifiers using
reference labels only. All predictions are written before held-out truth is
opened for scoring.

The 4,800 regenerated all-feature predictions match the previously frozen
published predictions exactly. The run produced 9,600 predictions across
1,200 cells and 48 panel/fitting-population/classifier arms. Seven default
convergence warnings occurred, all for human Logistic Regression, and were
retained without tuning. Six mutation tests cover source identity, HVG count,
cell uniqueness, prediction completeness, frozen-anchor integrity and byte
verification.

From the parent artifact directory:

```bash
python feature-panel-sensitivity/analyze.py \
  --human-input /path/to/immune/dataset.h5ad \
  --mouse-input /path/to/mouse-pancreas/dataset.h5ad \
  --verify-existing
python -m pytest -q feature-panel-sensitivity/test_analyze.py
```

`results.json` preserves every fold, arm, class count, convergence warning and
PCA boundary. `predictions.csv.gz` contains every cell-level prediction, and
`summary.csv` is the compact mean table.

These are descriptive results from two prepared 600-cell resources with three
batches each. They show that feature-panel provenance can qualify the measured
effect of PCA fitting population; they do not identify a preferred panel,
change any official result, or establish biological generality.
