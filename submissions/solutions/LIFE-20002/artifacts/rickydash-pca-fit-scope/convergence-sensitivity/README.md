# Solver-budget sensitivity qualifies one PCA fitting-scope direction

Increasing only Logistic Regression's iteration budget from the official
default of 100 to 5,000 removed every observed convergence warning, changed
399 of 24,000 query predictions, and retained 39 of 40 predeclared
accuracy/fixed-class macro-F1 direction comparisons. The one exception is
human frozen-HVG accuracy at 30 PCs: its equal-batch training-only-minus-all-
cells difference changed from `+0.004556` to `-0.000836`.

This comparison was [registered before any higher-iteration prediction or
score was computed](https://github.com/RickyDash/unsolved-science/commit/fc29747aabbfec965ae9f8dd8a1756a0815d76b5).
It changes no official benchmark result. The `max_iter=100` outputs remain the
primary results, and absence of a warning at 5,000 iterations is not proof of
an exact optimizer solution.

## Warning and prediction changes

| Prepared resource | Default warnings | 5,000-iteration warnings | Changed predictions in default-warning fits | Changed predictions in other fits |
|---|---:|---:|---:|---:|
| Human immune | 55 / 60 | 0 / 60 | 395 / 10,870 | 0 / 1,130 |
| Mouse islet | 15 / 60 | 0 / 60 | 4 / 3,660 | 0 / 8,340 |
| **Total** | **70 / 120** | **0 / 120** | **399 / 14,530** | **0 / 9,470** |

All 24,000 regenerated default predictions exactly match the frozen component-
count evidence. All 399 changes occurred in fits that warned at the default
budget. This association is descriptive: warning status was not randomized,
and the higher budget changes an optimization stopping limit rather than the
scientific data split.

## Direction checks

For each resource, panel and component count, signs describe the equal-batch
mean training-only-minus-all-cells difference. The registered primary checks
cover accuracy and pairwise-fixed macro-F1.

| Resource | Panel | Components | Metric | Default | Higher iteration | Result |
|---|---|---:|---|---:|---:|---|
| Human immune | Frozen 1,000 HVGs | 30 | Accuracy | +0.004556 | -0.000836 | Direction changed |

The other 39 registered signs are retained. The official macro-F1 direction,
which was recorded but was not one of the 40 primary sign checks, also changes
for human all-feature 10-PC Logistic Regression: `-0.013428` becomes
`+0.002876`. Its pairwise-fixed macro-F1 remains negative (`-0.015205` to
`-0.001638`), illustrating why the previously published official and fixed-
class results are both retained.

The largest absolute shift among the 40 primary means is `+0.015007` for human
all-feature 10-PC accuracy. The corresponding official macro-F1 shift is
`+0.016304`. In the mouse resource all 20 primary signs are retained; only
four predictions change, all in the frozen-HVG panel. Its largest primary mean
shift is `+0.007662` for 20-PC frozen-HVG fixed-class macro-F1.

## Execution and checks

The run preserves 48,000 predictions: two resources, two panels, five PCA
dimensions, three held-out batches, two PCA fitting populations and two
iteration budgets. Each representation is reconstructed from the same frozen
normalized matrix used by the component-count study. Classifiers see reference
labels only, and held-out truth is opened only after all predictions are
finished and the prediction file is written.

Eleven mutation cases cover both registered budgets and the component grid, source
hash, HVG count, cell uniqueness, frozen-default anchor, complete new
predictions and byte verification. A second full execution reproduced all
three output files byte-for-byte.

An independent implementation using the same pinned SciPy full-Gram
eigendecomposition reproduced all 48,000 predictions, the compressed file
byte-for-byte, every warning flag, score and sign decision. A post hoc
numerical check then changed only the
equivalent decomposition routine. NumPy full-Gram eigendecomposition changed
26 of 24,000 higher-iteration labels across 20 human fits and retained 38 of
40 primary signs: human all-feature 10-PC fixed-class macro-F1 additionally
changed from a negative default sign to a small positive higher-iteration
mean (`+0.000260`). Direct feature-matrix SVD changed 24 higher-iteration
labels across 15 human fits and retained the pinned 39 of 40 signs. Both
alternatives reproduced every default label, warning flag and all mouse labels,
and both retained the frozen-HVG 30-PC accuracy exception. The higher-iteration
sensitivity is therefore tied to the recorded numerical implementation; the
frozen official/default evidence is stable across these three decompositions.

From the parent artifact directory:

```bash
python convergence-sensitivity/analyze.py \
  --human-input /path/to/immune/dataset.h5ad \
  --mouse-input /path/to/mouse-pancreas/dataset.h5ad \
  --verify-existing
python -m pytest -q convergence-sensitivity/test_analyze.py
```

`predictions.csv.gz` contains every cell-level prediction. `results.json`
preserves fold scores, warnings, change counts, equal-batch means and sign
checks; `summary.csv` gives the 120 equal-batch metric means. This is a
solver-budget robustness check on six prepared holdouts, not evidence for an
optimal PCA dimension, a new classifier default or biological generality.
