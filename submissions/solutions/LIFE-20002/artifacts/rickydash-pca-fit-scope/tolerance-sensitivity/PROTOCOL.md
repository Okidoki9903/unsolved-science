# Predeclared Logistic Regression stopping-tolerance sensitivity

This comparison is registered on exact catalog parent
`b628df40c4099f89c236a4cd8ca1e0b48152866d`, after the iteration-budget
sensitivity and before computing or inspecting any stricter-tolerance
prediction, score or decision margin described below.

Known at registration: the published `max_iter=100` and `max_iter=5000`
results on the registered SciPy full-Gram path. A post hoc independent check
also found that, at `max_iter=5000` and the default tolerance, NumPy full-Gram
and direct feature-matrix SVD change 26 and 24 of 24,000 human predictions
relative to SciPy. NumPy retains 38/40 primary signs and direct SVD retains
39/40; every default-iteration and mouse prediction agrees. The projected
cell-by-cell Gram matrices agree within `3.13e-14` relative Frobenius error.
No `tol=1e-8` classifier has been run or inspected in this project.

## Fixed inputs and comparison

- Human immune atlas SHA-256:
  `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`
- Mouse pancreatic-islet atlas SHA-256:
  `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e`
- Task source: `openproblems-bio/task_label_projection` at
  `f37b6048a071ee81280b05e4b5c582903fa6287b`
- Frozen iteration-budget and alternate-decomposition evidence: catalog parent
  above.

Use the same two feature panels, 10/20/30/40/50 component grid, three held-out
batches per resource and two PCA fitting populations. Reconstruct every
representation through each already documented numerical path:

1. `scipy.linalg.eigh(centered @ centered.T)` using the full spectrum;
2. `numpy.linalg.eigh(centered @ centered.T)` using the full spectrum; and
3. `scipy.linalg.svd(centered, full_matrices=False, lapack_driver="gesdd")`.

Require every regenerated SciPy/default-tolerance prediction to match the
published convergence evidence and require the two alternate default-tolerance
paths to match the frozen independent diagnostic by cell ID.

Within each representation compare:

- `LogisticRegression(max_iter=5000)` (`tol=1e-4`, the library default); and
- `LogisticRegression(max_iter=5000, tol=1e-8)`.

All other estimator parameters—including solver, penalty, C, intercept and
class handling—must remain identical. Use the same pinned software versions
and one BLAS thread. Do not tune a tolerance or select a representation after
seeing outcomes. Call the new arm "stricter-tolerance", not "converged";
warning absence or cross-path agreement would not prove an exact optimum.

Fit using reference labels only. Finish and preserve all 144,000 predictions
(72,000 per tolerance across three numerical paths) before opening held-out
truth for scoring.

## Registered outcomes

For every dataset, numerical path, panel, component count, fold, tolerance and
PCA fitting population, preserve the warning flag, maximum `n_iter_`, predicted
class and top-two probability margin for every query cell.

Report:

- default-to-stricter prediction changes for each of the 360 matched fits;
- pairwise prediction disagreements between all three numerical paths at each
  tolerance, both by fit and across the 72,000 pairwise cell comparisons;
- unanimous and non-unanimous cell counts across the three paths;
- for each path-pair disagreement, the distribution of the smaller top-two
  probability margin across the compared models (minimum, 1%, median, 99% and
  maximum) and counts at or below `1e-8`, `1e-6`, `1e-4` and `1e-2`;
- warnings and `n_iter_` distributions at both tolerances; and
- training-only minus all-cells accuracy, official macro-F1 and pairwise-fixed
  macro-F1, with equal weight for the three batches in each prepared resource.

For accuracy and pairwise-fixed macro-F1, compare the stricter-tolerance sign
with the frozen default-tolerance sign for each of the 40 dataset-by-panel-by-
component means on each numerical path. Report all 120 sign comparisons and
every exception. Separately report whether stricter tolerance decreases,
leaves unchanged or increases the number of cross-path prediction
disagreements; do not define robustness from direction alone.

The official `LogisticRegression()` results remain the benchmark outputs. Do
not replace them, recommend a new default, select a component count, or make a
population-level claim from six prepared holdouts.

## Verification and limits

- Validate exact input hashes, dataset IDs, feature/cell identity, the three
  numerical algorithms, both tolerances and the full registered key set.
- Preserve source, commands, software, predictions, margins, warning flags,
  scores and exact output hashes.
- Mutation-test both tolerances, numerical-path identifiers, component grid,
  source/HVG/cell identity, frozen anchors, prediction completeness and byte
  verification.
- Have an independent reviewer reconstruct the experiment without importing
  its implementation and verify predictions, margins, scores and sign counts.
- Treat this as a numerical stopping-rule diagnostic of the pinned software on
  six prepared holdouts, not evidence of biological generality.
