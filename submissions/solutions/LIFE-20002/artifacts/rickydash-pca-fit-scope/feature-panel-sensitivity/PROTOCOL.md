# Predeclared feature-panel sensitivity of the PCA fitting-population effect

This comparison is registered on exact catalog parent
`7113086aad5a097d455cbcb71ea781adcb702e24`, after the supplied-embedding
numeric-provenance audit and before computing or inspecting any classifier
prediction or score from the 1,000-HVG arms below.

Already known at registration: the published 1,500-feature study outcomes,
its fixed-class macro-F1 sensitivity, and the finding that both frozen supplied
embeddings follow a legacy all-1,500-feature PCA pattern. The two H5AD files
each contain exactly 1,000 true `var/hvg` flags. No HVG-only classifier outcome
has been run or inspected for this comparison.

## Frozen inputs and software contract

- Human immune atlas SHA-256:
  `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`
- Mouse pancreatic-islet atlas SHA-256:
  `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e`
- Task source: `openproblems-bio/task_label_projection` at
  `f37b6048a071ee81280b05e4b5c582903fa6287b`
- Published all-feature evidence: human and mouse artifacts already present in
  the parent contribution, including `verify_predictions.py`.

Use the existing three one-batch holdouts in each resource, all 600 query cells
across those folds, and unchanged task-default `LogisticRegression()` and
`KNeighborsClassifier()` implementations. Pin the existing artifact software
versions and one BLAS thread. Record convergence warnings. Do not tune a method.

## Registered comparison

Cross two feature panels with two PCA fitting populations:

| Dimension | Registered levels |
|---|---|
| Feature panel | all 1,500 prepared features; the 1,000 features whose frozen `var/hvg` flag is true |
| PCA population | all 600 cells; the two reference batches only |

For every dataset, panel and fold, center the selected normalized-expression
columns in float64 on the registered fitting population and compute 50
components with a deterministic full eigendecomposition of the sample Gram
matrix. Use no whitening or additional scaling. Check that the 50th component
is separated from the excluded component and project reference and query cells
with the same fitted center and loadings.

Fit both unchanged classifiers only on reference labels and predict every query
cell. Complete and save all predictions before scoring them. The all-1,500
predictions must reproduce the frozen published predictions exactly; failure is
a hard stop rather than a reason to alter the comparison.

## Outcomes fixed before execution

For each fold, panel and method, report:

- training-only minus all-cells accuracy;
- training-only minus all-cells official macro-F1, retaining each official
  arm's true-or-predicted class universe;
- the same macro-F1 difference with one fixed union of truth and both arms'
  predicted classes; and
- the number of query labels that change between fitting populations.

Give each of the three batches equal weight within its resource. The primary
robustness statement is whether the sign of the equal-batch mean accuracy and
fixed-class macro-F1 difference is retained when moving from 1,500 prepared
features to the 1,000 frozen HVGs, separately for each dataset and method.
Report official macro-F1 unchanged as the benchmark result, even if the
fixed-class sensitivity differs. Report the panel-by-fitting-population
interaction (HVG paired difference minus all-feature paired difference) and all
fold-level directions descriptively. With only three batches per prepared
resource, make no population-level significance or biological-generality claim.

## Verification

- Preserve exact cell-level predictions, per-fold scores, component-boundary
  checks, software versions, commands and full-precision summaries.
- Test rejection of a wrong input hash, changed HVG count, duplicate cell ID,
  incomplete prediction set and forged published all-feature prediction.
- Have an independent reviewer reconstruct both panels directly from the
  frozen H5ADs without importing the implementation and compare every
  prediction and reported summary.
- Keep the existing official results intact. This sensitivity does not replace
  the task's supplied representation or establish a preferred feature panel.
