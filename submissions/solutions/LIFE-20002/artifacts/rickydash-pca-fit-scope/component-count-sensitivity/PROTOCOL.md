# Predeclared PCA component-count sensitivity

This comparison is registered on exact catalog parent
`f4c7bcf0fdc80bdcaf7da488b1a65889f617a7ac`, after the feature-panel
sensitivity and before computing or inspecting any classifier prediction or
score with fewer than 50 components.

Known at registration: all published 50-component results for the all-1,500
and frozen-1,000-HVG panels. In particular, the HVG panel reverses the human
Logistic Regression equal-batch mean accuracy difference while its fixed-class
macro-F1 difference remains negative. No 10-, 20-, 30- or 40-component outcome
has been run or inspected for this comparison.

## Fixed inputs and design

- Human immune atlas SHA-256:
  `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`
- Mouse pancreatic-islet atlas SHA-256:
  `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e`
- Task source: `openproblems-bio/task_label_projection` at
  `f37b6048a071ee81280b05e4b5c582903fa6287b`
- Feature panels: all 1,500 prepared features and the exact 1,000 true
  `var/hvg` entries in each frozen file.
- PCA fitting populations: all cells and the two reference batches only.
- Component counts: **10, 20, 30, 40 and 50**, fixed in advance as regular
  ten-component increments through the task's published dimension.
- Methods: unchanged task-default `LogisticRegression()` and
  `KNeighborsClassifier()`.

Use the same three one-batch holdouts per resource and every query cell. For
each dataset, panel, fitting population and fold, center selected normalized
expression in float64 on the registered fitting population, perform a full
symmetric eigendecomposition of the sample Gram matrix, and project with the
top `k` components. Use no whitening or additional scaling. At every `k`,
record and require a positive eigengap between the smallest included and
largest excluded components.

Fit classifiers using reference labels only and complete all predictions
before opening held-out truth for scoring. The `k=50` predictions must match
the frozen feature-panel evidence byte-for-cell; any discrepancy is a hard
failure rather than a reason to change the design.

## Registered outcomes

For every fold, panel, method and component count, report:

- training-only minus all-cells accuracy;
- training-only minus all-cells official macro-F1;
- the corresponding macro-F1 difference on one pairwise-fixed union of truth
  and both arms' predictions; and
- the number of query predictions changed between fitting populations.

Give the three batches equal weight within each prepared resource. Separately
for each dataset, feature panel, method and for accuracy and fixed-class
macro-F1:

1. report the sign at each of the five component counts;
2. report how many of the four lower-dimensional signs equal the known
   50-component sign; and
3. call the direction invariant only if all five signs are the same and
   nonzero.

Report official macro-F1 as the benchmark score even when its class universe
differs between arms. Report magnitudes and all fold-level directions without
selecting a favorable dimension. Do not average across datasets, panels or
methods and make no population-level significance claim from three batches.

## Verification and limits

- Preserve all 48,000 cell-level predictions, full-precision scores,
  component boundaries, convergence warnings, commands and software versions.
- Mutation-test the component grid, source identity, HVG count, cell IDs,
  prediction completeness, 50-component anchor and byte verification.
- Have an independent reviewer reconstruct the comparison without importing
  the implementation and verify every prediction, score and direction flag.
- Keep every prior official result intact. This experiment tests numerical and
  procedural robustness on six prepared holdouts; it does not select an
  optimal dimension or establish biological generality.
