# Predeclared fixed-class sensitivity of the PCA fitting-scope comparison

This analysis is registered after the human immune and mouse pancreatic-islet
prediction vectors and official scores were published at commit
`6aaa252a6bf05bac311033a72c72e65200c1bc09`. It asks how much of each reported
macro-F1 difference arises because the official implementation derives its
averaging classes separately from the observed truth and predictions in each
arm.

Do not refit PCA or a classifier. Use the frozen `predictions.csv.gz` files and
the raw score H5ADs already published for both resources. Analyze the twelve
matched training-only-versus-all-cell PCA pairs: two datasets, three held-out
batches and two methods.

For a pair, let `T` be the held-out truth-label set, `A` the all-cell-PCA
prediction-label set and `R` the training-only-PCA prediction-label set.
Recompute per-class F1 from integer TP, FP and FN counts.

## Fixed universes

1. **Primary pairwise universe.** Use `U = T union A union R` for both arms.
   This retains every class that contributes to either official arm while
   preventing the class denominator from changing within the pair.
2. **Secondary dataset-truth universe.** Use all ground-truth cell types found
   among the 600 prepared cells of that dataset for both arms, methods and
   folds. A class absent from both the fold truth and an arm's predictions
   contributes zero under the current scikit-learn convention. This provides
   one stable reporting universe across the full prepared resource.

For each pair, report the official macro-F1 change, both fixed-universe
changes, the class-set component
`official change - primary fixed-universe change`, the three input set sizes,
the primary and dataset-wide universe sizes, and the labels present in only one
arm's official universe. Changes are training-only minus all-cell PCA.

Report equal-batch means for each dataset and method. Preserve the official
accuracy and macro-F1 results as the benchmark outputs. The sensitivity values
are explanatory analyses and do not replace the official metric.

## Verification and interpretation

- Recompute the published official macro-F1 for all 24 arms within 1e-12 before
  deriving sensitivities.
- Check every cell ID, truth label and prediction against the archived raw H5AD
  evidence and reject duplicate or missing cells.
- Compute the primary results twice: once with exact rational counts and once
  with scikit-learn using an explicit ordered `labels` argument.
- Record per-class TP, FP, FN, support and F1 for the primary universe so that
  every class-set component can be audited.
- Add mutation tests for a changed prediction, changed truth, duplicate cell,
  omitted class and a forged summary.
- Have an independent reviewer reproduce all pairwise values from the frozen
  evidence without importing the analysis implementation.

A class-set component of either sign is reportable. Its magnitude is descriptive
and must not be converted into a percentage attribution when the official
difference is near zero. Conclusions are bounded to these two prepared datasets,
their frozen predictions and the official observed-class macro-F1 convention.
