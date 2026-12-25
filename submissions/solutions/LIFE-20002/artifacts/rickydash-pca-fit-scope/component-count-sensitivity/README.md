# PCA fitting-population directions vary with component count

The direction of the measured fitting-population effect is not generally
invariant to PCA dimension. Across the prespecified 10, 20, 30, 40 and 50
components, 10 of 16 dataset-by-panel-by-method-by-metric direction series are
invariant. Six change sign at least once.

This comparison was [registered before any lower-dimensional classifier
prediction or score was computed](https://github.com/RickyDash/unsolved-science/commit/880636b536a49a32e4d881e9a7f2fbf6c4bc7284).
All 50-component results were known anchors. No dimension was selected after
examining an outcome.

## Direction sequences

Signs below follow component counts `10, 20, 30, 40, 50` and describe the
equal-batch mean training-only-minus-all-cells difference. Fixed F1 uses one
class universe for both fitting arms.

| Resource | Method | Panel | Accuracy signs | Fixed-class macro-F1 signs |
|---|---|---|---|---|
| Human immune | Logistic Regression | All 1,500 | `-++--` | `-----` |
| Human immune | Logistic Regression | 1,000 HVGs | `-++-+` | `-+---` |
| Human immune | KNN | All 1,500 | `-----` | `-----` |
| Human immune | KNN | 1,000 HVGs | `-++--` | `-----` |
| Mouse islet | Logistic Regression | All 1,500 | `+++++` | `-++++` |
| Mouse islet | Logistic Regression | 1,000 HVGs | `+++++` | `-++++` |
| Mouse islet | KNN | All 1,500 | `-----` | `-----` |
| Mouse islet | KNN | 1,000 HVGs | `-----` | `-----` |

The previously observed human Logistic Regression feature-panel disagreement
is specific to 50 components in this grid. At 10 and 40 components both panels
have negative mean accuracy differences; at 20 and 30 both are positive; only
at 50 are all-feature negative and HVG positive.

Human KNN fixed-class macro-F1 remains negative at every dimension and in both
panels, but HVG accuracy is positive at 20 and 30 components. The 30-component
mean is only `+1.17e-5`, so its positive sign is descriptively fragile in
magnitude even though its full-precision value is retained. Mouse KNN is
negative throughout. Mouse Logistic Regression accuracy is positive throughout,
while fixed-class macro-F1 is negative at 10 components and positive from 20
through 50 in both panels.

At 10 components, the corresponding official mouse Logistic Regression
macro-F1 differences are positive (`+0.0151` all-feature and `+0.0286` HVG)
because the official averaging class sets vary by arm. Their pairwise-fixed
differences are negative (`-0.0260` and `-0.0071`). These are the only two of
40 equal-batch means where the official and fixed-class macro-F1 signs differ.

## Execution and checks

The registered run produced 48,000 cell-level predictions for both resources,
both feature panels, both PCA fitting populations, both classifiers and all
five dimensions. Every one of the 9,600 50-component predictions exactly
matches the frozen feature-panel evidence.

For each fold and panel, the analyzer performs one full float64 symmetric Gram
eigendecomposition and derives every registered nested top-`k` representation
from it. All 80 included/excluded component boundaries have positive gaps.
Held-out truth is opened only after all predictions are written. Exact
confusion-count scoring retains official macro-F1 and a pairwise-fixed
sensitivity.

Seventy of 120 Logistic Regression arm fits emit the unchanged default
convergence warning; KNN emits none. These warnings are preserved without
post-outcome tuning and materially limit any causal interpretation of small or
dimension-specific Logistic Regression differences. The result is a robustness
diagnostic of the task defaults, not an optimized classifier comparison.

Eight mutation tests cover the registered runtime dimension grid, source
identity, HVG count, cell uniqueness, anchor completeness, anchor prediction
integrity, new-prediction completeness and byte verification.

From the parent artifact directory:

```bash
python component-count-sensitivity/analyze.py \
  --human-input /path/to/immune/dataset.h5ad \
  --mouse-input /path/to/mouse-pancreas/dataset.h5ad \
  --verify-existing
python -m pytest -q component-count-sensitivity/test_analyze.py
```

`predictions.csv.gz` preserves every cell-level output, `results.json` contains
all fold scores, warnings, eigengaps and direction checks, and `summary.csv`
contains the 40 equal-batch means. Existing official results remain intact.
These six prepared holdouts do not support an optimal-dimension or biological-
generality claim.
