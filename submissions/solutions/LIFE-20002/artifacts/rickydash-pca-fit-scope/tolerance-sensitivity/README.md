# Stricter tolerance removes numerical-path label disagreements

At `max_iter=5000`, reducing Logistic Regression's stopping tolerance from the
library default `1e-4` to `1e-8` made all 24,000 predictions identical across
SciPy full-Gram eigendecomposition, NumPy full-Gram eigendecomposition and
direct feature-matrix SVD. At default tolerance, the same paths have 76
pairwise disagreements among 72,000 comparisons, representing 38 non-unanimous
cell contexts.

This comparison was [registered before any stricter-tolerance prediction,
score or margin was computed](https://github.com/RickyDash/unsolved-science/commit/34df480ca8a90b47a62c6f2ed23188300a2acd4d).
It does not change the official `LogisticRegression()` outputs, select a new
default or establish an exact optimizer solution.

The immutable protocol's prior-result summary says "24,000 human predictions."
The correct denominator is 24,000 contexts across both resources, including
12,000 human contexts; every prior numerical-path change was human. This
[denominator correction](REGISTRATION-NOTE.md) was recorded without altering
the registered comparisons.

## Prediction portability

| Tolerance | Pairwise disagreements | Non-unanimous contexts | Warnings | Observed iteration range |
|---|---:|---:|---:|---:|
| Default `1e-4` | 76 / 72,000 | 38 / 24,000 | 0 / 360 | 43–576 |
| Stricter `1e-8` | 0 / 72,000 | 0 / 24,000 | 0 / 360 | 202–1,874 |

Each cell context fixes the dataset, held-out batch, feature panel, component
count and PCA fitting population. The 72,000 comparisons are the three
numerical-path pairs for 24,000 contexts at each tolerance.

The stricter stopping rule changes predictions relative to each path's own
default-tolerance output:

| Prepared resource | SciPy Gram | NumPy Gram | Direct SVD |
|---|---:|---:|---:|
| Human immune | 61 | 71 | 65 |
| Mouse islet | 18 | 18 | 18 |
| **Total** | **79** | **89** | **83** |

All three stricter-tolerance paths produce the same final labels even though
their default-tolerance starting predictions differ in the human resource.
The comparison isolates a stopping-rule effect in the pinned software; it does
not show that `tol=1e-8` is optimal or generally preferable.

## Scores and margins

Across accuracy and pairwise-fixed macro-F1, stricter tolerance retains 119 of
120 predeclared fitting-population directions. The only within-path exception
is NumPy-Gram human all-feature 10-PC fixed-class macro-F1, which changes from
`+0.000260` at default tolerance to `-0.000872` at stricter tolerance. This is
the extra fragile direction identified by the earlier post hoc numerical check;
the stricter result agrees across all three numerical paths.

The smaller top-two probability margin in the 76 default-tolerance pairwise
disagreements ranges from `5.07e-6` to `0.0412`. Sixty-three of 76 are at or
below `0.01`, but 13 exceed it. The observed disagreements therefore tend
toward smaller margins without all being negligible ties under that fixed
threshold.

Official macro-F1 is preserved alongside pairwise-fixed macro-F1 for every
arm. Existing official/default classifier results remain the benchmark
outputs. These comparisons cover six prepared held-out batches and do not
support biological-generalization claims.

## Execution and checks

The run fits 720 classifiers and preserves 144,000 cell-level predictions and
top-two probability margins: two resources, three numerical paths, two
tolerances, two feature panels, five PCA dimensions, three held-out batches and
two PCA fitting populations. Reference labels alone fit each classifier. All
predictions are written before held-out truth is opened for scoring.

Every SciPy default-tolerance label exactly matches the published
iteration-budget evidence. The NumPy and direct-SVD difference sets exactly
match the frozen independent diagnostic. A second complete run reproduced the
prediction, result and summary files byte-for-byte.

Seventeen mutation cases cover both tolerances, all numerical-path identifiers,
the component grid, source hash, HVG count, cell uniqueness, frozen anchors,
prediction/margin completeness, archive-part reassembly and byte verification.

From the parent artifact directory:

```bash
python tolerance-sensitivity/analyze.py \
  --human-input /path/to/immune/dataset.h5ad \
  --mouse-input /path/to/mouse-pancreas/dataset.h5ad \
  --verify-existing
python -m pytest -q tolerance-sensitivity/test_analyze.py
```

`prediction-parts/` preserves the deterministic prediction-and-margin gzip as
22 ordered chunks; `results.json` records its whole-file SHA-256, byte length
and exact assembly order. Reassemble it with:

```bash
cat tolerance-sensitivity/prediction-parts/part-{000..021}.bin > predictions.csv.gz
```

`results.json` also preserves warnings, iterations, per-fit changes,
numerical-path disagreements, margin summaries, scores and sign decisions;
`summary.csv` gives all 360 equal-batch metric means.

An [independent reconstruction](independent-review-work/REVIEW.md) reproduced
the complete compressed prediction-and-margin file byte-for-byte, all fit and
score records, every sign decision and the strengthened production checks.
