# Fixed-class macro-F1 sensitivity

The official macro-F1 class union changed in 2 of the 12 matched PCA-scope
comparisons. Fixing the same class universe across both arms reduced, but did
not reverse, either reported contrast. The signs of all 12 fold-level changes
and all four dataset-by-method equal-batch means were unchanged under both
predeclared fixed universes.

This analysis was [registered before any sensitivity value was computed](https://github.com/RickyDash/unsolved-science/commit/3da7a21aa1e00a3767bfcfb15ce908e3c8e7fe02).
Changes remain **training-only PCA minus all-cell PCA**. Official values are
preserved as the benchmark outputs; fixed-class values are explanatory.

## Equal-batch means

| Prepared resource | Method | Official change | Pairwise fixed change | Dataset-truth fixed change | Mean class-set component |
|---|---|---:|---:|---:|---:|
| Human immune | Logistic Regression | −0.087563 | −0.087563 | −0.080305 | 0 |
| Human immune | KNN | −0.072800 | −0.074788 | −0.067070 | +0.001988 |
| Mouse islet | Logistic Regression | +0.057715 | +0.029896 | +0.016842 | +0.027819 |
| Mouse islet | KNN | −0.089110 | −0.089110 | −0.069095 | 0 |

The primary pairwise universe is `truth union predictions from both arms`.
The secondary universe is every truth class in the 600-cell prepared dataset.
Every predicted label occurred somewhere in its dataset truth. Consequently,
the secondary delta is the primary delta multiplied by the pairwise-universe
size divided by the dataset-truth-universe size; its sign preservation is an
algebraic consequence, not independent evidence.

## The two denominator changes

| Resource and fold | Method | Official class counts (all → training) | Dropped label | Official change | Pairwise fixed change | Class-set component |
|---|---|---:|---|---:|---:|---:|
| Human immune A29 | KNN | 30 → 29 | plasmablast | −0.032384 | −0.038350 | +0.005965 |
| Mouse islet MUC13974 | Logistic Regression | 8 → 7 | pancreatic acinar cell | +0.096020 | +0.012564 | +0.083456 |

In each case, the all-cell-only class had F1 zero. Dropping that zero from the
training-only arm increased its arm-specific official average. The effect was
small for human A29 KNN but accounted for most of the reported mouse MUC13974
Logistic Regression contrast. The fixed comparison still favored training-only
PCA for that mouse fold. The direction-varying scientific conclusion is
therefore retained with this denominator qualification.

## Evidence and verification

`analyze.py` rejects any change to the six frozen prediction, result and raw
evidence files by SHA-256. It then checks 1,200 cells against the two
checksum-pinned source H5ADs, verifies all 24 analyzed prediction arms against
their archived prediction H5ADs, and reproduces the 24 official macro-F1 scores
from exact confusion counts and archived score H5ADs. Each fixed score is also
computed with scikit-learn 1.6.1 using an explicit ordered `labels` argument.

`results.json` preserves exact reduced fractions and software versions.
`pairs.csv` is the compact 12-comparison table. `per-class.csv` contains all
430 primary-universe arm/class rows with TP, FP, FN, support and exact F1.
Mutation tests cover changed predictions, changed truth, duplicate cells,
omitted union classes and forged summaries. An implementation-independent
reconstruction matched every pair, mean and per-class row exactly; see
`independent-review.md`.

From the parent artifact directory, after installing `requirements.txt` and
downloading the two source files named in `repro.json`, run:

```bash
python macro-f1-sensitivity/analyze.py \
  --human-input /path/to/immune/dataset.h5ad \
  --mouse-input /path/to/mouse-pancreas/dataset.h5ad
python -m pytest -q macro-f1-sensitivity/test_analyze.py
```

The result is bounded to these two prepared 600-cell resources, their frozen
predictions and the official observed-class convention. It does not change the
official scores or establish which class universe a future benchmark should
adopt.
