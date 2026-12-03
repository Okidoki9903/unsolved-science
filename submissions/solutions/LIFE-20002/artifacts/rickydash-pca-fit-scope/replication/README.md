# Prespecified replication in a mouse pancreatic-islet atlas

With training-only PCA, Logistic Regression changed 21 of 600 assigned cell
types and gained 0.87 percentage points in equal-batch mean accuracy. KNN
changed 39 labels and lost 3.98 points. The direction of the Logistic
Regression mean differs from the human immune result. Across these two
prepared datasets, the magnitude and direction depend on the classifier and
the dataset.

## All held-out batches

Changes compare training-only PCA to all-cell PCA. A positive value means
the training-only arm scored higher.

| Batch suffix | Query cells | Method | Changed labels | Accuracy change | Macro F1 change |
|---|---:|---|---:|---:|---:|
| MUC13974 | 266 | Logistic Regression | 2 | +0.38 pp | +0.0960 |
| MUC13975 | 123 | Logistic Regression | 15 | +0.81 pp | +0.0139 |
| MUC13976 | 211 | Logistic Regression | 4 | +1.42 pp | +0.0632 |
| MUC13974 | 266 | KNN | 10 | −3.01 pp | −0.1392 |
| MUC13975 | 123 | KNN | 25 | −8.94 pp | −0.1330 |
| MUC13976 | 211 | KNN | 4 | 0.00 pp | +0.0049 |

Mean macro F1 changed by +0.0577 for Logistic Regression and −0.0891 for
KNN. On MUC13974, Logistic Regression gained one correct call. Two predictions
changed and the union of true and predicted classes used by official macro
F1 shrank from eight to seven. On MUC13976, KNN changed four predictions and
both arms had the same accuracy.

The three folds retained all 600 cells, including one cell in MUC13974 with
a label absent from training and ten such cells in MUC13975. All labels in
MUC13976 were represented in its reference. The complete fold-by-class counts
are in `folds.json`. Both methods produced identical label vectors for the
supplied embedding and the recomputed all-cell PCA in every fold. Provenance
of the supplied PCs still requires a source record.

## Reproduce

From the parent artifact directory, run the pinned environment described there.

```bash
/tmp/pca-scope-venv/bin/python reproduce.py /tmp/pca-islet-run --dataset mouse-islet
```

There were 62 successful native commands in each mouse run. The 18 prediction
jobs completed before the 36 scoring commands. All 72 scores agreed with
counts, and none of the mouse Logistic Regression fits emitted a convergence
warning. When held-out expression was changed, the training-only center and
reference coordinates remained bit-identical and query coordinates changed
in every fold. A fresh run of the generalised script on the original human
input also reproduced its 3,600 predictions and scores.

`predictions.csv.gz` contains every truth and prediction. The archive contains
all 18 raw prediction H5ADs, 36 score H5ADs and 62 logs. `commands.json` has
the arguments, elapsed times, exit codes and peak RSS; `results.json` has the
scores and paired differences. The independent AI review records a separately
implemented Gram-matrix PCA and rational confusion-count check.

## Source and scope

The small Open Problems resource identifies the Mouse Pancreatic Islet Atlas,
`cxg_mouse_pancreas_atlas_subsample`, normalized as `log_cp10k`. It contains
600 cells, 1,500 prepared features and three batches in one embedded CELLxGENE
dataset. Its exact bytes are pinned in `PROTOCOL.md`. Each atlas trained and
evaluated its own reference within its own fixed feature panel. Neither
experiment evaluates a classifier trained on the other atlas.

The underlying work is Hrovatin et al., *Delineating mouse β-cell identity
during lifetime and in diabetes with a single cell atlas*, Nature Metabolism
(2023). The collection is `296237e2-393d-4e31-b590-b03f74ac5070`. Credit
Open Problems for the prepared resource and benchmarking software, and the
original study and CELLxGENE for the underlying data. The Census provides
data under CC BY 4.0. [Study](https://doi.org/10.1038/s42255-023-00876-x) ·
[Collection](https://cellxgene.cziscience.com/collections/296237e2-393d-4e31-b590-b03f74ac5070) ·
[Data reuse](https://github.com/chanzuckerberg/cellxgene-census#reuse).
