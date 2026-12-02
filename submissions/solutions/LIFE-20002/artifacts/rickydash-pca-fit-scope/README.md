# Which cells fitted PCA changes single-cell label predictions

On the Open Problems immune-atlas test resource, changing which cells fitted
principal component analysis (PCA) changed the assigned cell type for 222 of
600 cells with Logistic Regression and 214 of 600 with five-neighbor KNN.
Each cell was predicted once per method and representation, in its own held-out
batch. The two PCA fits used the same expression values, features, 50
components, classifier defaults and scoring code.

The two deployments have a practical difference. A team classifying an
incoming sample with a frozen reference can apply a PCA fitted on reference
cells. A team with the query expression already available can include those
unlabelled cells in its PCA fit. Reporting the fitting population makes these
conditions visible when reporting held-out-batch performance.

## Paired measurements

Changes below are **training-only PCA minus all-cell PCA**. Accuracy changes
are percentage points. Macro F1 changes are on the original 0–1 scale.

| Held-out batch | Query cells | Method | Labels changed | Accuracy change | Macro F1 change |
|---|---:|---|---:|---:|---:|
| A29 | 256 | Logistic Regression | 91 | −2.73 pp | −0.0794 |
| A31 | 181 | Logistic Regression | 81 | −6.63 pp | −0.1375 |
| A35 | 163 | Logistic Regression | 50 | +0.61 pp | −0.0458 |
| A29 | 256 | KNN | 86 | −5.47 pp | −0.0324 |
| A31 | 181 | KNN | 64 | −1.66 pp | −0.0646 |
| A35 | 163 | KNN | 64 | −6.75 pp | −0.1214 |

Giving each batch equal weight, accuracy changed by −2.92 percentage points
for Logistic Regression and −4.62 for KNN. Mean macro F1 changed by −0.0876
and −0.0728 respectively. For A35, Logistic Regression made one more correct
call with training-only PCA, although 50 calls changed and macro F1 fell.
For A29 KNN, the official macro F1 averages over 30 observed true-or-predicted
classes in the all-cell arm and 29 in the training-only arm.

The supplied embedding and recomputed all-cell PCA gave identical label
predictions in all six method–batch pairs. This is observed agreement of two
classifiers on one fixture. The upstream procedure that produced the supplied
coordinates was not recovered from this comparison.

## Design and checks

The public source was fixed at 600 cells and 1,500 prepared features. Each
batch was held out in turn using the unchanged task processor. Both recomputed
PCAs used float64 normalized expression on the supplied feature panel,
mean centering, full SVD and no whitening. The matched comparison changes only
the PCA fitting rows. It conditions on the supplied normalization and feature
selection. The task's official reference and query files supplied classifier
inputs. All 18 prediction jobs completed before solution files were opened
for scoring. No post-score tuning was performed.

| Batch | Train cells | Query cells | Query labels missing from training |
|---|---:|---:|---|
| A29 | 344 | 256 | 1 progenitor cell |
| A31 | 419 | 181 | 2 erythroid lineage cells |
| A35 | 437 | 163 | 0 |

All cells contributed to scoring. In each fold, changing held-out expression
altered query coordinates while the training-only PCA center and all reference
coordinates remained exactly equal. The official accuracy and macro, micro
and weighted F1 components produced 72 values, all checked from confusion
counts. An independent AI reviewer reconstructed the PCA using a centered Gram
matrix and recovered every one of the 3,600 cell predictions. Both official
executions and the reconstruction agreed on the five default Logistic
Regression convergence warnings: supplied and all-cell fits on A31 and all
three fits on A35. The reported outputs include those warnings.

The [protocol was fixed before the matched comparisons](https://github.com/RickyDash/unsolved-science/commit/6f3e336cde5cdfc38f0fd21dbb0d30bebfba0065).
Five supplied-embedding anchors had been scored in earlier work. That includes
the A35 KNN fixture from the [encoding audit](https://github.com/Okidoki9903/unsolved-science/pull/3823).
The registration note corrects the earlier disclosure. All six primary
comparisons concern newly recomputed PCA fits.

## Reproduction and evidence

Use Linux, Python 3.12, Java, Git and curl. From this directory:

```bash
python3.12 -m venv /tmp/pca-scope-venv
/tmp/pca-scope-venv/bin/pip install -r requirements.txt
/tmp/pca-scope-venv/bin/python reproduce.py /tmp/pca-scope-run
```

The output directory must be new. The runner verifies input and Viash checksums,
checks out pinned task/core/common sources, builds five native Viash executables
and preserves its intermediate H5AD files. `results.json` contains every raw
metric and method timing, `folds.json` contains all class counts and sensitivity
checks, and `commands.json` contains the 62 measured commands. The compressed
CSV contains the ground truth and all six predictions for each cell.
`raw-evidence.tar.gz` contains the 18 prediction and 36 score H5ADs, plus all
62 command logs. The readable CSV can be extracted with
`gzip -dc predictions.csv.gz > predictions.csv`.

The contribution proposes that label-projection reports record the PCA fitting
population and the provenance of the feature panel. Prepared embeddings with
unknown provenance can be identified as such. A larger study using independent
datasets is necessary to estimate how broadly the observed differences apply.
There are three batches from one study and no cell-level confidence intervals.
The official reference-based task allows its supplied embedding.

**Credit.** Open Problems in Single-Cell Analysis supplies the benchmark, its
MIT-licensed software, and the prepared dataset. The original study is
Domínguez Conde et al., *Cross-tissue immune cell analysis reveals
tissue-specific features in humans* (Science, 2022). Expression data and
derived labels follow CELLxGENE attribution and CC BY 4.0 reuse. New bundle
code is MIT-licensed. [Study](https://doi.org/10.1126/science.abl5197) ·
[CELLxGENE collection](https://cellxgene.cziscience.com/collections/62ef75e4-cbea-454e-a0ce-998ec40223d3) ·
[Census data reuse](https://github.com/chanzuckerberg/cellxgene-census#reuse) ·
[Open Problems benchmark](https://openproblems.bio/benchmarks/label_projection/) ·
[Framework paper](https://doi.org/10.1038/s41587-025-02694-w).
