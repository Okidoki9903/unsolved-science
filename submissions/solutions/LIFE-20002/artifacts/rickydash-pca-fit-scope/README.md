# PCA fitting scope and single-cell label predictions

Fitting PCA on reference cells alone reduced mean KNN accuracy in two prepared
atlases. Logistic Regression accuracy fell in the human immune atlas and rose
in an independently sourced mouse islet atlas. Every classifier learned from
reference labels only. The comparison changes whether unlabelled query
expression is available when fitting PCA.

| Prepared resource | Method | Labels changed across 600 query cells | Mean accuracy change | Mean macro F1 change |
|---|---|---:|---:|---:|
| Human immune | Logistic Regression | 222 | −2.92 pp | −0.0876 |
| Human immune | KNN | 214 | −4.62 pp | −0.0728 |
| Mouse islet | Logistic Regression | 21 | +0.87 pp | +0.0577 |
| Mouse islet | KNN | 39 | −3.98 pp | −0.0891 |

Each estimate gives equal weight to the three batches within its own resource.
The mouse comparison was [registered separately before its scores were examined](https://github.com/RickyDash/unsolved-science/commit/174196c60dddf99518453b33395f15c5eac57ed6).
Both complete native mouse runs reproduced the same predictions and official
scores. An independently implemented PCA and count-based scoring reproduced
all 7,200 cell predictions and 144 scores across the two studies.
[Mouse results, provenance and checks](replication/README.md).

A predeclared [fixed-class macro-F1 sensitivity](macro-f1-sensitivity/README.md)
found that the official averaging class set changed in 2 of 12 matched
comparisons. Fixing one class universe across each pair reduced the mouse
Logistic Regression mean change from +0.0577 to +0.0299 and changed the human
KNN mean from −0.0728 to −0.0748. All four dataset-by-method mean directions,
and all 12 fold-level directions, were preserved. Official scores remain the
primary benchmark outputs.

A subsequent [numeric-provenance audit](numeric-provenance/README.md) falsified
the modern 1,000-HVG recipe for both frozen H5ADs. Every loading outside the
HVG mask is nonzero, while all 1,500 loadings reconstruct the supplied
coordinates. Independently fitted all-feature PCA has a nearly coincident
top-50 sample subspace, with Procrustes normalized residuals of `7.47e-6`
(human) and `1.97e-6` (mouse). The stored variance and variance-ratio fields
are interchanged.
Contemporaneous 2024 source has the same whole-layer and swapped-field pattern;
the current masked implementation and its variance fix postdate both public
objects. Official scores are unchanged.

A registered [feature-panel sensitivity](feature-panel-sensitivity/README.md)
then repeated the fitting-population comparison with the 1,000 frozen HVGs.
Three of four equal-batch mean accuracy directions and all four fixed-class
macro-F1 directions were retained. Human Logistic Regression was the exception:
its accuracy difference reversed from −2.92 percentage points with all 1,500
features to +1.70 points with the HVGs, while fixed-class macro-F1 remained
slightly negative. The feature panel therefore qualifies the fitting-scope
effect; existing official results remain intact.

A further registered [component-count sensitivity](component-count-sensitivity/README.md)
evaluated 10, 20, 30, 40 and 50 PCs without selecting a dimension after seeing
outcomes. Ten of 16 dataset-by-panel-by-method-by-metric direction series are
invariant. The human Logistic Regression feature-panel accuracy disagreement
occurs only at 50 PCs in this grid: both panels are negative at 10/40 and
positive at 20/30. Seventy of 120 Logistic Regression arm fits carry the
unchanged default convergence warning, so small dimension-specific differences
remain descriptive. All prior official results remain unchanged.

A preregistered [solver-budget sensitivity](convergence-sensitivity/README.md)
then increased only Logistic Regression's iteration limit from the official
default of 100 to 5,000. All 70 warnings disappeared and 399 of 24,000
predictions changed, all in arms that had warned. Thirty-nine of 40 registered
accuracy/fixed-class macro-F1 signs were retained. Human frozen-HVG 30-PC
accuracy reversed from `+0.004556` to `-0.000836`; the official macro-F1 sign
also reversed for human all-feature 10 PCs while its fixed-class sign remained
negative. Equivalent decomposition routines changed 24–26 higher-iteration
human labels and one alternative retained 38 rather than 39 primary signs,
while every default label remained identical. These sensitivity outputs
qualify small solver- and numerical-path-dependent directions; they do not
replace the official default results or prove exact convergence.

A preregistered [stopping-tolerance sensitivity](tolerance-sensitivity/README.md)
then repeated all three numerical PCA paths at `max_iter=5000` with default
`tol=1e-4` and stricter `tol=1e-8`. The default tolerance has 76 pairwise label
disagreements in 72,000 comparisons (38 non-unanimous cell contexts); the
stricter tolerance has none. It changes 79, 89 and 83 labels on the SciPy-Gram,
NumPy-Gram and direct-SVD paths, respectively, and retains 119 of 120
within-path accuracy/fixed-F1 signs. The sole exception is the already fragile
NumPy-Gram human all-feature 10-PC fixed-F1 direction. This shows cross-path
label agreement for the stricter arm on these frozen inputs, not an optimal
tolerance or a replacement benchmark default. Official outputs remain
unchanged.

## Human immune-atlas experiment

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

Use Linux, Python 3.12, Java, Git and curl. Run both datasets from this directory.

```bash
python3.12 -m venv /tmp/pca-scope-venv
/tmp/pca-scope-venv/bin/pip install -r requirements.txt
/tmp/pca-scope-venv/bin/python reproduce.py /tmp/pca-scope-run
/tmp/pca-scope-venv/bin/python reproduce.py /tmp/pca-islet-run --dataset mouse-islet
```

For a short independent check using the downloaded datasets and the published
outputs, run the following from this artifact directory. This verifier reads
the HDF5 input directly, obtains the PCA loadings from a centered Gram matrix,
and checks reconstructed predictions and exact confusion-count scores against
the archived H5ADs. Once the inputs and dependencies are present, the check
runs offline.

```bash
/tmp/pca-scope-venv/bin/python verify_predictions.py /tmp/pca-scope-run/downloads/dataset.h5ad .
/tmp/pca-scope-venv/bin/python verify_predictions.py /tmp/pca-islet-run/downloads/mouse-pancreas.h5ad replication
```

Each output directory must be new. The runner verifies input and Viash checksums,
checks out pinned task/core/common sources, builds five native Viash executables
and preserves its intermediate H5AD files. `results.json` contains every raw
metric and method timing, `folds.json` contains all class counts and sensitivity
checks, and `commands.json` contains the 62 measured commands. The compressed
CSV contains the ground truth and all six predictions for each cell.
`raw-evidence.tar.gz` contains the 18 prediction and 36 score H5ADs, plus all
62 command logs. The readable CSV can be extracted with
`gzip -dc predictions.csv.gz > predictions.csv`.

The original immune-only runner is preserved at commit
`ba3a2f5a465b9a515258851fab2e86ab7cd60081`. Its independent review refers to
that source hash. The replication review checks the generalized runner against
the original immune evidence as well as both mouse executions.

The contribution proposes that label-projection reports record the PCA fitting
population and the provenance of the feature panel. Prepared embeddings with
unknown provenance can be identified as such. A larger panel of independent
datasets is necessary to estimate how broadly the observed differences apply.
Each prepared dataset has three batches. The estimates weight batches equally.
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
