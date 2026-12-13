# Validate source labels before benchmark splitting

This follow-up demonstrates and repairs an input-contract failure in the
existing Open Problems label-projection processor: **actual missing source
annotations can become a classifier's literal `nan` class while disappearing
from control-label frequencies**. The repair rejects missing annotations before
creating splits, without changing valid data or model behavior.

The focused implementation is published in
[task draft #46](https://github.com/openproblems-bio/task_label_projection/pull/46),
commit [`9ba527d2b6e3259ab6ce6c92a3472a13e403301c`](https://github.com/RickyDash/task_label_projection/commit/9ba527d2b6e3259ab6ce6c92a3472a13e403301c).
The evidence extends existing [LIFE-20002 catalog draft #3416](https://github.com/Okidoki9903/unsolved-science/pull/3416)
as a bounded specification/software audit. Two native campaigns and independent
AI verification have completed. No solution, new method, improved score or
biological-generalization claim is made.

## Finding and minimal repair

At task revision `f37b6048a071ee81280b05e4b5c582903fa6287b`, source labels are
copied to training data and query truth without checking their values. The
generic validator checks required slot presence. KNN and Logistic Regression
then call `astype(str)` on training labels, while majority and random controls
use `value_counts()`, which omits actual missing values. The task is described
as projection between samples with matching manual annotations in
[its project configuration](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/_viash.yaml).

A deterministic synthetic fixture has ten training cells: five null labels
near PCA coordinate zero and five A labels near coordinate 100. Two query cells
labelled A lie near those two clusters. With categorical batches `query/train`
and nonzero seed 1, the original native processor succeeds and writes the five
null training annotations. The unchanged default KNN (k=5) and controls produce:

| Method | First query prediction | Second query prediction |
|---|---|---|
| KNN | literal string `nan` | A |
| Majority vote | A | A |
| Random labels | A | A |

Only A has positive probability under the control's observed-label frequencies,
so this evidence does not depend on hoping two entropy-seeded draws differ.
The deliberately invalid fixture is **not scored as a method comparison**.
The raw synthetic source, splits and predictions are retained in
[results/synthetic](results/synthetic), with the independently read
[finding](results/synthetic/finding.json).

Immediately after `ad.read_h5ad`, the seven-line production addition checks:

```python
label_column = par["obs_label"]
if label_column not in adata.obs.columns:
    raise ValueError(f"Label column '{label_column}' not found in input data")
if adata.obs[label_column].isna().any():
    raise ValueError(f"Label column '{label_column}' contains missing values")
```

It checks the entire selected annotation, including cells that would enter
query truth, before configuration-driven copying or output writes. It does not
drop cells, impute labels, stringify nulls or change batch selection. Custom
label-column names work; invalid unused annotation columns are ignored. Literal
`nan`, `None`, `NA`, `unknown`, empty strings and whitespace remain valid under
this null-only patch. A future ontology/blank-label policy is a separate decision.

The [four-file patch](upstream.patch) contains the guard, argument help, a
registered regression and changelog. It is independent of the pending seed and
observed-batch patches. Metric label-storage work in
[task #42](https://github.com/openproblems-bio/task_label_projection/pull/42) is
complementary: metric validation occurs after model fitting and cannot protect
source training annotations. The fresh [duplicate/revision audit](evidence/task-audit-20261203.json)
inspected all 41 then-existing PRs and four true issues; processor bytes matched
main, stable v2.0.0 and prerelease v2.1.0-rc1.

## Fixed protocol and valid-resource compatibility

[PROTOCOL.md](PROTOCOL.md) was published at
[`1d8bf5bed22d008d89546780f3d2c63a53eec5fc`](https://github.com/RickyDash/unsolved-science/commit/1d8bf5bed22d008d89546780f3d2c63a53eec5fc)
before the full native confirmation or new official-resource campaign. A prior
expression-only discovery was disclosed, as were previously published valid
resource scores/support. These are compatibility experiments, not blinded
model selection. No new result selected a split, method, parameter or threshold.

The [official prepared common resource](https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad)
contains 600 cells, 1,500 features, 50 supplied PCA coordinates and **zero missing
`cell_type` annotations**. Its SHA-256 is
`ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`.
The fixed processor configuration is `seed=123`, `num_test_batches=1`,
`obs_batch=batch`, `obs_label=cell_type`. A29 supplies 256 query cells; A31/A35
supply 344 training cells. There are 30 observed training labels, 28 query labels
and 27 shared labels. The single query progenitor cell unseen in training is
retained. Complete support is in [label_support.csv](results/label_support.csv).

Original and repaired processors produce byte-identical canonical splits. A
copy with a valid `manual_annotation` alias and entirely missing unused
`cell_type` values also produces the same split bytes. Two separate controlled
copies insert one actual null in either a training-bound row or a query-bound
row. The original writes that null; the candidate rejects each copy before any
split files exist. These invalid official-source copies are never fitted or
scored. All original data and derived expression-bearing splits stay outside
Git and can be recreated from the input checksum.

The unchanged default Logistic Regression and KNN components read only their
training and unlabelled-query inputs. Prediction completes before truth analysis
and scoring. Expression, HVG metadata and supplied PCA are preserved; this is
the official batch-held-out task, not a proposed train-fitted preprocessing
protocol or wholly independent study transfer. See [task issue #1](https://github.com/openproblems-bio/task_label_projection/issues/1)
for that distinction.

### Actual raw metrics

Every value below is identical for original/candidate splits in both campaigns.
The original task scorers are used, including their observed-label F1 behavior.

| Method | Accuracy | Macro F1 | Micro F1 | Weighted F1 |
|---|---:|---:|---:|---:|
| Logistic Regression | 0.47265625 | 0.3282285417758491 | 0.47265625 | 0.44867298807667827 |
| KNN | 0.38671875 | 0.21134251452066 | 0.38671875 | 0.3211704880993108 |

[metrics.json](results/metrics.json), [metrics.csv](results/metrics.csv), raw H5AD
scores and [ordered predictions](results/predictions.csv) preserve the actual
outputs. Each campaign has eight scorer invocations and 16 metric values across
four method/processor combinations. These results demonstrate compatibility;
the repair does not improve or lower the valid-resource score.

Primary original-input prediction time was 0.966 s for Logistic Regression and
1.042 s for KNN, with recorded child peak RSS 174,972 and 178,080 KiB. The
candidate-input calls were 0.962 and 0.997 s. These include native launcher/Python
startup and are not a controlled speed comparison or total concurrent memory
measurement. Exact per-command records are in [model_runs.json](results/model_runs.json)
and both campaigns' command logs. No convergence warning appeared in these
four primary prediction logs.

## Verification actually performed

Each campaign completed **38 component commands plus 11 setup commands**. All
exit codes matched expectations: 34 component commands succeeded and four
intentionally failed (candidate synthetic/null-train/null-query processing and
the regression attached to original code). All eleven setup commands succeeded.
There are eight native builds, five test invocations and eight scoring calls;
the remaining commands process datasets and make predictions.

The original processor's existing test passes. The candidate passes that test
and its new registered test, whose eight CLI cases cover valid categorical
labels, training nulls, query nulls, literal strings, literal-plus-null values,
custom annotations, an absent selected column and unchanged existing output
sentinels. LR/KNN existing tests pass. The new regression applied to the original
script passes its valid baseline and then fails specifically because missing
training labels were accepted. It is not an import or setup failure.

The [separate patch review](evidence/PATCH_REVIEW.md) independently challenged
the retained original executable and inspected synthetic H5ADs. The
[result verifier](verify_campaign.py) imports neither the runner nor scikit-learn
scoring functions. It reconstructs metrics from observed-label confusion counts,
checks source and numeric-field integrity, derived-input changes, class support,
ordered cell/batch partitions, and the recorded method arguments. Both campaigns
and their comparison passed; see [the review](evidence/REVIEW.md) and
[machine-readable receipt](evidence/independent_verification.json).

The repeated comparison covers **110 stable artifacts**: 59 pinned source files,
28 small result files, 18 split files, four input files and the Viash binary.
Of these, 28 stable result files are included in each published results directory,
including 19 small H5AD files. Command timings, environment timestamps, absolute
paths and logs are preserved but excluded from byte-for-byte repetition checks.
Both runs use the same pinned Python environment; this is fresh-source/resource
reproduction, not independent-environment or biological replication.

### Review correction retained transparently

A derived report originally used the overbroad key
`models_fit_on_invalid_inputs: false`. Synthetic discovery deliberately fits
KNN on invalid labels, so review narrowed this to
`models_fit_on_invalid_official_copies: false`. The original reports, executed
runner, exact one-key diff and before/after hashes are preserved in
[evidence/report_correction](evidence/report_correction). Raw H5ADs, scores and
logs did not change. The independent reviewer verified this exact correction.
The final runner differs from the executed runner only in that reporting key;
its final exact bytes were not used for the completed native executions.

## Reproduce

Requirements: Linux, Git, curl, Java 21, Python 3.12 and outbound access to the
public repositories and official resource URL. No GPU or Docker is needed.
From this directory, use fresh work directories:

```bash
python3.12 -m venv /tmp/life20002-label-env
/tmp/life20002-label-env/bin/python -m pip install -r requirements.txt
/tmp/life20002-label-env/bin/python -m pip check
/tmp/life20002-label-env/bin/python reproduce.py --work-dir /tmp/life20002-label-run1
/tmp/life20002-label-env/bin/python reproduce.py --work-dir /tmp/life20002-label-run2
/tmp/life20002-label-env/bin/python verify_campaign.py \
  --work-dir /tmp/life20002-label-run1 --compare /tmp/life20002-label-run2 \
  --output /tmp/life20002-label-verification.json
```

The runner refuses overwrite, clones pinned task/core sources, initializes the
pinned common submodule, applies the saved patch, validates source/input hashes,
builds native components and preserves outputs/logs. Inspect it before running.
Pin details: task `f37b6048a071ee81280b05e4b5c582903fa6287b`, common
`d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`, core
`1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`, native Viash 0.9.7,
Python 3.12.16 and [31 package versions](requirements.txt). One BLAS/OpenMP
thread is used on a CPU host reporting nine CPUs and approximately 10 GB RAM.
The verifier reads saved evidence; it does not rerun components.

From the catalog root, packaging checks are:

```bash
python tools/sci_check.py submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/input_labels/repro.json --json
python tools/unsolved.py check submissions/solutions/LIFE-20002/rickydash-label-projection-split-reproducibility.json
```

These are static schema/hash checks, not scientific-performance verification.
Native executable components ran; Docker, Nextflow and hosted CI did not run as
part of these campaigns. The catalog's unrelated LIFE-to-`math_lean` dispatch
failure remains disclosed in the existing draft. No grading rule or acceptance
criterion was changed. Check the PRs for their latest exact-head hosted status.

## Attribution, limits and next step

This work builds on the MIT-licensed [Open Problems task](https://github.com/openproblems-bio/task_label_projection)
and [benchmarking ecosystem paper](https://doi.org/10.1038/s41587-025-02694-w).
The CC BY 4.0 official resource derives from Dominguez Conde and colleagues,
[Cross-tissue immune cell analysis reveals tissue-specific features in humans](https://doi.org/10.1126/science.abl5197),
distributed through CELLxGENE. See the parent
[provenance/license record](../evidence/provenance-and-license.json). The exact
prepared bytes are pinned; their historical Census release is not established.
Code and data licensing are separate, and original authors retain attribution.

No missing labels were found in the unmodified small resource. The synthetic
and deliberately altered inputs establish a software-contract failure, not its
prevalence in biological data. One small prepared resource cannot establish
generalization across donors/studies, and cells are not treated as independent
biological replicates. There is no uncertainty interval or superiority claim.
Recorded command boundaries/source review are scoped evidence, not an OS-level
proof that arbitrary code cannot access truth. Methods supplied with external
training files that bypass the processor remain outside the guard.

Maintainer review of task #46 is the next substantive step. The independent
global-cell-ID lead remains deferred: identifier collisions alone would not
prove repeated biological cells. This contribution does not duplicate the
parallel PCA, donor, label-encoding or plate-layout work. [PROGRESS.md](PROGRESS.md)
records commits, execution state and exact resume instructions.
