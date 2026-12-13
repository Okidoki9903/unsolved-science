# Reproducible random-label controls and conditional chance scores

This follow-up adds an **optional seed to the existing Open Problems
`random_labels` control** and measures how one stochastic control draw affects
control-anchored scores on a fixed, official small label-projection resource.
It preserves the default unseeded behavior and the training-frequency sampling
distribution. It introduces no classifier, split change, preprocessing change,
biological-performance threshold or replacement benchmark.

The [completed evidence commit](https://github.com/RickyDash/unsolved-science/commit/d334e0b719c2098caa285d8bb0b5acafd6359c64) preserves both campaigns and the independent review.

Two complete native Viash campaigns and separate AI review have finished.
Every declared seeded prediction, raw score and reconstructed scaled value
passes independent verification. The contribution extends existing catalog
[draft #3416](https://github.com/Okidoki9903/unsolved-science/pull/3416) as a
bounded reproducibility/specification audit, not a solution to LIFE-20002.

## Focused implementation

The task at `f37b6048a071ee81280b05e4b5c582903fa6287b` samples labels with
replacement according to their frequencies in the training set, using global
`numpy.random.choice`. It declares no seed for this control. The processor's
Python `random` seed does not seed this separate NumPy stream.

The patch declares an optional unsigned-32-bit-range integer, including zero:

```python
rng = np.random if par["seed"] is None else np.random.RandomState(par["seed"])
label_pred = rng.choice(..., p=label_distribution)
```

Omission uses the incoming global stream exactly as before. An explicit seed
uses a local generator without resetting or advancing the global stream. The
legacy choice algorithm, training-label frequencies, metadata and ordered cell
IDs are preserved. The four-file task patch contains the configuration/help,
this implementation, a registered regression and a changelog entry.

Published [focused task draft #45](https://github.com/openproblems-bio/task_label_projection/pull/45), with task revision:
[`461f02501f8f25c7430b9ceb1ebeef1539720428`](https://github.com/RickyDash/task_label_projection/commit/461f02501f8f25c7430b9ceb1ebeef1539720428),
branch `codex/random-control-seed-20261202-0825`.
The equivalent local revision is `8e88c4a98cb1a982594bb30e2c32506abe60eade`;
both have tree `7f9a8ab851b2e3c131137e746a4bdfabc3fe7e37`.
[upstream.patch](upstream.patch) and
[the source lock](evidence/task-source-lock.json) preserve the exact change.

The existing workflow supports control parameter sets. For example,
[seeded_control_paramsets.yaml](seeded_control_paramsets.yaml) contains:

```yaml
random_labels:
  seeded_0:
    seed: 0
```

Parameter routing was checked in source. The campaign executes actual native
component entrypoints, not Nextflow. An explicit seed stabilizes this control's
draws. Whole-workflow determinism was not tested; omission remains unseeded.

### Corrected discovery finding

The initial protocol expected the old CLI to reject `--seed 0`. A synthetic
probe with all required inputs disproved that expectation **before either
official-resource campaign**: Viash 0.9.7 warns that the option is undefined,
exits zero and writes an unseeded prediction. The immutable
[protocol amendment](PROTOCOL_AMENDMENT.md) records this correction. An earlier
missing-input probe failed for a separate reason and is explicitly superseded.

Controlled execution of the full original script with a supplied seed value
of zero follows the incoming NumPy states 1 and 2 instead; the two constructed
32-cell vectors differ at nine positions. The test compares each vector to its
specified reference stream, rather than hoping entropy-seeded runs differ.
The old native unknown-option outputs are retained but never scored or counted
among the 32 seeded draws. This patch does not change Viash's parser.

## Declared protocol and fixed input

[PROTOCOL.md](PROTOCOL.md) was published at
[`7b8570f6d8559305063bd9e9148d4f9b60b034c6`](https://github.com/RickyDash/unsolved-science/commit/7b8570f6d8559305063bd9e9148d4f9b60b034c6),
and the correction at
[`144af0a49b7a6847b666de3a8d769fb5f8b1ed36`](https://github.com/RickyDash/unsolved-science/commit/144af0a49b7a6847b666de3a8d769fb5f8b1ed36),
before the new official random predictions or scores. Previously published
Logistic Regression/KNN scores and label support were already known. A reviewer
calculated analytical chance quantities from that support during discovery;
this disclosure appears in the amendment. No new score selected a seed, tuned
a model or changed an acceptance threshold.

The source is the [official prepared test resource](https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad),
SHA-256 `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`.
It has 600 cells, 1,500 features and 50 supplied PCA coordinates. The unchanged
processor uses `seed=123`, `num_test_batches=1`, `obs_batch=batch` and
`obs_label=cell_type`: batch category A29 supplies 256 query cells; 344 remain
in training. There are 30 training labels, 28 query labels and 27 shared labels.
The one query `progenitor cell` absent from training remains in every score.

This is the official batch-held-out task within a prepared dataset. It is not
transfer to a wholly independent new study, as distinguished in
[task issue #1](https://github.com/openproblems-bio/task_label_projection/issues/1).
Prepared expression/PCA values and cell order are checked against the source.
No strictly training-fitted PCA/HVG protocol is claimed. The parent provenance
audit describes donor metadata; no independence of biological replicates is
inferred from the number of cells here.

The runner finishes all ordinary predictions before opening solution labels
for analysis. Logistic Regression and KNN retain their existing defaults and
read only their declared train/query inputs. All 32 seeds, 0 through 31, are
retained. No feature selection, label filtering or prediction-time label mapping
uses the held-out labels.

## Actual raw scores

These are the original task accuracy and F1 components, with unchanged
scikit-learn label-vocabulary behavior. The two campaigns give identical values.

| Prediction | Accuracy | Macro F1 | Micro F1 | Weighted F1 |
|---|---:|---:|---:|---:|
| Logistic Regression | 0.47265625 | 0.32822854 | 0.47265625 | 0.44867299 |
| KNN | 0.38671875 | 0.21134251 | 0.38671875 | 0.32117049 |
| Majority vote | 0.15234375 | 0.00944310 | 0.15234375 | 0.04028072 |
| True labels | 1 | 1 | 1 | 1 |

The positive control intentionally reads solution labels under its declared
API. Its perfect score checks the pipeline; it is not a competing classifier.

| Random-control metric, 32 seeds | Mean | Sample SD | Minimum | Maximum |
|---|---:|---:|---:|---:|
| Accuracy | 0.05749512 | 0.01382793 | 0.03515625 | 0.07812500 |
| Macro F1 | 0.02887811 | 0.01123966 | 0.01356679 | 0.05956916 |
| Micro F1 | 0.05749512 | 0.01382793 | 0.03515625 | 0.07812500 |
| Weighted F1 | 0.05622810 | 0.01443575 | 0.03232000 | 0.08305569 |

Exact machine-readable values are in [metrics.json](results/metrics.json),
[metrics.csv](results/metrics.csv) and [analysis.json](results/analysis.json).
Both campaigns repeat the same **32 seeds**, not 64 independent samples.

### Analytical chance accuracy

Let `p_l` be the training frequency of label `l`, `q_l` its fixed query support,
and `n` the query-cell count. Conditional on these labels, independent
training-frequency draws give:

```text
E[accuracy]   = sum_l(q_l * p_l) / n
Var[accuracy] = sum_l(q_l * p_l * (1 - p_l)) / n^2
```

Unseen query labels have probability zero. Exact integer-count arithmetic gives
`E[accuracy] = 673/11008 = 0.06113735465116279` and
`Var[accuracy] = 826077/3877634048 = 0.00021303634891128333`.
The single-draw standard deviation is 0.01459576; the standard deviation of a
32-draw mean under this conditional model is 0.00258019. The observed mean is
`471/8192 = 0.0574951171875`, about 0.00364224 below the expectation.

These quantify algorithmic randomness on one fixed resource. They are not
biological confidence intervals, and no stochastic agreement threshold is used
as a pass condition. F1 moments are reported descriptively; applying the F1
formula to expected confusion counts would not give its expectation.

### Effect on control-anchored scaling

The pinned Open Problems reporting source
[`b8223c2edcc67106f44b43e7e3fb68fcc1d5873b`](https://github.com/openproblems-bio/openproblems/tree/b8223c2edcc67106f44b43e7e3fb68fcc1d5873b/src/reporting)
uses extrema of control values. For each seed and metric separately, this audit
reconstructs that formula using **one** random draw, majority vote and true
labels:

```text
lo = min(random(seed), majority, true)
hi = max(random(seed), majority, true)
scaled = (raw - lo) / (hi - lo)
```

All four metrics are higher-is-better. Pooling all 32 random draws as simultaneous
controls would change the comparison and is not done. True labels always sets
the upper bound of one. Random sets the lower bound for accuracy/micro F1 in
all 32 cases; majority sets it for macro F1 in all 32. For weighted F1, majority
sets it 27 times and random five times.

| Fixed method | Scaled accuracy / micro F1 range | Scaled macro F1 | Scaled weighted F1 range |
|---|---:|---:|---:|
| Logistic Regression | 0.42796610–0.45344130 | 0.32182446, constant | 0.42553305–0.43025896 |
| KNN | 0.33474576–0.36437247 | 0.20382415, constant | 0.29267909–0.29849794 |

Thus a stochastic anchor can change a displayed scaled score even with fixed
method predictions and raw scores. The common positive affine transformation
preserves ordering within a metric; no ranking reversal is claimed. No
denominator is zero here. The audit would mark a zero range undefined, whereas
later report rendering has its own missing-value handling. This is a
source-verified formula reconstruction, **not execution of R rendering or a
claim that any public leaderboard changed**. All 256 reconstructed entries are
in [scaled_scores.csv](results/scaled_scores.csv).

## Execution and independent verification

Each campaign completed 134 recorded component-related commands plus eleven
setup commands, all with expected zero exit status. This includes nine native
builds, four registered control-test invocations and 76 original-metric calls
for 38 prediction cases, yielding **152 raw metric values**. Two of the 134
commands are explicitly direct-Python references for the original full script;
they are not native executions of a seed argument the original lacked.

The candidate passes all three registered test scripts. Original random,
majority and true controls each pass both existing scripts. The new regression
contains six controlled-state full-script cases and eight native CLI cases:
zero and nonzero repeats, omission, maximum seed, and negative/too-large seed
rejections before writing predictions. It checks cell IDs, metadata, sampling
probabilities and actual reads of train/query files. The invalid child commands
are expected failures within an overall passing test invocation.

Independent native repeats of seeds 0 and 31 match predictions and scores
byte-for-byte. Controlled original-script references give the same predictions
as the explicit-seed candidate. A cyclic truth-label rotation changes 237 of
256 labels while preserving IDs, metadata and label marginals. Random(seed 0)
and majority predictions stay identical; the positive control copies the new
truth. The rotated predictions are neither scored nor used as anchors.
Because this intervention preserves marginals, it alone cannot detect use of
truth-label frequencies; source and read-call checks supply additional scoped
evidence. It is not a universal leakage proof or operating-system isolation.

The separate [review](evidence/FINAL_REVIEW.md) imports neither the runner nor
task/scikit-learn scoring code. It reconstructs seeded draws from MT19937
uniform values and the weighted inverse CDF, computes scores from confusion
counts, derives exact analytical moments and checks every scaled value. Both
independent audits passed. This is AI review, not external human peer review.

Across the two fresh-source/download campaigns, **137 stable files** match
byte-for-byte, including the dataset, three splits and rotated solution outside
Git. Of these, **132 small files** are published: 119 H5AD predictions/scores,
ten JSON records and three CSV tables. The deliberate unseeded unknown-option
output and its hash-bearing record, timings/environment/path records and logs
are excluded from the stable-byte comparison and retained separately. See
[the repeat audit](evidence/independent-repeat-check.json).

Both runs reused the same verified 31-package environment. This is not
independent-environment replication. Python 3.12.16, native Viash 0.9.7,
Java 21 and one BLAS/OpenMP thread were used on CPU. The host reported nine
CPUs and approximately 10 GB RAM. Primary measured prediction times were
1.590 s for Logistic Regression and 1.390 s for KNN; recorded child peak RSS
was 167,144 and 169,804 KiB respectively. Random draws averaged 0.714 s
(0.642–0.818 s), with recorded child peak RSS 127,828 KiB. These observations
are not a controlled speed benchmark or total process-tree memory measurement.

## Catalog CI status

At catalog head `7a8d9b0d`, three workflows passed and the new universal dispatcher failed by routing LIFE to `math_lean`. The required submission check passed; not all CI is green. [The preserved diagnostic](evidence/CATALOG_CI_DIAGNOSTIC.md) records the failed job, source and actual registry reproduction. No verifier or acceptance condition was changed. Later exact-head statuses appear in the catalog draft.

## Reproduce

Requirements: Linux, Git, curl, Java 21, Python 3.12, outbound access to the source
repositories and resource URL, and space for two fresh source/input directories.
No Docker or GPU is needed. From this directory:

```bash
python3.12 -m venv /tmp/life20002-random-env
/tmp/life20002-random-env/bin/python -m pip install -r requirements.txt
/tmp/life20002-random-env/bin/python -m pip check
/tmp/life20002-random-env/bin/python reproduce.py --work-dir /tmp/life20002-random-run1
/tmp/life20002-random-env/bin/python reproduce.py --work-dir /tmp/life20002-random-run2
/tmp/life20002-random-env/bin/python verify_campaign.py /tmp/life20002-random-run1 --output /tmp/life20002-random-review1.json
/tmp/life20002-random-env/bin/python verify_campaign.py /tmp/life20002-random-run2 --output /tmp/life20002-random-review2.json
/tmp/life20002-random-env/bin/python verify_repeats.py /tmp/life20002-random-review1.json /tmp/life20002-random-review2.json --output /tmp/life20002-random-repeat.json --published-results "$PWD/results"
```

Use new work directories: the runner refuses overwrite. It downloads exact
resource bytes and Viash, clones pinned source/submodules, checks hashes,
applies the saved patch, builds native components and records command logs and
small outputs. Check the source before execution. Python/package versions are
pinned in [requirements.txt](requirements.txt); source files and the patch are
pinned in [source_hashes.json](source_hashes.json) and
[pre_execution_hashes.json](evidence/pre_execution_hashes.json).

The two independent verifier commands inspect saved runs; they do not refit
models or rerun native components. To validate packaging from the catalog root:

```bash
python tools/sci_check.py submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/random_control/repro.json --json
python tools/unsolved.py check submissions/solutions/LIFE-20002/rickydash-label-projection-split-reproducibility.json
```

Static manifest/submission checks establish hashes and schema integrity, not
scientific performance. Native execution was successful; Docker, Nextflow and
R report execution were not performed. Hosted task Test run [46866436565](https://github.com/openproblems-bio/task_label_projection/actions/runs/46866436565) is `action_required` with zero jobs started. Hosted CI and maintainer review remain separate from these completed local runs.

## Evidence, attribution and limits

`results/` and `fresh_results/` preserve both campaigns' raw small H5AD outputs,
CSV/JSON tables, command histories and logs. Expression-bearing inputs remain
outside Git and are regenerated by checksum. `evidence/` contains discovery,
source/protocol audits, independent reports and the MIT-licensed reporting
source snapshots. [PROGRESS.md](PROGRESS.md) records repository identities,
publication state and exact continuation instructions.

Code builds on and credits the MIT-licensed
[Open Problems label-projection task](https://github.com/openproblems-bio/task_label_projection)
and [benchmarking ecosystem](https://doi.org/10.1038/s41587-025-02694-w).
The official test data derive from Domínguez Conde and colleagues,
[Cross-tissue immune cell analysis reveals tissue-specific features in humans](https://doi.org/10.1126/science.abl5197),
distributed through CELLxGENE under CC BY 4.0. The prepared bytes are pinned;
their historical Census release is not established. See the parent
[dataset provenance record](../evidence/provenance-and-license.json) for the
license/source evidence and distinction from newer full-dataset versions.
Code and data licenses are separate; original authors retain attribution.

One 600-cell test resource can establish software behavior and conditional
sampling effects. It cannot establish broad biological generalization,
independent-study performance or a new model's superiority. Supplied PCA/HVG,
observed-label F1 semantics and the official task remain unchanged. No atlas,
new paid compute, biological replicate inference, new catalog milestone or
leaderboard credit is claimed. Parallel PCA, donor-overlap, plate-layout and
label-encoding work remains independently reviewable.
