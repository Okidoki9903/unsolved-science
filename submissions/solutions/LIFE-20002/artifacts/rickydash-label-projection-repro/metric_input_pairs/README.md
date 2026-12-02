# Validating cell identity and provenance before label-projection scoring

This contribution adds focused input-pair validation to the existing Open
Problems accuracy and F1 components. Empty pairs currently produce nonfinite
scores; prediction metadata can disagree with the solution without rejection;
and repeated observation identifiers leave cell identity ambiguous.

It extends [LIFE-20002 catalog draft #3416](https://github.com/Okidoki9903/unsolved-science/pull/3416).
The focused upstream contribution is [draft PR #44](https://github.com/openproblems-bio/task_label_projection/pull/44).
The independent task patch is published at
[fca2c2599c3754a64e7362594e2ad881e6ada024](https://github.com/RickyDash/task_label_projection/commit/fca2c2599c3754a64e7362594e2ad881e6ada024).
The [confirmation protocol](https://github.com/RickyDash/unsolved-science/commit/309b5ab80c8df510f8ce74d4a1f226317fa459a4)
was committed before the official-resource campaign.

## Finding and contract

Both existing scorers already reject unequal observation-name sequences.
Ordinary row reordering is therefore an existing protection, not a missing check
claimed by this contribution.

The current prediction and solution formats both require `dataset_id` and
`normalization_id`. Official producers copy these from the query. However, the
scorers did not compare those fields and wrote solution metadata into the score
even when prediction provenance conflicted or was missing.

The existing API did not expressly require nonempty, unique observation names.
This patch makes that pairing contract explicit. AnnData permits duplicate names,
and a position-based score on such inputs is not necessarily numerically wrong.
The problem is that matching repeated names cannot establish an unambiguous
cell-to-prediction correspondence. The patch rejects the ambiguity, without
sorting, reindexing or automatically renaming cells.

Before label encoding, both scorers now require:

1. At least one cell in each input.
2. Unique observation names in each input.
3. The same ordered observation names in prediction and solution.
4. Present and matching dataset and normalization identifiers.

Label encoding, observed label vocabularies, score formulas, output metadata and
method fitting are unchanged. The metadata check does not restrict a method's
internal normalization; it verifies which supplied query its predictions describe.

## Executed official-resource comparison

The pinned resource has 600 cells, 1,500 features and supplied 50-dimensional PCA.
The unchanged processor, with seed 123 and one held-out batch, produces
344 training and 256 query cells. Unchanged default Logistic Regression and KNN
run on training labels and the unlabeled query file. Both predictions finish
before truth is opened for the audit or scorer calls.

Each campaign checks twelve pairs with both metrics and both source variants:
the two valid method outputs and ten declared malformed variants of the
Logistic Regression pair. The malformed variants are constructed robustness
tests; they do not demonstrate corruption of the official resource or published
benchmark results.

| Pair | Original scorer behavior | Repaired scorer behavior |
|---|---|---|
| Valid Logistic Regression or KNN | Writes scores | Writes identical scores |
| Same duplicated IDs on both sides | Writes scores | Rejects before output |
| Duplicated prediction IDs only | Rejects | Rejects with explicit uniqueness error |
| Reversed prediction rows and IDs | Rejects | Rejects |
| One missing prediction row | Rejects | Rejects |
| Both files empty | Writes nonfinite scores | Rejects before output |
| Prediction only empty | Rejects | Rejects with explicit nonempty error |
| Conflicting prediction dataset ID | Writes scores attributed to solution | Rejects before output |
| Conflicting prediction normalization ID | Writes scores attributed to solution | Rejects before output |
| Missing prediction dataset ID | Writes scores | Rejects before output |
| Missing prediction normalization ID | Writes scores | Rejects before output |

For the empty pair, the original raw values are exactly **accuracy NaN, macro F1
NaN, micro F1 0, weighted F1 NaN**. The H5AD files retain these floating-point
values. JSON uses null together with an explicit `nonfinite_metrics` list;
nonfinite values are not replaced with numerical zero.

The valid scores remain:

| Method | Correct / query | Accuracy | Macro F1 | Micro F1 | Weighted F1 |
|---|---:|---:|---:|---:|---:|
| Logistic Regression | 121 / 256 | 0.47265625 | 0.3282285417758491 | 0.47265625 | 0.44867298807667827 |
| KNN | 99 / 256 | 0.38671875 | 0.21134251452066 | 0.38671875 | 0.3211704880993108 |

All 256 query cells are retained, including one `progenitor cell` with no training
example. Complete class support, ordered identities, split and numerical-field
checksums are in `results/split_report.json`.

Primary method wall times are 1.449 s for Logistic Regression and 1.359 s for KNN;
child-process peak RSS is 179,560 KiB and 181,664 KiB respectively. Individual
scorer times and peak RSS are in `results/commands.json`. These are execution
measurements, not a speed benchmark or aggregate memory estimate.

## Tests, repetition and independent review

The completed primary campaign ran **62 component commands**:
32 zero exits and 30 intended nonzero exits, plus eleven successful source/setup
commands. It includes seven component builds, one split, two method predictions,
four native test invocations and **48 scorer invocations**. The original
regression failures and invalid-input rejections are intended outcomes, not
silently excluded failed experiments.

The candidate passes **all three registered native test scripts per metric**:
configuration, ordinary output validation and the new input-pair regression.
The latter has sixteen CLI cases per metric: one independently specified valid
comparison and fifteen invalid cases. Its hand-derived expected scores are
accuracy/micro F1 `3/4`, macro F1 `11/15`, and weighted F1 `23/30`.
The first invalid test uses duplicates on both sides, so unchanged production
fails because it actually accepts that invalid pair and writes scores.

Independent review also combined this patch with
[label-encoding PR #42](https://github.com/openproblems-bio/task_label_projection/pull/42).
Both components passed all **four** registered scripts in that checkout.
This demonstrates execution compatibility; it does not promise an automatic Git
merge where changes overlap. The combined patch and exact source hashes are
retained for reproduction.

A standalone independent verifier reads full source/split/pair/prediction/score
H5AD files and reconstructs all twelve cases. It recomputes metric values from
integer confusion counts, without importing this runner, the task code or
scikit-learn metrics. It checks all 48 scorer outcomes, 20 invalid candidate
rejections without output, and all 40 raw numeric/nonfinite metric values,
including the sixteen values from valid pairs.

A second full campaign cloned fresh task/core sources and downloaded the resource
and Viash again. It reached the same 62 component outcomes and all eleven setup
successes, reusing the same pinned Python environment. All 32 stable published
files are byte-identical: raw predictions/scores, CSVs and seven JSON records.
Timing, environment timestamps, command paths and logs are compared separately.

Independent verification passed both campaigns. Its separate 50-file byte check
also includes the source dataset, full train/query/solution splits and all twenty
constructed robustness input files outside Git, plus predictions, scores and
metric tables. Of that independent 50-file set, 26 small result files are in Git;
the local repeat check also matches six additional JSON records, giving 32
published stable files. See evidence/fresh-reproduction.json and the independent report.

Primary and fresh outputs are in `results/` and `fresh_results/`. Full input expression matrices, solution
files and malformed paired inputs stay in the local execution directory; the
runner recreates them from the pinned source. Small prediction/score H5AD files,
CSV exports, setup/component logs, hashes and derived records are retained here.

## Disclosed development attempts

The first campaign used the earlier processor-test Python environment. Both
methods predicted successfully, but the common metric configuration checker
failed because `requests` was absent. The candidate's output and input-pair tests
passed; the full test invocation was correctly treated as failed. The campaign
stopped after twelve component commands, before the primary 48-case scorer
sweep. Its logs and partial outputs remain under `evidence/development-attempt`.

The correction created a separate environment, retained the existing 26 pins,
and added `requests` plus four pinned HTTP dependencies. The candidate scientific
code did not change. The complete runs use the resulting 31-package lock.
The reviewer's initial combined-suite attempt had the same dependency failure;
its successful rerun and failed logs are both preserved.

The reviewer also corrected its own initial empty-weighted-F1 expectation from
zero to NaN after inspecting raw output and the pinned implementation. That
verifier failure is preserved. It required no scorer or campaign change.

## Reproduce

Use Linux, Python 3.12, Git, curl and Java suitable for Viash 0.9.7. The recorded
environment uses Python 3.12.16 and Java 21. From this directory:

```bash
REPRO_DIR=$(mktemp -d /tmp/life20002-metric-pairs.XXXXXX)
python3.12 -m venv "$REPRO_DIR/venv"
"$REPRO_DIR/venv/bin/python" -m pip install -r requirements.txt
"$REPRO_DIR/venv/bin/python" reproduce.py --work-dir "$REPRO_DIR/run"
"$REPRO_DIR/venv/bin/python" verify_campaign.py "$REPRO_DIR/run" \
  --output "$REPRO_DIR/independent-verification.json"
```

The runner refuses an existing run directory. It fetches exact task/common/core
revisions, applies the patch, verifies consumed-source and download hashes,
builds actual native components and records every setup/component command.
Configuration tests include the upstream DOI availability checks and therefore
need network access. Scientific calculations use one BLAS/OpenMP thread.

Normal container tests are separately available in an equipped task checkout:

```bash
viash test src/metrics/accuracy/config.vsh.yaml
viash test src/metrics/f1/config.vsh.yaml
```

Docker and Nextflow were unavailable here. Native success does not establish
container-workflow success. [Hosted Test run 46828027083](https://github.com/openproblems-bio/task_label_projection/actions/runs/46828027083)
is `action_required`, with zero jobs started; the PR page explicitly requires
maintainer approval. External human review also remains outstanding.

## Pinned sources and scope

| Item | Revision or checksum |
|---|---|
| Task base | `f37b6048a071ee81280b05e4b5c582903fa6287b` |
| Published task repair | `fca2c2599c3754a64e7362594e2ad881e6ada024` |
| Common submodule | `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f` |
| Python core helper | `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d` |
| Declared protocol | `309b5ab80c8df510f8ce74d4a1f226317fa459a4` |
| Input SHA256 | `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c` |
| Viash SHA256 | `63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4` |
| Patch SHA256 | `22f2f1fde0db87e5876f44648f23ddc39ab49461412a5df7c8cd5ee959543905` |

This is an input-contract and software-reproducibility contribution. The task
remains batch holdout; no independent donor/study assumption, biological
uncertainty interval, accuracy improvement or LIFE-20002 solution is claimed.
Prepared PCA/HVG fields are preserved. The other continuation's label encoding,
PCA fitting, fixed-class macro-F1 and numeric PCA provenance work is acknowledged
and not duplicated. No existing seed-zero or batch-validity evidence is replaced.

Credit to the Open Problems consortium and task contributors, including Nikolay
Markov, Scott Gigante and Robrecht Cannoodt; see the
[framework paper](https://doi.org/10.1038/s41587-025-02694-w), the
[Domínguez Conde et al. study](https://doi.org/10.1126/science.abl5197), and CELLxGENE.
Code is covered by the parent MIT licenses; data attribution and CC BY 4.0 evidence
are in `../evidence/provenance-and-license.json`. Prepared by RickyDash with
GPT-6 Astra Pro assistance. Independent AI review is not human peer review.
