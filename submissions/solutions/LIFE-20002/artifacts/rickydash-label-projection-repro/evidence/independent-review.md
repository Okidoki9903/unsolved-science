# Independent AI subagent review

Reviewer: `/root/independent_review`, a separate AI subagent in this contribution
session. This is not independent third-party or human peer review.

Review date: 2026-12-01 UTC.

## Verdict

No material findings in the reviewed processor repair, reproduction runner,
split-audit utility, tests or completed primary execution. The evidence supports
a narrow software correctness and reproducibility contribution. It does not
establish improved biological generalization, a new method, or leaderboard merit.

The task comparison base was
`f37b6048a071ee81280b05e4b5c582903fa6287b`; the common submodule was
`d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`; the Python helpers were pinned to
core `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`.

## Processor and test review

The optional integer argument is injected by Viash 0.9.7 as `int(0)` when zero is
supplied and `None` when omitted. The production repair changes only the seed
guard from truthiness to `is not None`. All nonzero integer seeds retain their
existing reseeding behavior; omission still does not reseed.

The new test executes the complete processor source with the Viash parameter
block replaced, using real H5AD data and the actual subset helper/configuration.
Controlled ambient seeds 1 and 2, exact expected sampling and a wrapping call
spy establish zero/nonzero/omitted semantics. Separate generated executable
processes cover real CLI injection. The tests do not require two entropy-seeded
runs to differ.

The primary run's original-source test fails specifically at seed 0 with ambient
seed 1: the expected reseeding call is absent. Its ordinary output-format test
passes. The repaired run passes both test scripts, including six controlled
cases, four seeded independent executable cases and one omitted-seed executable
case. The baseline worktree's production processor was checked unchanged.

## Fitting and evaluation separation

The actual Logistic Regression and KNN scripts, their configurations, metric
scripts and task API were checked unchanged from the task base. Both classifiers
fit training PCA coordinates against training labels using default estimators.
They predict from query PCA coordinates and receive no solution-file argument.
Neither script reads solution labels, remaps predicted labels using evaluation
outcomes, selects features, tunes parameters or removes classes.

The runner fixes seeds 0 and 123 and both methods in source. Predictions for all
four runs complete before the support audit and official scoring. Supplied PCA
fields are retained as required by this protocol; no training-only preprocessing
claim is made. Reading indices from repeat solution files does not feed labels
into fitting or split selection.

## Independent result checks

The reviewer independently calculated accuracy and F1 macro/micro/weighted from
the four raw prediction CSV files, using per-class true-positive, false-positive
and false-negative counts. The F1 label universe was the union of observed true
and predicted labels, matching the official metric's default scoring behavior.
These calculations did not call scikit-learn's metric functions.

All 16 recomputed values agree with `results/metrics.json` and the official H5AD
score files within an absolute floating-point tolerance of `2e-15`. Each CSV's
cell order and predictions agree with its H5AD prediction file. Every CSV truth
label was checked against the checksum-pinned source input by cell identifier.

| Seed | Method | Correct / query cells | Accuracy | F1 macro | F1 micro | F1 weighted |
|---|---|---:|---:|---:|---:|---:|
| 0 | Logistic Regression | 78 / 181 | 0.430939226519337 | 0.338857458153118 | 0.430939226519337 | 0.420421330749667 |
| 0 | KNN | 57 / 181 | 0.314917127071823 | 0.212489345971489 | 0.314917127071823 | 0.233614789139651 |
| 123 | Logistic Regression | 121 / 256 | 0.472656250000000 | 0.328228541775849 | 0.472656250000000 | 0.448672988076678 |
| 123 | KNN | 99 / 256 | 0.386718750000000 | 0.211342514520660 | 0.386718750000000 | 0.321170488099311 |

The reviewer additionally checked the actual primary-run train/query/solution
files in `runtime/real-execution-v2`, rather than relying solely on the report's
boolean fields:

- The partitions cover all 600 input cells with no cell or batch overlap.
- Query and solution cell orders match.
- Feature order is unchanged and all output PCA coordinates exactly equal the
  corresponding source rows.
- Repeat runs have equal observation tables and PCA coordinates.
- Seed 123 original and repaired outputs have equal observation/feature tables
  and PCA coordinates for train, query and solution.
- Query observation tables contain neither `label` nor `cell_type`.
- Seed 0 holds out A31: 419 training cells, 181 query cells, including two
  `erythroid lineage cell` query cells whose class is absent from training.
- Seed 123 holds out A29: 344 training cells, 256 query cells, including one
  `progenitor cell` query cell whose class is absent from training.

The raw input metadata was independently checked: A29, A31 and A35 batch values
map one-to-one to the same-named donor values in this resource. All rows share
CELLxGENE dataset ID `1b9d8702-5af8-4142-85ed-020eb06ec4f6`. This supports describing
the observed donor mapping; it does not support a new-study transfer claim or
independent biological replication from this 600-cell test resource.

All 25 primary command records have the expected exit code: 24 successful steps
and the intentionally failing original regression. Log files exist and recorded
peak RSS agrees with the per-command resource-usage JSON files. The timing code
was reviewed after its change to Linux `os.wait4`; peaks are per child process,
not total simultaneous pipeline memory.

## Convergence warning

The seed-0 Logistic Regression log reports `ConvergenceWarning`: LBFGS reached
the default iteration limit. It then produces the recorded predictions and exits
successfully. The unchanged source uses `LogisticRegression()` with defaults.
The warning is preserved and should remain prominent in the README and result
discussion. These are default-baseline execution results, not evidence of a
fully converged or optimized logistic model. Increasing iterations or scaling
after viewing scores would change the locked comparison.

## Fresh automatic reproduction

The separate fresh-checkout reproduction completed at
`2026-12-01T01:31:15.021464+00:00` in `runtime/fresh-reproduction`.
The reviewer verified all 25 fresh command exit statuses. All four prediction
CSVs are byte-identical to the primary outputs, and both complete split-audit
JSON files are identical. Thus all 16 scientific metric values reproduce;
runtime and memory measurements may differ.

## Audit utility tests

The reviewer independently ran:

```bash
python -m unittest -v test_audit_split.py
```

All five test methods passed in 1.077 seconds in the pinned Python environment.
Their corruption subcases include incorrect ordering, forged feature IDs,
overlapping/duplicate/missing cells, retained query labels, altered labels,
forged batch metadata and batch contamination despite a complete cell partition.
The duplicate-ID warning is an expected property of the deliberate fixture.

## Scope and remaining limits

- Execution uses Viash's native engine with pinned local Python dependencies.
  Docker and Nextflow have not been exercised here.
- This review does not validate broad biological performance, learned label
  ontologies, a representative multi-dataset panel or confidence intervals.
- The audit checks known label fields and declared partition identity. It does
  not certify the biological independence or fit provenance of supplied PCA/HVG
  preprocessing.
- Reusing `--task-repo` or `--core-repo` assumes separately reviewed checkouts;
  those convenience options do not reject every possible unrelated dirty file.
  The actual reused sources were checked, and the fresh-checkout path reproduced
  the result successfully.
- Submission-schema and manifest-checksum validation are separate packaging
  checks, not scientific performance validation.

## Reviewed file identities

SHA-256 values at this review:

| File | SHA-256 |
|---|---|
| `PROTOCOL.md` | `c63ee3fac08c96122628f96373f22ce8c18d688de7896cb44ef5056e90ecf7ec` |
| `reproduce.py` | `7e5ad69c4a8169d21dff533a8d4786bab9c9fabb19ea8c2190a6fc6d32c1e78d` |
| `audit_split.py` | `e34d1c10842a4ae6d5d81f10c28add206c6b4ed3a2d552b6a09d56796b768248` |
| `test_audit_split.py` | `7f9708843e06d0d1314d22fb37e688cfcba626e936547c3a769769280a9f25dc` |
| `upstream.patch` | `d205260e823dd0e8f1640d02534ea1ca9ca6df478313b2b734d8d1800c914231` |
| `results/metrics.json` | `75d1d3672c078151798f15d39f252f5b822d0f54042bd2df40db6116d2ead2c0` |
| `results/commands.json` | `a5e34838823b38882c4def9a8f7988f5670a5137d612562cad791cc2a2562a99` |
| `results/verification.json` | `3606b81d2fcd8dd227d52c5b708a39ac9a93b44af620dd953e5be1b7bf374d7a` |
| `results/dataset_provenance.json` | `4862d928260a3121db8e32a2ee4ff5f435a1af70b0fab83c7ab239aea7894a61` |

This review covers these files and the inspected execution outputs. A final
README/submission narrative can be checked separately once written.

## Narrative clearance

The reviewer subsequently read the completed `README.md`, prepared
`UPSTREAM_PR.md`, and `rickydash-label-projection-split-reproducibility.json`
submission. No material claim/evidence discrepancy was found.

The README's rounded metric, time and memory table matches the raw results.
The submission's complete `raw_metric_results` array equals
`results/metrics.json` exactly. Counts, held-out batches and unseen-label support
match the independently inspected inputs and outputs. Native execution limits,
the seed-zero Logistic Regression convergence warning, the restricted biological
scope and the distinct earlier catalog audit are disclosed. The wording correctly
distinguishes an observed batch/donor mapping from independent-study transfer.

The separate original-code compatibility log was also inspected: both controlled
nonzero cases and both omitted-seed cases complete before the deliberate
zero-seed failure, supporting the compatibility statement in the prepared PR.

The reviewed publication wording identifies the task change as a prepared patch
and explicitly says that an upstream task PR has not yet been opened. It does
not claim an unavailable fork, push, hosted CI run or maintainer acceptance.
Later publication-link and progress updates must reflect actual observed state.

Narrative snapshot SHA-256 values:

| File | SHA-256 |
|---|---|
| `README.md` | `38dfc87c2fe1b80168db4e0010d89aedb1dfa6c0f64ff62eceee5c5c92ac4237` |
| `UPSTREAM_PR.md` | `eb21908957b4dcdbb2153ce757338e85f4cca0fb852fce3214d61ef136d048cb` |
| `../../rickydash-label-projection-split-reproducibility.json` | `1d51bc42edc6a52894048c95cf5608a13c4fc37aefea6ca985718d09b96606bf` |

This final narrative check adds no new biological claim and does not turn the
agent review into external peer review or a scientific-verifier result.
