# Independent review: metric input-pair validation

**Disposition: ready for focused upstream review.** No material source,
compatibility, experiment-integrity or evidence issue remains in the reviewed
candidate. This is a separate AI review, not human peer review or hosted CI.

Reviewed on 2 December 2026. Source/protocol reasoning is in `SOURCE_REVIEW.md`;
the initial pre-execution assessment is in `CONTRACT_REVIEW.md`.

## What was verified

The final local task candidate is
`df4e5d7ec438567489c34ec39c654e7ff535fee7`, based on
`f37b6048a071ee81280b05e4b5c582903fa6287b`. The parent published its identical
tree at `fca2c2599c3754a64e7362594e2ad881e6ada024`. The declared protocol was
pinned at catalog commit `309b5ab80c8df510f8ce74d4a1f226317fa459a4`.

I independently inspected both completed execution directories:

- `/workspace/scratch/04ec67b05786/metric-pairs-run2` — first complete campaign.
- `/workspace/scratch/04ec67b05786/metric-pairs-run3` — fresh-source/download repeat.

Both completion markers existed before their independent audits were run.
Each contains 62 recorded component-related commands: seven builds, one
processor invocation, two predictions, four native test invocations and 48
explicit scorer invocations. Exactly 32 commands succeeded and 30 returned the
expected nonzero status. The latter comprise the original scripts' two expected
regression failures and 28 explicit invalid-pair scorer rejections. All eleven
setup commands succeeded in each run.

The candidate's configuration, ordinary output and input-pair scripts passed
for both metrics, three of three scripts per component. The new regression has
16 cases per component. Against the original scripts it reaches the
duplicate-both case, produces a score and fails the intended rejection
assertion; the two other test scripts pass. Thus this is a behavioral regression
demonstration, rather than an unrelated configuration error.

## Independent reconstruction and numerical checks

`verify_campaign.py` reads the downloaded source, all split and paired-input
files, both raw predictions, all written score files, CSV exports and command
logs. It does not import the runner, task code or `sklearn.metrics`.

For each campaign, it independently:

1. Checks the input checksum, Git revisions and consumed source-file hashes.
2. Reconstructs the seed-123 split from the input's categorical order, confirming
   held-out batch category `A29`, 344 training and 256 query cells.
3. Checks cell order, complete/disjoint partition, every retained annotation,
   feature metadata, counts, normalized values and PCA entries against source.
4. Confirms the query has no label column and that neither prediction command
   receives the solution. The runner source orders both predictions before
   audit/scoring; official model source fits training PCA/labels and predicts on
   query PCA.
5. Reconstructs all ten malformed pairs from the valid Logistic Regression pair,
   comparing all AnnData fields while allowing equivalent string/category
   storage. It also validates both unmodified method pairs and their manifest
   hashes.
6. Checks all 48 scorer outcomes, expected rejection diagnostics and output
   absence, as well as every raw score's identifiers, provenance and checksum.
7. Derives every nonempty score from integer per-label TP/FP/FN counts, checking
   all 40 raw metric values/nonfinite entries, including the 16 values from valid
   pairs. It cross-checks both JSON and CSV summaries.

Both independent audits passed. The source tails from label encoding onward
are byte-identical between original and repaired metric scripts.

### Valid baseline results

Original and candidate score values are exactly equal in both campaigns.

| Method | Correct / query | Accuracy | Macro F1 | Micro F1 | Weighted F1 |
|---|---:|---:|---:|---:|---:|
| Logistic Regression | 121 / 256 | 0.47265625 | 0.3282285417758491 | 0.47265625 | 0.44867298807667827 |
| KNN | 99 / 256 | 0.38671875 | 0.21134251452066 | 0.38671875 | 0.3211704880993108 |

All 256 query cells remain, including the single `progenitor cell` with no
training examples. Full class support and confusion counts are in the
independent JSON reports. The F1 check preserves the official observed-label
union semantics; it does not introduce a fixed class set or change preprocessing.

### Invalid-input results

The repaired scripts reject all ten malformed pairs, for both components,
before label encoding and without writing scores: 20 validated rejections per
campaign.

The original scripts reject four of those pairs already: prediction-only
duplicates, reversed prediction rows, a missing prediction row, and an empty
prediction paired with nonempty truth. They accept the six remaining pairs:
equal duplicate identifiers, both inputs empty, and four metadata-only variants.
Consequently they write twelve score files for newly rejected pairs.

For unchanged nonempty row labels, the accepted old duplicate-both and metadata
variants retain the Logistic Regression numeric scores. This demonstrates
unchecked identity/provenance, not a score gain or proof that all duplicate-ID
scores are numerically incorrect. Old score metadata comes from the solution
even when prediction identifiers are missing or conflict.

For the empty pair, raw outputs are exactly:

| Metric | Original value |
|---|---:|
| Accuracy | NaN |
| Macro F1 | NaN |
| Micro F1 | 0.0 |
| Weighted F1 | NaN |

The raw H5AD values, JSON nulls plus `nonfinite_metrics`, and error logs agree.

## Repetition and published files

`verify_repeats.py` rechecks both independently generated reports and every
listed file's actual bytes. **All 50 stable files are byte-identical**:

| File group | Count | Retention |
|---|---:|---|
| Full prepared dataset | 1 H5AD | Local execution directories |
| Full train/test/solution split | 3 H5AD | Local execution directories |
| Ten robustness pairs | 20 H5AD | Local execution directories |
| Raw method predictions | 2 H5AD | Small result bundle |
| Written original/candidate scores | 20 H5AD | Small result bundle |
| Prediction exports | 2 CSV | Small result bundle |
| Metric summaries | 1 CSV + 1 JSON | Small result bundle |

That is 46 H5AD files plus four tables in the full execution comparison.
The bundle retains 26 of these stable files: 22 small H5AD outputs plus four
tables. I separately checked all 26 copied files against the two completed runs.
The 24 expression-bearing/full-input H5AD files remain outside Git and are
recreated by the runner.

Both runs used fresh task/core clones and checked downloads, but **reused the
same installed `metric-env`**. This is not a separate-environment replication.
Timing/resource records, environment timestamps, logs and absolute-path records
are intentionally excluded from byte equality. The raw timing records remain
available; no comparative speed claim is supported or made.

## Compatibility with label-encoding PR #42

An isolated reviewer checkout combines these guards with the label-encoding
behavior and tests from commit `e9c4d353b8d625bf6404a772ebfb0c39cbb5e093`.
Both metric suites exited zero with **four of four scripts passing**, including
both regression suites, using native Viash 0.9.7 and the complete pinned
environment. The official 163-cell distributed solution/prediction fixture
hashes are recorded separately from the 256-cell campaign split.

`coexistence.patch` records the exact additional changes against the final local
candidate tree. `coexistence-record.json` records the source hashes, commands,
dependencies and successful logs. This establishes executed compatibility; it
does not guarantee a conflict-free Git merge of overlapping script edits.

## Disclosed review/development corrections

The initial combined-suite attempts in the old `batch-env` each exited one:
the existing core configuration checker imported absent `requests`, while the
other three scripts passed. Those failed logs are retained. The final combined
suites used the parent's complete 31-package environment and passed without
disabling the checker.

My first offline verifier incorrectly expected empty weighted F1 to be zero.
The raw file and pinned sklearn implementation showed NaN: its empty per-label
array produces NaN in `_nanaverage`, whereas micro averaging first creates an
aggregate zero-denominator score that becomes zero under the default policy.
I corrected the reviewer's empty-case expectation, preserved its failed log and
record, and reran both audits successfully. No candidate, runner or result was
changed to satisfy that correction.

The parent's earlier incomplete campaign is separately disclosed in its evidence.
I did not count it as a completed successful campaign. A second reviewer virtual
environment was installed during coordination but used for no scorer/test runs;
the final review executions used `metric-env` as recorded.

## Reproduce this review

First run the contribution's `reproduce.py` in a fresh work directory with its
pinned requirements, generating the full source/input/output tree. Then run:

```bash
python verify_campaign.py /absolute/path/to/completed-run \
  --output /absolute/path/to/independent-report.json
```

For two completed campaigns, produce both reports and compare them:

```bash
python verify_repeats.py /absolute/path/to/first-report.json \
  /absolute/path/to/second-report.json \
  --output /absolute/path/to/repeat-report.json \
  --published-results /absolute/path/to/bundle/results
```

The last option is optional when verifying a local reproduction without a copied
bundle. Both scripts use the same pinned analysis dependencies. No downloading
or model fitting occurs in these offline review commands.

## Practical limits and documentation check

This evidence supports input-contract correctness and reproducibility on a small
official resource. It does not establish broad biological generalization, an
accuracy improvement, independent donor/study performance, training-fitted
preprocessing, or a LIFE-20002 solution. The stricter uniqueness/nonempty API
contract remains a maintainer review decision.

Execution used native Viash executables; Docker/Nextflow and hosted CI were not
verified by this reviewer. Source/command inspection confirms fitting isolation;
this is not an OS-level file-access trace. No biological confidence interval is
inferred from correlated cells.

The current contribution README's values, timing/RSS, scope and failed-attempt
accounting match the records. Its temporary paragraph saying repetition is still
running needs the completion update already planned by the parent. No other
material documentation inconsistency was found. All reviewer test and audit
processes have completed; none remain running.
