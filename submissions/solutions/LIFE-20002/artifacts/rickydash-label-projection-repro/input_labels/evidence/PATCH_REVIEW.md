# Independent patch review: processor source-label validation

Reviewed: 3 December 2026 (UTC)  
Reviewer: separate AI agent `/root/live_review`  
Repository: `/workspace/scratch/04ec67b05786/task_continue_20261203`  
Base: `f37b6048a071ee81280b05e4b5c582903fa6287b`

## Verdict

**No material findings in the reviewed patch.** The production change is a focused processor-boundary guard for an absent selected annotation column or actual missing annotation values. It preserves valid label values and does not change batch selection, seeding, model fitting, metric formulas or preprocessing.

This review covers the task patch, its registered regression, and the retained synthetic native discovery. It does not approve the separate official-resource campaign or its results; that campaign and independent scientific verifier are owned by other agents. This is independent AI review, not external human review.

## Code and contract assessment

The guard reads `par["obs_label"]` once, verifies that column exists, and evaluates the selected Series with `.isna().any()`. It never converts values to strings, substitutes sentinel labels, drops cells, or inspects an unrelated annotation column. It therefore catches actual categorical missing values while retaining literal `"nan"`, `"None"`, `"NA"`, `"unknown"`, empty strings and whitespace strings.

The location is appropriate: immediately after reading the input AnnData, before config loading, batch sampling, output construction and all three output writes. The preexisting optional RNG-seeding operation still precedes the read; this patch does not promise to preserve process-global RNG state after invalid input.

The configured-column case is exercised directly. A valid `annotation` column passes while the unused default `cell_type` column is entirely null. The missing-column check reports the actual selected column instead of leaving a downstream field-copy failure.

The source-label guard prevents malformed training annotations from reaching methods through this processor. It does not validate independently supplied pre-split training files. It also deliberately does not define label ontologies, interpret application-specific sentinel strings, validate global cell identity, or alter the separate pending seed/batch/metric repairs.

The help and changelog accurately describe the new rejection behavior. It is a stricter input contract for formerly accepted malformed inputs, with no new CLI argument or dependency. There was no need to regenerate the Viash development argument block.

## Regression review

The new registered test invokes the generated processor executable in eight CLI cases:

| Case | Reviewed assertion |
|---|---|
| Valid baseline | Exact fixed train/query IDs and order; unchanged labels and arrays |
| Training null | Actual categorical null placed in training rejects |
| Query null | Actual `pd.NA` placed in held-out query rejects |
| Literal labels | Sentinel-looking, empty and whitespace strings stay valid |
| Literal plus null | Real missingness rejects even when literal `nan` is present |
| Custom annotation | Only the selected annotation is validated |
| Absent selected column | Clear column-specific `ValueError` |
| Existing outputs | All three sentinel byte strings remain unchanged |

The query-null test genuinely targets query data: categorical order is `query, train`; independent `random.Random(1).sample(...)` fixes the selected batch to query; `cell_0` belongs to that batch. The separate training-null case uses `cell_2`, which belongs to training.

Valid cases compare labels with pandas' full Series equality, including categorical order/ordered status. They compare counts, normalized values and supplied PCA arrays, assert exact ordered observation membership, and confirm that the query output contains neither the selected annotation nor `label`.

Every invalid fresh-output case checks that no train/test/solution output exists. The sentinel case checks unchanged preexisting contents. This establishes rejection before writes for these validation failures. It does **not** establish transactional/atomic writing of all three outputs if a later I/O operation fails on an otherwise valid input; the patch makes no such claim.

## Checks actually performed by this reviewer

1. Read task diff, complete new regression, applicable repository/common instructions, common file schema and field-copy helper. No applicable `AGENTS.md` was present at the inspected checkout/ancestor paths.
2. Ran `git diff --check`: exit 0.
3. Inspected the implementer's persisted native Viash 0.9.7 test log, which reports **2 of 2 registered scripts succeeded**, including all eight new CLI cases. The candidate source hashes match the implementer's recorded hashes. I did not rerun that candidate suite.
4. Independently executed the new regression against the retained **unmodified generated native processor executable**, replacing only the regression's development `meta` block with its executable path. The valid baseline passed; the first invalid case then failed specifically because the original processor **accepted missing training labels and wrote outputs**. This is a meaningful negative challenge, not a failure caused solely by expecting a new diagnostic.
5. Independently opened the retained native discovery's input, train/query/solution and three prediction H5AD files using the pinned environment. The data contain 12 cells, split 10/2; five actual source nulls all persist in training; query truth has zero nulls. KNN predicts `["nan", "A"]`; majority/random controls predict `["A", "A"]`. The KNN `"nan"` is an ordinary nonmissing prediction string, so downstream null detection cannot recover its missing-training-label origin. Cell ordering and train/query disjointness were also checked.

The negative challenge used Python 3.12.16 and the existing generated native Viash wrapper. The retained discovery was inspected with AnnData 0.11.4, NumPy 2.2.6, pandas 2.2.3 and scikit-learn 1.6.1. No Docker, Nextflow or hosted CI execution was performed by this reviewer.

The regression challenge command was:

```bash
/workspace/scratch/04ec67b05786/life20002-env-20261203/bin/python \
  /workspace/scratch/04ec67b05786/label-patch-review-evidence-20261203/original_regression_driver.py
```

Run from `/tmp`, with that environment's `bin` first in PATH, the pinned core package source on PYTHONPATH, and BLAS/OMP thread counts set to 1. The test driver exits 1 as expected; the outer check asserts the exact expected failure and exits 0.

## Retained review evidence

Directory: `/workspace/scratch/04ec67b05786/label-patch-review-evidence-20261203`

- `original_regression_driver.py`: new regression with only its Viash metadata block replaced.
- `original_regression.log`: valid baseline success followed by missing-training-label acceptance failure.
- `original_regression.json`: command, executable/test hashes and expected-failure assertion.
- `inspected_native_discovery.json`: independently inspected H5AD facts and source hashes.

The original generated executable SHA-256 is `5789b509985d96570146871237ffc672d32c5d1ea8ad12c44116373af2e266fb`. The discovery input H5AD SHA-256 is `efcd23436d4743d19854b533de2e236b67c00d4844b00e02ab1a886c3ba1702d`.

## Reviewed candidate SHA-256 values

| File | SHA-256 |
|---|---|
| `CHANGELOG.md` | `6200b76e7380a60c9b009bafc3634c2d9910366b08d77359f86f579b94902653` |
| `src/data_processors/process_dataset/config.vsh.yaml` | `be23289792d0bc8e1c1392c73cfeb15892d6c845a7439b87d594bb0254e3e4e3` |
| `src/data_processors/process_dataset/script.py` | `e4196855cef304a6874c46d273aaeb2670ef4ebc176a69b66621855cdc0dd788` |
| `src/data_processors/process_dataset/test_labels.py` | `a577ab9eaa81f87e105df66c79b4c5b9fe110e425782cdcd1e119390ee17004d` |

Inspected candidate native-test log SHA-256: `c848bbbafa950708719547182a5e302cb658836129e8540aa7e207820a087a37`.

No task or catalog files were edited by this reviewer. No commits, pushes or merges were performed. No review job remains running.
