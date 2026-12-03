# Complete source labels before label projection

Declared 3 December 2026 before the new native synthetic confirmation or
official-resource execution. This is a focused continuation of catalog draft
#3416, not a new solution, milestone or method-performance claim.

## Hypothesis and prior information

At task revision `f37b6048a071ee81280b05e4b5c582903fa6287b`, the processor
copies the configured source annotation into training/solution labels without
checking missing values. KNN and Logistic Regression call `astype(str)` on
training labels; majority/random controls instead use `value_counts()`, which
omits actual missing values. The pinned generic validator checks slot presence.
A discovery probe of these expressions in an unpinned base runtime yielded KNN
predictions `['nan', 'A']` while controls retained only A. This is not yet
evidence of the full processor/H5AD/native workflow.

The fresh issue/PR search found no processor-level null-label repair. Task #42
addresses metric label-storage invariance and distinguishes actual nulls from
literal `nan` at scoring; this proposed input guard is complementary. Existing
#41/#43/#44/#45, the scaled/balanced LR proposal #32, and parallel PCA, donor,
encoding and plate-layout work remain separate.

## Fixed implementation scope

If confirmed, validate the entire selected `--obs_label` column immediately
after reading the source, before splitting or writing outputs. Raise an
explicit exception for an absent column or any actual `isna()` value. Do not
drop rows, impute, coerce labels to strings, select a different split or change
methods. Honor a custom label-column name and ignore unused annotation columns.
Literal strings `nan`, `None`, `NA`, `unknown`, empty strings and whitespace
remain unchanged; blank-string ontology is outside this null-only proposal.

Checking label presence while preparing a supervised solution does not permit
query labels to enter model fitting or prediction. External train files that
bypass the processor are outside this guard.

## Primary deterministic evidence

Construct a small complete common-format AnnData fixture with categorical
batches `query` and `train`; select the query batch with a prechecked nonzero
Python seed, one held-out batch, and no data-driven split search. Ten training
cells comprise five actual-null labels near PCA coordinate 0 and five A labels
near coordinate 100. Two query cells, both labelled A, lie near those clusters.
Use the unchanged default KNN (k=5), majority and random controls. Compare the
emitted labels and training vocabulary, not synthetic accuracy/F1, because this
is deliberately malformed input and a degenerate scoring case.

The original processor must be exercised through its generated native Viash
entrypoint. Record whether it writes missing labels, whether KNN emits a
literal `nan` class and whether both controls omit those annotations. Candidate
rejection must precede all three output writes. A test-only application of the
new regression to the original production script should fail for the intended
missing-label acceptance, not a setup or import error.

Registered regression cases will cover training-bound nulls, query-bound nulls,
literal `nan` alongside actual nulls, valid literal labels, a valid custom
annotation with missing unused annotations, and an absent selected column.
Use controlled categorical fixtures and fresh output directories. Invalid
inputs must not create outputs; existing sentinels, if tested, must be preserved.

## Fixed real-resource compatibility comparison

Use only the already studied official 600-cell common test resource:

- URL: https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad
- SHA-256: `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`
- Processor: `seed=123`, `num_test_batches=1`, `obs_batch=batch`,
  `obs_label=cell_type`; supplied expression/HVG/PCA unchanged.
- Baselines: existing default Logistic Regression and KNN.
- Raw metrics: original accuracy plus macro, micro and weighted F1.
- Compare original vs repaired processor output bytes/ordered cells, selected
  batches, label support, numeric fields, baseline predictions and raw scores.
- Also test a label-column alias, and controlled source copies with one null
  in a training-bound row or a query-bound row. The latter are invalid-input
  tests, not alternate biological benchmark datasets; do not fit/score them.

Previous valid-resource scores, the A29 query category, 344/256 split sizes,
label support and the one unseen query progenitor label are already public and
known. This is a compatibility check, not blinded model evaluation. Retain every
cell and unseen/rare label. No tuning, feature selection, label mapping or
parameter selection will depend on new query results.

## Runtime, checks and limits

Pin Python 3.12 and package requirements, task revision above, common revision
`d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`, core revision
`1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`, Viash 0.9.7 and its checksum.
Execute generated native executable runners with engines disabled explicitly;
Docker and Nextflow are not available and must not be reported as executed.
Record commands, exit codes, source/input hashes, elapsed time and child peak
RSS; use one BLAS/OpenMP thread. No speed superiority claim is planned.

Run the existing processor tests and focused regression, then independent
source/evidence review and reproduction from a clean source directory if
resources permit. Preserve raw small outputs and derive summaries from them.
Schema/checksum checks are packaging validation, not scientific verification.

Synthetic invalid annotations establish a software-contract inconsistency.
The official small resource establishes valid-input compatibility only. Neither
establishes how often public datasets contain missing labels, independent-study
generalization, biological replication or a solution to LIFE-20002. Credit the
Open Problems authors, Dominguez Conde et al., and CELLxGENE; code and data
licensing remain distinct.
