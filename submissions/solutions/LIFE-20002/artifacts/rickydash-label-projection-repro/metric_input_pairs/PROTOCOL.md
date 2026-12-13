# Metric input-pair validity: declared confirmation protocol

## Scope and discovery

This is a further correctness/reproducibility contribution to the existing
LIFE-20002 catalog draft #3416. It builds on Open Problems label projection and
adds no new classifier, biological-generalization claim, or catalog solution.

Upstream task baseline is `f37b6048a071ee81280b05e4b5c582903fa6287b`; common is
`d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`; Python core is
`1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`. Catalog base is the completed
`90524461a9d3ad338fc4976a1097e33c531f8824` contribution, incorporating upstream
`3924a870f2e90afc335a10e943d37cfaca94fcdc`.

Exploratory synthetic direct-Python probes already found that the current
accuracy and F1 scripts reject ordinary ordered-ID mismatches, but accept empty
pairs, duplicated identifiers on both sides, and mismatched prediction dataset
or normalization metadata. Empty pairs produce nonfinite raw values. These
probes informed the repair and are not portrayed as blind confirmations.

The existing API requires dataset_id and normalization_id strings in both files.
All inspected official producers copy these fields from the query. The current
API does not explicitly require unique/nonempty observation identifiers. This
repair will make nonempty, unique, identically ordered cell identities explicit.
Duplicate rejection prevents ambiguous identity; it does not imply that every
previous position-based score with duplicate identifiers was numerically wrong.
No sorting, reindexing, automatic renaming, label recoding, feature fitting, or
score-formula change is in scope.

## Primary confirmation

Before this contribution's official-resource scoring is run, commit this protocol.
Implement guards in both metric components that reject:

- empty observation sets;
- duplicate observation identifiers on either side;
- unequal ordered observation identifiers (preserving the existing contract);
- absent or unequal dataset_id / normalization_id metadata.

A registered shared native component regression will check independently known
scores for valid synthetic pairs and reject duplicate, empty, reordered,
unequal-length and metadata-invalid pairs before any score output is written.
Run the regression against unchanged production scripts and the candidate;
retain expected original failures and full command logs.

## Locked real-resource comparison

Use only the official small prepared immune-cell resource:
https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad

SHA256: `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`.
The previous contribution established its 600 cells, 1500 features, three batch
categories and supplied 50-dimensional PCA. This experiment preserves those
prepared fields and their existing provenance. Dataset licensing/attribution is
recorded in the parent bundle.

Generate one split with the unchanged processor, seed 123, one held-out batch,
`obs_batch=batch`, `obs_label=cell_type`. The previously published split is
344 training / 256 query cells. Run unchanged default Logistic Regression and
KNN using only training labels and the unlabeled query file. Complete both
prediction runs before opening truth for the audit and metric calls. No
filtering, tuning, vocabulary remapping or model selection is allowed.

This is a compatibility comparison with already public scores, not a blinded
performance experiment. Compare original versus repaired official accuracy and
macro/micro/weighted F1 on both prediction files, preserving every query cell
and reporting full label support including unseen query labels. Primary
compatibility criterion: identical raw metric values and correct provenance.

In addition to the two unmodified prediction pairs, construct the following ten
robustness pairs from the Logistic Regression output and its solution:

1. Duplicate the first two identifiers in both inputs, leaving row values fixed.
2. Duplicate those identifiers in the prediction only.
3. Reverse prediction rows with their attached identifiers and values.
4. Drop the first prediction row.
5. Empty both files.
6. Empty only the prediction.
7. Change prediction dataset_id.
8. Change prediction normalization_id.
9. Remove prediction dataset_id.
10. Remove prediction normalization_id.

Each pair is scored by both components in both variants. Record exit status,
output existence, raw score values (explicitly marking nonfinite values), metadata,
input/output hashes, elapsed time and child-process peak RSS. Candidate invalid
pairs must fail before output writes. Original behavior is measured, not inferred
from a mock implementation. A synthetic swapped-duplicate-label case separately
illustrates identity ambiguity. These variants are constructed robustness tests,
not claims that the official resource or published benchmark is corrupted.

## Reproduction and independent verification

Use Viash 0.9.7 generated native executables, Python 3.12 and pinned requirements.
Docker/Nextflow execution is a separate gate and is not claimed here. Limit BLAS
and OpenMP threads to one. Preserve command logs, environment/source identities,
small raw prediction/score H5AD files and derived tables; do not commit expression
matrices or full solution files.

Repeat the completed campaign from fresh task/core clones and fresh checked
resource/Viash downloads. Reuse of the installed Python environment will be
explicit. Compare stable output bytes separately from timing/log differences.
A separate AI reviewer will reconstruct split/identity/provenance behavior,
recompute valid official metrics from integer confusion counts, inspect all
expected failures and review compatibility with the existing label-encoding
repair #42. AI review is distinct from external human peer review.

All twelve pairs and both methods/components are retained regardless of outcome.
No biological uncertainty interval or speed/gain claim is planned. Any failed
attempt, code correction, unsupported path or blocked hosted check is disclosed.

## Related work and publication boundaries

Preserve seed-zero #41 and batch-validity #43, existing catalog #3416, encoding
#42/#3823, and the other continuation's PCA/macro-F1/numeric-provenance #3825.
No duplicate input-pair repair was found in the refreshed issues/PRs. This work
will use an isolated task draft and extend #3416, not create a related catalog
claim. No merge, force push, paid compute, or permission change is authorized.
