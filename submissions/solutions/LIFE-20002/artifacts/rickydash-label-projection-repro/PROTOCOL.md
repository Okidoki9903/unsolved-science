# Locked protocol: label-projection split reproducibility

This protocol is committed before inspecting the official resource's labels or
running baseline predictions. It specifies a software reproducibility experiment,
not a biological generalization or leaderboard claim.

## Sources and scope

- Catalog base: `eeea7bc22b9913dcdafa941639f91c50e2f9999b`.
- Task base: `f37b6048a071ee81280b05e4b5c582903fa6287b`.
- Task common submodule: `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`.
- Open Problems Python helpers: `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`.
- Viash: `0.9.7`, executable runner with native engine selected by the explicit
  runtime override `.engines := []`. Docker and Nextflow are unavailable here.
- Official small input:
  <https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad>.
  SHA-256: `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`.
  This is a test resource, not a representative atlas evaluation panel.

## Primary correctness question

Does the actual data processor honor every explicit integer seed, including zero,
independently of incoming Python RNG state? Does omitting the seed preserve the
existing behavior of not explicitly reseeding?

The proposed production repair changes only the truthiness guard to an explicit
`is not None` guard. Synthetic categorical-batch tests use controlled incoming
RNG states and compare exact output membership with `random.Random(seed).sample`.
The original source must fail the zero-seed regression, and repaired source must
pass zero, nonzero (`123`), and omitted-seed cases. Separate executable processes
exercise actual argument injection. No conclusion depends on two entropy-seeded
runs happening to differ.

## Real-resource executions fixed in advance

Run the official processor with `obs_batch=batch`, `obs_label=cell_type`,
`num_test_batches=1`, and seeds `0` and `123`. Seed `0` is the primary reproducible
example; `123` checks compatibility. Repeat each repaired seeded processor in
independent executable processes and require identical ordered memberships.

For each split run the existing, unchanged `logistic_regression` and `knn`
components with their default estimator settings and prepared `X_pca` input.
No scaling, balancing, hyperparameter search, label remapping, feature selection,
new preprocessing, or class filtering is introduced. The split, method choices
and metric set are fixed before scores are inspected. Existing prepared PCA/HVG
fields remain part of the official input contract; this does not claim a strictly
training-fitted preprocessing protocol.

Preserve all query cells and run the official `accuracy` and `f1` components.
Report raw accuracy, F1 macro, F1 micro and F1 weighted, plus process wall time and
peak resident memory. Metrics are execution checks, not estimates of biological
generalization. Do not calculate cell-level confidence intervals or select the
best seed. Report convergence warnings rather than changing defaults after seeing
results.

## Split and evidence integrity

Record ordered batch categories, chosen batches, cell and feature membership
hashes, input/config/source hashes, exact parameters, and environment versions.
Check unique cell IDs, full partition, train/query cell disjointness, train/query
batch disjointness under this batch-holdout protocol, aligned query/solution
indices and features, and absence of labels from method-facing query inputs.

After prediction, report complete observed training/query class support and
query labels absent from training. This diagnostic cannot alter splits, features,
methods or predictions. Describe batches by actual metadata; do not promote a
batch holdout into a donor- or study-holdout claim without supporting provenance.

Keep raw small predictions, official score files and command logs. Keep source
data external and checksum-pinned. A focused audit utility may accompany this
evidence but must not change the official task API.

## Contribution boundaries

Credit Open Problems and acknowledge the existing catalog audit
`LIFE-20002/jakeybakeypants-spec-audit-single-cell-benchmark`. This work addresses
the distinct seed-zero/split-identity defect. It does not adopt that audit's
proposed benchmark identifier, thresholds or biological conclusions. Any static
manifest/schema validation is packaging evidence only. No merge is authorized.
