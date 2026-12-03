# Observed-batch split validity: protocol

Declared on 2026-12-02 before this follow-up executes processor comparisons or
scores. This extends the existing LIFE-20002 split audit in catalog PR #3416;
it is not a separate catalog credit claim. Public author: RickyDash, with
GPT-6 Astra Pro assistance.

## Finding to test

At task source `f37b6048a071ee81280b05e4b5c582903fa6287b`, the processor samples
all declared categorical batch levels, including levels with no observations.
It also accepts zero or all test batches. Source inspection and a preliminary
pandas expression check suggest empty partitions can be written successfully.
The full AnnData/Viash execution has not yet been tested for this follow-up.

## Fixed comparison

- Original task revision above; common `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`;
  core helper `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`.
- Candidate: sample observed groups in the existing categorical order, accept
  plain string batches via categorical conversion, reject missing batch values,
  and require `1 <= num_test_batches < n_observed_batches` before output writes.
  Plain strings use pandas' inferred sorted string categories. The independent
  seed-zero patch in task PR #41 is not included in this candidate.
- Viash 0.9.7 generated native executable, `.engines := []`; pinned Python
  dependencies. No Docker/Nextflow claim.
- Synthetic fixture: categorical batches A, B and unused UNUSED, four cells;
  seed 5, k=1. Other fixed cases cover nonalphabetical category order, strings,
  missing values, k=-1/0/all/too-large, one/zero observed group, a custom batch
  column and a valid multi-group holdout. Regression fixture details may be
  expanded to catch a concrete omission; record any amendment.
- Official resource:
  `https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad`,
  SHA-256 `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`.
  Keep all 600 cells and all prepared features/PCA. Compare the unchanged file
  with a derived file adding an unused batch category only. Use seed 9, k=1
  to expose sampling of the fourth unused level; this seed is selected from
  the sampling algorithm, not from a classifier score. Use seed 123, k=1 for
  the existing valid-input compatibility comparison. Also test k=0 and k=3
  on the unchanged three-batch resource and a deliberately missing batch value.

## Outcomes and interpretation

Primary outcomes: exit status, selected batch names, exact ordered cell
memberships, complete/disjoint nonempty partitions, query/solution alignment,
label absence in query, and unchanged numeric input fields. Adding an unused
category must not change the candidate's memberships relative to the original
metadata with the same seed. Invalid cases must stop before writing outputs.

Secondary compatibility check: unchanged official Logistic Regression and KNN,
default parameters and supplied PCA, on the seed-123 original/candidate split.
Finish all predictions before inspecting labels for scoring. Report accuracy
and official macro/micro/weighted F1, elapsed time, peak RSS and warnings. Do
not tune, select cells or remap labels. Retain every unseen query class. Prior
seed-123 scores on this resource are already public in #3416; this is a software
compatibility check, not a blinded performance comparison.

Repeat the bounded campaign in fresh work directories. Independently review
the patch and regenerate split checks/metrics from raw outputs. No cell-level
uncertainty or biological-generalization claim is planned. An added unused level
and a missing-value perturbation are constructed robustness inputs, not evidence
that the unmodified official resource contains these defects. Preserve data/code
licenses separately; original expression data stays outside Git.
