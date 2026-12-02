# Fixed-split random-control reproducibility protocol

Declared 2026-12-02, Asia/Singapore, before this continuation scores the official
resource or selects any control seed from its results. Existing LR/KNN seed-123
scores are already public; this is a reproducibility/control audit, not a blinded
method comparison or accuracy-improvement study.

## Scope and pinned starting point

Extend existing catalog draft #3416, preserving all earlier evidence. Add an
independent focused task patch exposing an optional random_labels seed. Omission
retains global numpy.random.choice and its incoming-state behavior. Explicit
uint32 seeds (including zero) use an isolated numpy.random.RandomState with the
same choice algorithm and training-label frequency distribution. No global RNG
reset, cell filtering, label recoding, preprocessing change, or method tuning.
This is an opt-in reproducibility extension, not a claim that stochastic negative
controls are inherently erroneous.

- Catalog base: 6468f74f4c4bd9a70b4f946a323b0f185305a30f; upstream main3924a870f2e90afc335a10e943d37cfaca94fcdc.
- Task base: f37b6048a071ee81280b05e4b5c582903fa6287b.
- Common: d2678f23bc1ac2ec0a87574b6622bbbc00828e6f.
- Python core: 1a25802f0a764a3edc7ec17947ac24c6d5c2a12d.
- Viash0.9.7 SHA256: 63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4.
- Official input: https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad
- Input SHA256: ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c.
- Input:600cells,1500features,supplied50PCs. CC BY4.0 provenance/attribution in parent bundle.
- Unchanged processor: seed123, num_test_batches1, obs_batch=batch, obs_label=cell_type.
- Expected partition from prior published audit:344train/256query, batchA29 held out.

## Locked comparisons and outputs

1. Build actual generated native Viash components (.engines := []), using the
   existing pinned Python dependency set. No Docker/Nextflow execution is implied.
2. Re-run unchanged default Logistic Regression and KNN. Finish predictions before
   opening solution labels for analysis. Preserve all cells, class support, and
   unseen query labels. These are fixed reference scores, not tuned contenders.
3. Execute the candidate random_labels component with every integer seed0..31,
   once per seed per campaign. Repeat seeds0 and31 in additional independent native
   processes and require identical ordered predictions and score outputs.
4. Execute unchanged majority_vote and true_labels controls on the same split.
   Negative controls use training-label frequencies only; the positive control is
   permitted to read solution labels by its declared task API.
5. Rotate solution labels cyclically by one row while retaining cell IDs and
   metadata. Re-execute random_labels(seed0), majority_vote and true_labels.
   Require identical negative predictions and exact positive copies of the changed
   solution. This is a constructed information-flow test, not biological inference.
   Do not use the perturbed positive control as a scoring/normalization anchor.
6. Run unchanged original accuracy and F1 components for every base prediction,
   preserving raw accuracy, macro/micro/weighted F1 and input/output identities.
   Compare repeat-seed scores exactly. Retain raw H5AD predictions/scores and CSVs.
7. For seeds0 and31, run the full original script in a clearly labelled direct-
   Python reference process with controlled global np.random.seed. Compare the
   resulting predictions to the seeded candidate. This reference is not a native
   execution of a previously nonexistent seed option. Test omission compatibility
   against controlled incoming RNG states, without hoping unseeded draws differ.
8. Run existing component tests plus new registered seed regression. Run unchanged
   old generic tests. Demonstrate old CLI rejects the new seed option; describe that
   as an unsupported feature, not an old correctness failure. Validate seed bounds.

## Analytical primary endpoint

Conditional on this fixed training set and query labels, let p_l be the observed
training frequency of label l and q_l its query support. For n query cells,

    E[accuracy] = sum_l q_l p_l / n
    Var[accuracy] = sum_l q_l p_l (1-p_l) / n^2.

Use zero probability for query labels absent from training. Calculate these from
integer class counts with exact rational arithmetic, then report decimal forms.
For the32locked seeds report all individual values, mean, sample SD, min/max,
and the difference between observed mean and analytical expectation. Do not
require a favourable significance threshold or discard outlying seeds. The
random draws are conditionally independent algorithmic draws; cells are not
asserted to be independent biological replicates. No biological CI is calculated.
F1 variation is descriptive under the unchanged official metric implementation;
no fixed-vocabulary macro-F1 change is introduced.

## Control-anchored scaling: secondary descriptive endpoint

Pinned reporting source: openproblems-bio/openproblems commit
b8223c2edcc67106f44b43e7e3fb68fcc1d5873b, reporting/generate_qc/script.R and
reporting/render_report/report-template.qmd (source paths under src/).
For each seed and each metric separately, reconstruct the reporting rule using
exactly one random realization plus majority_vote and true_labels:

    lo = min(random, majority, true); hi = max(random, majority, true)
    scaled(method) = (raw(method) - lo) / (hi - lo).

All four evaluated metrics are higher-is-better. Record which control sets each
bound; if hi==lo, record undefined rather than substitute a number. Do not pool
32random realizations as32controls, which would change the estimator. If a fixed
control always sets the bound, explicitly report that random variation did not
change scaling. This is a formula reconstruction, not execution of the R report.
A shared positive affine transform preserves single-metric method ordering;
no within-metric ranking-reversal claim will be made.

## Verification, repetition and publication

Run two full campaigns with fresh source clones and downloads, reusing one pinned
Python environment. Pin patch and all consumed source hashes before execution.
Record setup/component commands, exits, runtime and child-process peak RSS.
Retain failed development attempts and distinguish them from completed campaigns.
An independent reviewer will recompute scores from confusion counts, reconstruct
training frequencies, the analytical mean/variance and scaled-score formula, and
check repeated source/prediction/score hashes. AI review is not human peer review.

Publish compact code/results under this directory, a checked nested repro.json,
and the expanded parent manifest. Large expression matrices stay outside Git and
are recreated by the runner. Publish a focused task draft and update existing
catalog#3416 after evidence and review are complete. No new catalog claim,
leaderboard credit, biological generalization or LIFE-20002 solution is claimed.
PCA fitting/panel/dimension/provenance, donor-overlap and plate-layout work in
parallel branches are explicitly outside this continuation.
