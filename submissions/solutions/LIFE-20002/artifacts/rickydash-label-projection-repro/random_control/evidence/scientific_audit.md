# Scientific audit and proposed locked protocol: random-control reproducibility

Prepared 2026-12-02 by the scientific-contract subagent. This is a **pre-execution
recommendation**, not a report of a completed random-control campaign. No new
official-resource control predictions or scores were produced by this subagent.
The root should commit the chosen protocol before that execution.

## One bounded next contribution

Make the existing `random_labels` negative control reproducible when explicitly
requested, then quantify its random-draw variability on the **already established,
fixed seed-123/A29 test split**. Keep the original training-frequency categorical
sampling algorithm and omitted-seed behavior. This adds no classifier, dataset,
split strategy, preprocessing or framework.

The current control calls NumPy's global `np.random.choice` using training-label
frequencies. Neither its config nor the inherited control API exposes a seed.
Consequently, fixing Python's processor seed does not fix this NumPy draw. A
component-level optional NumPy seed is separate from the existing processor
seed-zero repair. The scientifically relevant consequence is a variable chance
control and potentially variable **scaled values**, even when split and learned
method predictions are fixed. A common positive affine scaling cannot reorder
methods for one dataset/metric; no ranking-change claim should be presumed.

### Source anchors inspected

- Task base: `f37b6048a071ee81280b05e4b5c582903fa6287b`.
- [Random-label script](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/control_methods/random_labels/script.py): training label `value_counts`, normalization by total, then `np.random.choice(..., replace=True, p=...)`.
- [Random-label config](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/control_methods/random_labels/config.vsh.yaml): registered negative control; no seed argument.
- [Control API](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/api/comp_control_method.yaml): all controls receive train, test and solution paths. This grants positive controls access to truth; it does not establish that negative controls consume it.
- [Majority script](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/control_methods/majority_vote/script.py): uses the most frequent training label only.
- [True-label script](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/control_methods/true_labels/script.py): intentionally reads the solution labels.
- [Task workflow](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/workflows/run_benchmark/main.nf): `fromState` passes train/test, adds solution for controls, and merges `state.paramset`. The common helper expands parameter sets for all supplied components, including controls.

Local source copies: `task_metric_pairs/src/control_methods`, `src/api`, and
`common/nextflow_helpers/helper.nf`. No source files were edited.

Fresh connected GitHub searches for `random` returned no task issue and only
processor-seed PR #41 among PRs. This is a narrow duplicate check; the root's
broader branch/PR collision check remains necessary.

## Scaling implementation verified

The reporting source was fetched at Open Problems commit
`b8223c2edcc67106f44b43e7e3fb68fcc1d5873b`, independently of the task base:

- [QC scaling](https://github.com/openproblems-bio/openproblems/blob/b8223c2edcc67106f44b43e7e3fb68fcc1d5873b/src/reporting/generate_qc/script.R), `check_metric_scaling`, lines 262-277. File blob: `51f7511f56c0624c496ecfa4b49b6e2497509451`.
- [Report normalization](https://github.com/openproblems-bio/openproblems/blob/b8223c2edcc67106f44b43e7e3fb68fcc1d5873b/src/reporting/render_report/report-template.qmd), the `normalization` block. File blob: `27db33aaac1536876e2aed0cf181437139d7d7ac`.

For each dataset and metric the code takes the minimum and maximum across
**all control methods**, then computes `(value - control_min) /
(control_max - control_min)`. It reverses this quantity for metrics to minimize.
The four label-projection metrics are to maximize. With correctly functioning
true labels, the maximum should be one. The minimum must be measured separately
for every metric: it can be majority vote rather than random labels.

For replicate r and metric j, use only its three controls:

```
low[r,j]  = min(random[r,j], majority[j], true[j])
high[r,j] = max(random[r,j], majority[j], true[j])
scaled[method,r,j] = (raw[method,j] - low[r,j]) / (high[r,j] - low[r,j])
```

Treat each seed as an alternative complete control realization. **Do not pool
all 32 random realizations as 32 controls**: that would take an extreme across
draws and answer a different question. Record the control attaining the minimum,
including ties. If `high == low`, record undefined scaling explicitly; do not
replace it with zero or silently omit it. The existing report template later
fills missing scaled entries with zero, so any local formula reconstruction
should expressly disclose its handling of this boundary and avoid pretending to
be a full report-pipeline reproduction.

The formula is source-verified. The R report, Docker and Nextflow have **not**
been run here. Call the proposed derived table a reconstruction of the pinned
control-scaling formula, not evidence that the complete reporting workflow ran
or that a public leaderboard changed.

## Recommended pre-execution protocol

### Inputs and fixed comparisons

1. Pin task base, common submodule `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`,
   helper core `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`, Viash 0.9.7,
   reporting source above, patch bytes, and the existing `metric-env` lock.
2. Use only
   `https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad`,
   SHA256 `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`.
   This is the 600-cell, 1,500-feature software test resource.
3. Recreate the original processor's nonzero seed-123 split, `obs_batch=batch`,
   `obs_label=cell_type`, `num_test_batches=1`; require the known A29 holdout,
   344 training cells and 256 query cells, and the previous ordered identities.
   Do not test alternative holdouts in this continuation.
4. Run unchanged default Logistic Regression and KNN once, then freeze their
   predictions as comparators. Reuse their existing PCA input unchanged. No
   retraining, tuning, class filtering or result-dependent seed choice.
5. Run unchanged majority-vote and true-label controls. True labels are a
   pipeline positive control, not a predictive baseline. Only the positive
   control and scoring/audit code should consume held-out labels.

### Candidate and deterministic correctness checks

Add one optional seed to `random_labels`, with omission leaving existing global
NumPy RNG behavior unchanged. Every allowed explicit seed, including zero, must
be honored. If using `np.random.seed`/RandomState for the smallest compatible
change, document and validate its supported integer range rather than silently
promising Python `random`'s different seed semantics.

Use synthetic fixtures for controlled before/after regression checks:

- Explicit seed zero and a nonzero seed give exactly the oracle sequence from
  the declared pinned NumPy RNG, independent of two controlled ambient states.
- Omitted seed continues from controlled ambient state, exactly matching the
  original algorithm. Never require two entropy-seeded runs to differ.
- Fixed seed output is identical across independent generated-executable runs.
- A synthetic known training distribution produces the expected sampled labels;
  no additional unseen label can be generated from zero training probability.
- Training support with one class gives deterministic predictions, as mathematically
  expected, regardless of seed. This is a useful boundary, not proof of a rich
  biological benchmark.

### Fixed official-resource campaign

Use exactly **32 random-control seeds, integers 0 through 31**, and retain every
draw. This is a small computational-variability characterization with a known
analytic accuracy distribution, not a biological sample-size calculation.
Do not add more seeds because the observed range looks interesting. Repeat at
least seeds 0 and 31 in independent executable processes for reproducibility;
if inexpensive, a complete fresh 32-seed repeat supplies stronger byte evidence.

Run the official accuracy/F1 components on each control and the frozen learned
comparators. Retain raw accuracy, macro F1, micro F1 and weighted F1. Do not alter
their observed-class vocabulary or formulas: the parallel fixed-class macro-F1
work is explicitly outside this experiment.

Check all cell/metadata pairing invariants using the existing audit, preserve
all query cells, and report complete train/query support and unseen query labels.
Record prediction/scorer timings and peak RSS, source/config hashes and exact
commands. Use one BLAS/OpenMP thread. Native Viash success is distinct from
Docker/Nextflow success.

### Analytic chance oracle and summaries

After predictions are fixed, let `n_train[c]` and `n_query[c]` be class counts,
`p[c] = n_train[c] / N_train`, and `N = N_query`. Missing training classes have
probability zero. With independent draws with replacement:

```
E[accuracy]   = sum_c n_query[c] * p[c] / N
Var[accuracy] = sum_c n_query[c] * p[c] * (1 - p[c]) / N**2
```

These quantities are conditional on fixed observed labels and frequencies.
The SD is **computational randomness**, not uncertainty about biological
generalization. If reporting a Monte Carlo SE for the 32-draw mean, use
`sqrt(Var[accuracy] / 32)` and label it accordingly. Do not use cells as biological
replicates or report biological confidence intervals.

Report the 32 raw draws and their mean, sample SD, min/max and preset quantiles
alongside the exact conditional accuracy expectation/SD. No stochastic
agreement threshold is a test gate: a particular finite sample can legitimately
deviate. Deterministic RNG-oracle agreement is the implementation test.
Expected confusion counts are not generally enough to recover expected F1;
do not substitute F1 of an expected confusion matrix for expected F1.

For each of the 32 draws, reconstruct the pinned scaling formula separately
for every metric and each frozen comparator. Report the resulting range/SD and
minimum-anchor identity. A per-metric ordering cannot change under the same
positive affine map. Any multi-metric aggregate sensitivity would be a separate
explicit calculation, not a presumed consequence and not a public ranking claim.

### Truth-intervention check

Use a deterministic alternative solution file retaining all IDs, metadata and
dimensions but rotating the label values by one cell. For random seeds 0 and 31,
require identical negative-control predictions before/after this intervention;
require identical majority predictions as well. True-label predictions should
follow the changed solution exactly. This tests causal dependence on the
solution argument at prediction time; it does not mean the negative control's
scores should stay unchanged after changing ground truth.

The intervention is an explicit test fixture, not a replacement evaluation
dataset. Do not mix its scores into the 32-seed summary.

### Scope and workflow limitation

The optional seed does not automatically seed default benchmark runs. The
existing workflow can forward it through a declared parameter set:

```yaml
random_labels:
  seeded_0:
    seed: 0
```

This forwarding path is source-audited but Nextflow execution remains untested
here. The processor's seed is not automatically propagated to the control.
Leave the production default unchanged and explain how callers opt into a
reproducible draw. Do not register all 32 seeds as simultaneous production
negative controls.

## Discovery already performed and limits

Read prior completed `metric_input_pairs` README, checkpoint, published support,
metrics and resource metadata. Before this proposed lock, a lightweight analytic
discovery calculation from **previously published** support gave a training-prior
chance accuracy expectation of `0.06113735465116279`, conditional SD
`0.014595764759384256`, and majority accuracy `0.15234375`. It did not generate,
fit, select or score any new official-resource prediction. These are design
observations, not prospective confirmation results. Recompute them independently
in the committed campaign from pinned files. The split and learned comparator
scores were already known from the completed previous contribution; do not
describe this continuation as an unseen biological holdout evaluation.

No source edits, public posts, new model executions or official-resource
random-control scoring were made by this subagent. This report is the sole
written deliverable of this discovery task. Next action: root incorporates and
commits the final protocol, then implements/tests the focused optional seed and
executes the declared campaign.
