# LIFE-20002 technical continuation audit — 2 December 2026

## Selected next contribution

Add an **optional seed for the existing `random_labels` negative control**, while
preserving its current sampling distribution and omitted-seed behavior. Pair this
small API extension with the parent's predeclared fixed-split, 32-seed variability
audit. Randomness itself is not a defect: the useful improvement is making a
particular control draw repeatable and quantifying algorithmic variation.

The live task remains at upstream main
`f37b6048a071ee81280b05e4b5c582903fa6287b`. The audit started at 08:26 UTC
(16:26 Singapore). Current task PRs #41–44 remain distinct from this extension.

## Exact existing contract and source findings

`src/control_methods/random_labels/script.py` reads training and query data,
computes `input_train.obs.label.value_counts()`, normalizes those counts, and
draws one label per query cell with `np.random.choice(..., replace=True, p=...)`.
It receives a solution path through the control API but does not read it. The
config has no seed argument; `np.random.choice` consumes the process-global
legacy NumPy random state. No component-specific repeatability guarantee is
currently declared.

The proposed option does not change that distribution, value-count ordering,
replacement rule, output metadata, or use of training labels. The implementation
selects `np.random` when `seed is None`, and a local `np.random.RandomState(seed)`
otherwise. Explicit zero is valid. A local seeded generator leaves the incoming
global generator unchanged. `RandomState` is chosen here for compatibility with
the control's existing legacy sampler, not as a general recommendation for new
NumPy code. NumPy recommends `Generator` for new code, while documenting the
legacy generator's fixed-seed compatibility policy separately.

The seed parameter uses Viash `long` with `min: 0` and `max: 4294967295`, covering
NumPy's entire permitted scalar seed range. There is no default in the config.
The generated native parser was inspected and emits Python `None` when the
parameter is omitted; `example: 0` is not an executable default.

The parent committed the confirmation protocol before its official-resource
experiment at catalog commit `7b8570f6d8559305063bd9e9148d4f9b60b034c6`.
This implementation agent has not executed official-resource control predictions
or viewed their scores in this continuation.

## Why this has scientific value

Open Problems describes controls as quality checks and performance reference
points. Its current result schema explicitly identifies control methods as used
for scaling metric values. Making a random control draw repeatable improves
auditability; a fixed seed does not remove uncertainty or establish biological
generalization.

For a fixed query with labels `y_i` and training-label probabilities `p_c`, the
random-control accuracy has conditional expectation

`sum_i p[y_i] / n_query`.

Under the implemented independent draws with replacement, its conditional
variance is `sum_i p[y_i] * (1 - p[y_i]) / n_query**2`. An unseen query class has
training probability zero. These formulas concern randomness of the control,
conditional on this input split; they are not uncertainty over donors, studies,
or a biological population. The parent's audit should retain every query label
and keep predictions independent of held-out labels, using those labels only
for evaluation and the post-prediction analytical comparison.

## Fresh duplicate-work and neighboring-implementation check

Fetched all **40 task PR records** (open and closed) and **four actual issues**.
No PR description or issue addresses an optional seed for `random_labels`.

Relevant existing contributions:

| Work | Disposition |
|---|---|
| Task #41, seed-zero processor repair | Existing distinct draft; no random-control parameter |
| Task #42, label encoding and missing evaluation labels | Existing distinct draft; no training/control seed changes |
| Task #43, observed-batch and split validity | Existing distinct draft |
| Task #44, metric input-pair integrity | Existing distinct draft |
| Task #32, scaled/balanced logistic regression | Avoided |
| Task #13, benchmark workflow helpers | Does not provide control RNG handling |
| Task issues #1/#19/#27/#35 | Transfer/ontology/missing-method topics; no duplicate seed proposal |
| Other parallel chat | Owns PCA fitting/provenance/feature-panel and macro-F1 sensitivity; avoided |

Also inspected current batch-integration `shuffle_integration`, its shared
`utils.py`, `embed_cell_types_jittered`, and dimensionality-reduction
`random_features` sources/configs. These neighboring controls also use unseeded
NumPy operations and expose no common seed helper or contrary seed convention.
This supports describing the change as an opt-in reproducibility extension,
not claiming an ecosystem-wide promise was violated.

Neighbor revisions inspected:

- Batch integration: `b3da9d64e97045127b1abcc4e9b319af71da9069`.
- Dimensionality reduction: `360499d0a6a959b492dfbf3e7ebb9df7ea02078e`.
- Core: `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`.
- Common resources: `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`.

## Implemented candidate and synthetic execution

Isolated task worktree:
`/workspace/scratch/04ec67b05786/task_random_control`

Branch: `codex/random-control-seed-20261202-0825`

Local commit: `8e88c4a98cb1a982594bb30e2c32506abe60eade`

Tree: `7f9a8ab851b2e3c131137e746a4bdfabc3fe7e37`

Four changed files: control script, config, registered `test_seed.py`, changelog.
No GitHub write was performed by this audit/implementation agent.

Source SHA256 values:

- Script: `ffa2ca2dc2c767029ad331bd5cf6a6ff487fe80cc2b1ce775cf79f6b1e170a63`
- Config: `4e0295b89022531f3efb153c7231533ffba5996ff779657dd18839657253cfa3`
- Regression: `c2e750836af56798e29bcfa5b195a44350b893b86dcafefeb66e7e84d2e92efa`

The synthetic regression passed via a Python harness calling the Viash-generated
native executable. This is not a claim that the full registered component suite
or Docker workflow has run. It contains:

- Six controlled full-script cases: explicit 0, explicit 123, and None, each
  against ambient states 1 and 2. It checks exact predictions and the complete
  resulting global RNG state. No test relies on two unseeded draws differing.
- Eight native CLI runs: two repeats each for 0 and 123; one maximum seed; one
  omitted seed; two invalid range endpoints, which must not create output.
- Nonuniform training frequencies (A:6, B:2, UNUSED:0) and unrelated
  `solution_only` labels. Wrapped actual H5AD reads verify that only training and
  query files are read, and expected draws use training frequencies exactly.

All synthetic test code, source snapshots, help output, generated programs,
commands, and logs are preserved under
`/workspace/scratch/04ec67b05786/random-control-discovery/`.
Key files are `outcomes.json`, `synthetic_seed_regression.log`, `new_help.log`,
`run_synthetic.py`, `check_old_cli.py`, and `old_valid_seed_argument.json`.

### Important original-CLI observation

The old executable **does not reject `--seed 0` when all required file arguments
are supplied**. It emits a warning that `--seed` is undefined and treated as a
positional argument, then exits 0 and writes a prediction. Therefore a failed
exit-code assertion is not an appropriate proof that the old seed feature is
absent. The absence is established by config/help/source and the ignored-option
warning; controlled original-code RNG comparisons establish behavior.

An earlier discovery command supplied `--seed 0` without required inputs and
exited 1 for the missing training input. It is preserved in
`old_seed_argument.log`, and is explicitly superseded by the all-required-input
probe in `old_valid_seed_argument.log`; it must not be cited as seed rejection.

### Header-generation note

The required `viash config inject` command was run successfully. It generated
debug examples and a large unused metadata block. A subsequent attempt to
suppress the seed example through a null config override failed with `None.get`.
Following the parent's focused-diff review, the debug block was normalized back
to the small existing style, retaining the new parameter as `None` and required
solution placeholder. Actual CLI defaults are generated from config and were
checked independently, as above. No execution claim depends on debug examples.

## Ranked deferred leads

### 2. Missing training labels become a literal classifier class

The processor checks batch existence but does not validate every label value.
Logistic Regression, KNN, Naive Bayes, and MLP pass
`input_train.obs["label"].astype(str)` into their estimators. A controlled pandas
2.2.3 expression confirmed that a categorical series `['A', None, 'B']` becomes
`['A', 'nan', 'B']` under that conversion. Missing training values can therefore
be converted to a named class instead of rejected. This is distinct from PR #42,
which handles missing labels in the solution/prediction scorers.

This is a source-supported lead with the conversion step reproduced, **not a
completed classifier/pipeline finding**. No model was fitted for this lead in
this continuation. A later focused investigation should establish the supported
processor path, determine whether missing labels can reach training without
upstream rejection, and prefer explicit rejection over silent dropping or
inventing a label. Do not include this change in the seed extension.

### 3. MLP lacks an exposed random state

The MLP component constructs `MLPClassifier(max_iter=..., hidden_layer_sizes=...)`
without `random_state` and exposes no seed option. This is another possible
reproducibility extension, not an existing guarantee violation. It is lower
priority than the control because it changes the stochastic method API and
requires a meaningful training/execution study. No MLP probe was run here.

### Disposition: majority ties and zero support

`majority_vote` chooses `value_counts().index[0]`. Ties can depend on the input's
category order; no representation-invariant tie rule is currently specified,
so this alone does not establish a bug. Zero-support categorical levels could
be problematic for empty/all-missing training inputs, but the new processor
split checks already reject empty training partitions in the supported split
path. This remains lower priority and was not promoted to a contribution.

## Primary references

- [Random control source](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/control_methods/random_labels/script.py)
- [Random control config](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/control_methods/random_labels/config.vsh.yaml)
- [Control API](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/api/comp_control_method.yaml)
- [Result schema identifying controls used for scaling](https://github.com/openproblems-bio/common_resources/blob/d2678f23bc1ac2ec0a87574b6622bbbc00828e6f/schemas/results_v4/method_info.json)
- [Open Problems safeguards](https://openproblems.bio/documentation/advanced_topics/safeguards/)
- [NumPy 2.2 legacy random generation and scalar-seed bounds](https://numpy.org/doc/2.2/reference/random/legacy.html)
- [NumPy random.choice](https://numpy.org/doc/stable/reference/random/generated/numpy.random.choice.html)
- [Batch-integration shared control utilities](https://github.com/openproblems-bio/task_batch_integration/blob/b3da9d64e97045127b1abcc4e9b319af71da9069/src/control_methods/utils.py)
- [Dimensionality-reduction random-feature control](https://github.com/openproblems-bio/task_dimensionality_reduction/blob/360499d0a6a959b492dfbf3e7ebb9df7ea02078e/src/control_methods/random_features/script.py)

## Next action

The parent should run the complete native component suite and locked
official-resource campaign, independently review both the patch and analytical
comparison, then package the audit and selected discovery evidence in the
Git-backed LIFE-20002 bundle. The implementation agent has no running process.
