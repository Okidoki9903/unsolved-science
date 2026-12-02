## Why this change

`random_labels` draws from the observed training-label frequencies with the
global NumPy RNG and currently exposes no seed. A pipeline's Python split seed
does not seed this stream, so it cannot identify a particular random-control
prediction. Repeating a control draw is useful for debugging, exact benchmark
reproduction and comparison of control-anchored scores.

## Change

- Add optional `--seed` with integer range 0 through 4294967295 and no default.
- With an explicit seed, use an isolated `np.random.RandomState(seed)` for the
  existing weighted `choice` call. Zero is honored and global RNG state is
  unchanged.
- With the option omitted, retain the original incoming-global-RNG behavior.
- Preserve training frequencies, replacement sampling, output schema and cell
  order; register a regression and document the option/changelog.

This is an opt-in reproducibility extension. It does not change the default
stochastic-control semantics or make the whole default workflow deterministic.
Existing workflow control parameter sets can pass the option; that routing was
checked in source, not executed through Nextflow.

## Executed validation

The new regression checks six controlled full-script cases and eight native CLI
cases, including zero/nonzero repeats, maximum seed, omitted-seed compatibility
and rejection of negative/too-large values before output writes. It verifies
the training-label distribution, metadata/cell IDs, actual train/query reads and
global RNG-state compatibility.

Two completed native Viash 0.9.7 campaigns used fresh source/resource downloads
and the same pinned Python environment. The candidate passes all three
registered scripts; unchanged random, majority and true-label controls each
pass both existing scripts. Explicit seeds 0 and 31 repeat byte-for-byte in
independent native processes and match controlled references of the original
full script. Those references are direct Python, not an old native seed option.

On the official 600-cell immune test resource, an unchanged seed-123 batch split
leaves 344 training and 256 query cells. Each campaign evaluates the declared
32 seeds (0–31), two repeated seeds, two unchanged classifiers and two fixed
controls. All 152 raw accuracy/F1 values and 256 reconstructed scaled entries
per campaign pass independent verification. All 137 stable full-run files
match across campaigns; 132 small outputs are retained in the evidence bundle.

The random-control mean accuracy is 0.05749512 (sample SD 0.01382793); the exact
conditional expectation from class counts is 0.06113735. Reconstructing the
pinned reporting formula with one random draw, majority and true labels yields
scaled Logistic Regression accuracy 0.42796610–0.45344130 while raw accuracy
stays 0.47265625. Macro-F1 scaling stays constant because majority sets its
lower bound. This source-based scaling audit does not run R reporting or claim
a public leaderboard change; a common affine scaling preserves metric order.

## Scope and evidence

The protocol and CLI correction were published before new official predictions
or scores. With every required input present, the original native executable
**warns that `--seed` is undefined, then succeeds with an unseeded prediction**.
An initial expectation of rejection was corrected before execution. No
entropy-run inequality test or favorable-score selection is used.

- [Executed evidence, exact commands, pinned dependencies, raw outputs and independent AI review](https://github.com/RickyDash/unsolved-science/tree/codex/life20002-random-control-20261202-0825/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/random_control)
- [Declared protocol](https://github.com/RickyDash/unsolved-science/commit/7b8570f6d8559305063bd9e9148d4f9b60b034c6)
- [Pre-campaign correction](https://github.com/RickyDash/unsolved-science/commit/144af0a49b7a6847b666de3a8d769fb5f8b1ed36)
- [Existing LIFE-20002 catalog draft](https://github.com/Okidoki9903/unsolved-science/pull/3416)

The task diff is four files; evidence stays in the catalog contribution. This
builds on and credits the Open Problems authors and official resource. It does
not establish biological generalization or a new method's superiority. Native
execution is distinct from Docker/Nextflow/hosted CI, which has not been run
for this draft. Independent AI review is not external human review.
