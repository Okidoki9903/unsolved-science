# Independent pre-execution review: optional random-control seed

Separate AI review, 2 December 2026; not human peer review.

## Reviewed scope

The declared protocol is pinned at catalog commit
`7b8570f6d8559305063bd9e9148d4f9b60b034c6`. The candidate task checkout is
`task_random_control`, based on `f37b6048a071ee81280b05e4b5c582903fa6287b`.
This reviewer has read the source, synthetic regression and protocol but has
not generated or scored new official-resource random draws.

The candidate exposes an optional uint32-range seed using a Viash `long`
argument. Omission preserves the original global `numpy.random.choice` path.
An explicit seed constructs a local `RandomState`, leaving ambient RNG state
alone. Training-label frequency computation, sampling with replacement,
observation order and prediction provenance are unchanged. This is an opt-in
reproducibility extension, not a repair of stochasticity itself.

The registered regression uses a fixed nonuniform training distribution, an
unused categorical level with zero weight, and unrelated solution labels.
Controlled ambient states check omission and explicit seeds 0/123, including
global RNG state after execution. It checks actual input reads and rejects use
of the solution by the negative control. Independent native invocations cover
zero, nonzero, maximum uint32, omission, and both invalid boundaries. Synthetic
tests are appropriately kept separate from biological claims.

## Material protocol correction identified before official execution

The original protocol's step 8 anticipated that an old native executable would
reject an undeclared `--seed`. The implementation agent reported that, with all
required inputs present, Viash instead warns about the unknown argument,
continues, and writes an unseeded prediction. A previous probe missing required
inputs therefore did not establish rejection of the unknown option.

The parent is preserving the original protocol and publishing an immutable
amendment before the official campaign. The final review must inspect that
amendment and controlled old-CLI probes. An ignored option must not be called a
honored seed or a reliably rejected option. This contribution does not change
Viash's general unknown-argument parser.

If the campaign retains an ordinary unseeded old-CLI output, exclude it from the
seeded byte-equality set and the 32-seed summary. If an ambient-state bootstrap
makes a diagnostic reproducible, attribute equality to that control, not to the
ignored CLI argument.

## Conditional accuracy calculation

Let training count for label l be t_l, total training count m, fixed query
support q_l, and query size n. The unchanged control samples each prediction
with replacement using p_l = t_l / m. For fixed query labels the correctness
indicators have success probabilities p_l, so:

```
E[accuracy]   = sum_l(q_l * t_l) / (m * n)
Var[accuracy] = sum_l(q_l * t_l * (m - t_l)) / (m*m*n*n)
```

These are exact rational quantities. A query-only label has t_l = 0 and
contributes zero. The calculation conditions on observed training frequencies
and query labels; it does not estimate population uncertainty in either.

The 32 locked pseudorandom seeds supply algorithmic Monte Carlo realizations on
one fixed split. The fresh-environment-tree repeat uses the same 32 seeds and
must not be counted as 32 additional draws. Sample SD uses denominator 31;
all seeds remain in the summaries regardless of outcome. No biological
confidence interval or favorable significance cutoff is justified.

## Scaling source and interpretation

The reviewed source snapshots are Open Problems reporting commit
`b8223c2edcc67106f44b43e7e3fb68fcc1d5873b`,
`src/reporting/generate_qc/script.R` and
`src/reporting/render_report/report-template.qmd`.
Both derive a per-dataset/per-metric range from control methods and compute
`(raw - control_min)/(control_max - control_min)` before direction handling.
All four metrics here are higher-is-better, so no direction reversal is needed.

For each seed, the declared reconstruction correctly uses one random realization
and the unchanged majority/true-label controls. Pooling all 32 random realizations
would change the control range and is outside this protocol. Bound ownership
must retain ties, if any. The altered positive control belongs only to the
information-flow test and must not enter scaling.

The R template later replaces missing scaled values with zero. The declared
audit instead records a degenerate range as undefined, which is a defensible
explicit algebraic convention. It must remain described as a reconstruction of
the control-range formula, not full execution/reproduction of R rendering.

A shared positive affine transform cannot reverse the ordering of two methods
on one metric. If a fixed control determines the lower bound throughout the
seed sweep, the report should say that random variation did not alter scaling
for that metric. Both precautions are already in the declared protocol.

## Planned independent verifier

The standalone verifier will inspect source and input hashes, reconstruct the
fixed split, confirm model-facing query label absence, and check all raw
predictions and scores. It will derive accuracy/F1 directly from integer
confusion counts, using the unchanged observed-label union. It will reconstruct
training probabilities, exact analytic accuracy moments, all per-seed summaries,
and the three-control scaling separately for each seed/metric. The solution
rotation test, seeded repeats, controlled original references, and command
statuses will be checked independently. No task-runner or sklearn-metrics import
will be used.

Execution review awaits the parent's completed campaign paths. No official
random-control score results are asserted in this pre-execution note.
