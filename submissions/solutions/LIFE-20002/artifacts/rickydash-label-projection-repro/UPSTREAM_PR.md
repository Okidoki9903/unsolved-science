# Upstream task draft

URL: https://github.com/openproblems-bio/task_label_projection/pull/41
Published commit: `6b2691d6a8c79134ab4a122e9701de012c49e789`
Status: open, draft, unmerged. The earlier access blocker is resolved.

## Describe your changes

The data processor exposes an optional integer `--seed`, but its truthiness check
skips `random.seed(0)`. Thus a valid explicit zero does not reproduce the intended
held-out batches. Viash 0.9.7 correctly supplies `0`; the defect is in the guard.

Use `is not None` so every explicit integer is honored while preserving omitted
and nonzero-seed behavior. Clarify the argument help and register a regression
that executes the full processor with controlled ambient RNG states, then invokes
the generated CLI in separate processes. No splitting algorithm or default seed
is changed.

### Verification

- On original production code, the new regression fails deterministically for
  seed `0` and ambient seed `1`. Nonzero `123` and omitted `None` cases pass.
- On repaired code, both component test scripts pass: the existing real-resource
  test plus the new regression (six controlled cases, five independent CLI runs).
- Official 600-cell test resource: repeated zero/nonzero splits agree; the
  original and repaired nonzero splits have identical ordered memberships.
- Unchanged Logistic Regression/KNN and official accuracy/F1 components run on
  both predeclared splits. This is execution evidence, not an accuracy gain.

Executed with Viash 0.9.7, executable runner, explicit native-engine override
`-c '.engines := []' --runner executable`, and pinned Python dependencies.
Docker and Nextflow were unavailable locally. At publication, the [upstream Test workflow](https://github.com/openproblems-bio/task_label_projection/actions/runs/46636725303) requires approval from a maintainer and has started no jobs; hosted/container CI remains pending.
Full raw reproduction evidence is preserved in [the LIFE-20002 contribution](https://github.com/Okidoki9903/unsolved-science/pull/3416), including [command logs](https://github.com/RickyDash/unsolved-science/blob/e578a8efa7be9b9503c8ddcddf2b23d59523ac33/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/results/commands.json) and the [before/after regression evidence](https://github.com/RickyDash/unsolved-science/blob/e578a8efa7be9b9503c8ddcddf2b23d59523ac33/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/evidence/processor-test-evidence.json).

The published patch is byte-identical to that executed and reviewed version. Restoration checks verified all consumed-source hashes, the regression hash, Python AST parsing, and `git diff --check`; runtime tests were not rerun in the restored environment. Prepared by RickyDash with GPT-6 Astra Pro assistance; the separate AI review is not external human peer review.

## Checklist before requesting a review

- [x] Self-review and separate agent source/evidence review performed.
- [x] Bug fix.
- [x] Change documented in `CHANGELOG.md`.
- [x] Targeted native component tests succeeded.
- [ ] Hosted/container CI succeeded. Not yet run.

This should remain a draft for maintainer review. No merge or auto-merge is requested.
