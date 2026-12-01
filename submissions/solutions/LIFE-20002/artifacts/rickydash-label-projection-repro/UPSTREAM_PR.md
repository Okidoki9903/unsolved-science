# Prepared upstream draft PR

Destination: `openproblems-bio/task_label_projection`, base `main`.
Title: `fix: honor seed zero when selecting label-projection batches`
Status: prepared patch; an upstream PR has not yet been opened. The available
GitHub connector lacks fork creation, and the browser has no signed-in GitHub
session. `RickyDash/task_label_projection` did not exist at the access check.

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
Docker and Nextflow were unavailable; the standard container CI remains pending.
Full raw reproduction evidence accompanies the LIFE-20002 catalog contribution.

## Checklist before requesting a review

- [x] Self-review and separate agent source/evidence review performed.
- [x] Bug fix.
- [x] Change documented in `CHANGELOG.md`.
- [x] Targeted native component tests succeeded.
- [ ] Hosted/container CI succeeded. Not yet run.

This should remain a draft for maintainer review. No merge or auto-merge is requested.
