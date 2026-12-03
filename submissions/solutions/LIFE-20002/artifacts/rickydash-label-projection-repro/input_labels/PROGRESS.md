# Completed source-label audit: publication checkpoint

Observed 3 December 2026, Asia/Singapore. Both native campaigns and independent
reviews are complete. No local experiment or reviewer process is running.

## Contribution and exact source identities

- Focused task draft: https://github.com/openproblems-bio/task_label_projection/pull/46
- Task commit: `9ba527d2b6e3259ab6ce6c92a3472a13e403301c`, tree
  `2228ea769c517b84d18be376f669cdbbb3b9109d`.
- Task fork branch: `RickyDash/task_label_projection:codex/label-projection-continuation-20261203-0317`.
  Origin is the existing fork; upstream is openproblems-bio/task_label_projection.
- Task base: `f37b6048a071ee81280b05e4b5c582903fa6287b`; common:
  `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`; core:
  `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`.
- Protocol published before native confirmation:
  `1d8bf5bed22d008d89546780f3d2c63a53eec5fc`.
- Catalog fork project branch: `codex/life20002-continuation-20261203-0317`;
  based on prior evidence head `1b95361c0c77eea39da4ef0e359a8b2fcc73827a`.
  Origin is RickyDash/unsolved-science; upstream is Okidoki9903/unsolved-science.
- Existing catalog draft #3416 remains the contribution destination, through
  delivery branch `codex/life20002-split-repro-20261201-04ec67`. The commit
  containing this checkpoint supplies its new evidence. The final observed
  delivery SHA/hosted checks are recorded in the PR body to avoid self-referential
  manifest/CI updates. Use `git rev-parse HEAD` after checkout for exact identity.
- Fork main was safely fast-forwarded from `54eb6fadbcfe91be45dd7965fd867428c14969ba`
  to `3dbcdc2580870e69be4f083d5b49016c950d0019` after finding zero fork-only and
  ten upstream-only commits. No force update or unrelated branch change occurred.

## Hypothesis disposition and evidence

Confirmed through native component entrypoints: original processing preserves
five synthetic null training labels; KNN emits literal `nan` while controls
omit nulls from frequencies. The repair rejects absent/missing selected source
annotations before split creation/writes and preserves valid/custom annotations.

Each of two fresh-source/download campaigns completed 38 component commands
and 11 setup commands. Four component failures per campaign were intentional;
all exits matched expectations. The eight-case registered regression passes on
the candidate and fails for original missing-label acceptance after a valid
baseline. Existing processor, LR and KNN tests pass.

The official source has zero missing labels. All 600 cells, the 344/256 split,
A29 query batch, rare/unseen query labels and supplied numeric fields are
preserved. Original/candidate valid splits, baseline predictions and raw metric
files are byte-identical. Invalid official-source copies are not fitted/scored.
The independent verifier recomputed all 16 raw metric values per campaign and
compared 110 stable artifacts; both checks pass. Two runs reuse one pinned
31-package environment, not independent biological/environmental replication.

Primary evidence: `results/`; repeated campaign: `fresh_results/`; independent
receipt: `evidence/independent_verification.json`; review: `evidence/REVIEW.md`.
Full commands, exit codes, durations, child RSS and logs are retained. Synthetic
raw H5ADs are included; official expression-bearing files remain downloadable
outside Git. Exact reproduction commands are in README.md.

Review corrected one overbroad derived-report key. `evidence/report_correction/`
preserves the executed runner and original reports plus the exact one-key change
and hashes. Final runner bytes were not used for the completed native campaigns;
no raw H5ADs, logs, predictions or scores were modified by this reporting fix.

## Technical state and limits

- Native Viash 0.9.7 executable components completed. Docker/Nextflow did not run.
- Both reproduction manifests passed static checks. The complete submission passed
  the current upstream CLI in an isolated validation checkout, retaining the
  explicit requirement for human spec_audit review. An initial cross-checkout
  absolute-path invocation failed the location rule; the correct relative-path
  invocation passed without changing the schema or checker.
- Task hosted Test run `47029738609` is `action_required`, with zero jobs started;
  it is not running in the background and requires upstream workflow approval.
- The catalog dispatcher still routes LIFE to math_lean. The earlier failure is
  preserved in the parent evidence; no grader, acceptance criterion, permissions,
  contribution type or milestone was changed to bypass it. Check latest PR-head
  statuses instead of reusing an old head's successful checks.
- Current CLI help/brief executed successfully. Claims commands hit a recorded
  50-second timeout; public connector lease/PR checks supplied live observations.
  Documented prior-art flags were unsupported; the actual positional-file CLI
  ran offline/online after reading help. Rate-limit errors are disclosed.
- GitHub connector publication works. Native git push lacks CLI credentials;
  normal expected-SHA-guarded connector ref updates were used.
- No scientific solution, improved score, broader generalization or human peer
  review is claimed. Global ID ambiguity and blank-string policy remain separate.

## Resume without repeating completed work

First read the current PRs and inspect commits/CI before making a mutation.
Both repositories use existing forks and dedicated branches. Preserve the
parallel label-encoding, PCA, donor, plate-layout and unrelated project branches.

```bash
git clone --branch codex/life20002-continuation-20261203-0317 https://github.com/RickyDash/unsolved-science.git life20002-label-audit
cd life20002-label-audit
git remote add upstream https://github.com/Okidoki9903/unsolved-science.git
git rev-parse HEAD
cd submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/input_labels
```

Use README.md to reproduce in new directories. To review existing saved runs,
run `verify_campaign.py --work-dir RUN1 --compare RUN2 --output review.json` in
the pinned environment. Do not restart completed experiments just to recover
results. The next substantive step is maintainer review of task #46 and the
catalog's manual-review/routing disposition. No work is promised after this
session stops unless an actual new job is started and recorded.
