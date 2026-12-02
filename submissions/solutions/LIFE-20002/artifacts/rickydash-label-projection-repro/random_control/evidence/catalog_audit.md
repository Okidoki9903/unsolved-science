# LIFE-20002 continuation audit — 2026-12-02

Read-only refresh at approximately 08:26–08:30 UTC (16:26–16:30
Asia/Singapore). No existing branch, contribution, GitHub setting or PR was
modified. Results below distinguish live repository state from unexecuted
source-based leads.

## Rules and catalog state

- Catalog main remains `3924a870f2e90afc335a10e943d37cfaca94fcdc`; task main
  remains `f37b6048a071ee81280b05e4b5c582903fa6287b`. The current instruction,
  schema and verifier sources are unchanged from the preceding audits.
- LIFE-20002 still has no registered scientific verifier, executable pending
  verifier path, milestone, or graveyard entry. The brief remains an open
  `community_audit_needed` / `tier3_hybrid_lab` / `protocol_peer_review` entry
  with `statement_status: missing`.
- Keep a demonstrated pipeline-contract correction within the existing
  `spec_audit` contribution, with evidence under the prescribed LIFE-20002
  artifacts path. Static manifest/schema checks do not execute the scientific
  experiment. Maintainer scientific review remains necessary.
- The merged audit `LIFE-20002/jakeybakeypants-spec-audit-single-cell-benchmark`
  (#484) remains acknowledged. The current rules require a different finding
  or an extension of existing work, not a paraphrased duplicate.

Sources: [contribution guide](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/CONTRIBUTING.md),
[submission rules](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/submissions/README.md),
[agent instructions](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/web/agent.txt).

## Feedback and exact heads

No issue comments, formal reviews or inline review comments were present on
catalog #3416/#3823/#3825 or task #41/#42/#43/#44. All seven remain open drafts
and unmerged. Thus no new reviewer request currently requires a change.

| PR | Exact head | Scope |
|---|---|---|
| [Catalog #3416](https://github.com/Okidoki9903/unsolved-science/pull/3416) | `6468f74f4c4bd9a70b4f946a323b0f185305a30f` | Reproducible splits and valid metric pairs |
| [Task #41](https://github.com/openproblems-bio/task_label_projection/pull/41) | `6b2691d6a8c79134ab4a122e9701de012c49e789` | Seed zero |
| [Task #43](https://github.com/openproblems-bio/task_label_projection/pull/43) | `229ab9a6776a88162cc7a96ea3fdc6f68ab1a13a` | Observed batches and nonempty partitions |
| [Task #44](https://github.com/openproblems-bio/task_label_projection/pull/44) | `fca2c2599c3754a64e7362594e2ad881e6ada024` | Nonempty, unambiguous, provenance-compatible scorer pairs |
| [Task #42](https://github.com/openproblems-bio/task_label_projection/pull/42) | `e9c4d353b8d625bf6404a772ebfb0c39cbb5e093` | Other continuation's label encoding/missing-label repair |
| [Catalog #3823](https://github.com/Okidoki9903/unsolved-science/pull/3823) | `eff6be37f7fdc50d54a80760e1c11a16e96b1c8c` | Other continuation's encoding evidence |
| [Catalog #3825](https://github.com/Okidoki9903/unsolved-science/pull/3825) | `11467e785285b64b485cb656484eebc86408429f` | Active PCA robustness program |

On #3416's exact current head, both hosted checks passed:
[46829440095](https://github.com/Okidoki9903/unsolved-science/actions/runs/46829440095)
and [46829440047](https://github.com/Okidoki9903/unsolved-science/actions/runs/46829440047).
Task #44's [Test run 46828027083](https://github.com/openproblems-bio/task_label_projection/actions/runs/46828027083)
remains `action_required`; approval/container execution is still external.

## New concurrent work: preserve and avoid duplicating

The PCA branch advanced beyond the supplied `f4c7bcf` snapshot. Commit
`880636b536a49a32e4d881e9a7f2fbf6c4bc7284` registers, and `11467e7` reports,
component-count sensitivity at 10/20/30/40/50 PCs. The branch reports 48,000
predictions across both resources, feature panels, fitting populations and
classifiers. Its earlier macro-F1, numeric provenance and feature-panel work
also remain present. This audit inspected the published scope, not an
independent rerun. Avoid PCA dimension/panel/provenance/fitting-scope studies.

Two additional branches were inspected by exact commit without modification:

- `research/life-20002-plate-layout-identifiability` at
  `cd87f5a8fae9c63638fab28f2b6dba0a774101f0`, published as
  [catalog #3904](https://github.com/Okidoki9903/unsolved-science/pull/3904).
  It is open, unmerged and **not draft**, as created by its owning
  continuation. It concerns the CellBench/sc_mixology 384-well RNA-mixture
  design: dose/recipe/position aliasing, exact rank bounds, minimum 10/11-well
  reassignments and dose-response rectangle contrasts. No issue comments or
  formal reviews were present. Preserve its status and avoid that scope.
- `rickydash/life-20002-donor-holdout` at
  `71441de5b5c866a634d0f0056f9b5b1fe7ecaae8`. No PR was found by exact-branch
  searches against either upstream or fork. The committed audit enumerates
  six default batch holdouts in the two 600-cell fixtures, reporting no shared
  annotated donors but one shared source dataset per fold. Its 15 human
  tissue-holdout controls report all 600 query cells sharing an annotated
  donor with their reference. It proposes donor/source overlap reporting;
  it does not train classifiers or measure score effects. Do not recreate
  this donor-isolation audit or publish/change its branch independently.

## Claims and read-only commands

`python tools/unsolved.py brief LIFE-20002` completed successfully. A fresh
`timeout 45s python tools/unsolved.py claims --id LIFE-20002` stopped with
exit **124**, without a CLI verdict or error text. Do not label this attempt
an HTTP403: that was the preceding refresh's failure, not this one's result.
Authenticated API fallback succeeded: zero open lease issues, and catalog
search now finds #3416/#3823/#3825 plus the new #3904. The task PR collection
has #44 as its newest PR. No audit command remains running.

Local command outputs: `continuation-0825-brief.txt`,
`continuation-0825-claims.txt`, and `continuation-0825-claims-error.txt` beside
this note. The claims files are empty because the bounded command produced
no result. No active lease was acquired.

## Selected next contribution: reproducible random-label control

The parent selected an optional seed for the existing `random_labels` control,
paired with a fixed-split analytical chance/control-variance audit. The current
component calls `np.random.choice` from the empirical training-label frequency
distribution and exposes no seed argument. That is a reproducibility-enhancement
lead, not proof that intentional unseeded execution is incorrect. Preserve the
existing no-seed semantics and distribution; make explicit zero and nonzero
seeds reproducible. Query labels must stay out of prediction generation.

Duplicate check: the authenticated task API enumerated **all 40 open/closed
PRs**, with #44 the latest. Searching their titles/bodies for random-control
and seed work found processor PR #41, processor-validity PR #43, and classifier
variants #32, but no random-label-control seed proposal. The explicit
`random_labels` PR search returned none; `random` plus `seed` returned only
processor #41. Current `random_labels` config/script and its Git history were
also inspected. This reports the inspected snapshot, not a guarantee against
future or unpublished work; all 40 patches were not independently reviewed.

The fixed-split chance analysis should separate variability of randomized
predictions from biological uncertainty. For fixed labels and a prespecified
training-derived sampling distribution, analytical moments describe the
control's random draws; cells are not independent biological replicates.
Lock seeds, comparison, and reporting before inspecting new scores, and keep
the official raw metrics alongside any explanatory chance calculation.

Prefer a focused task draft plus a separately documented follow-up in existing
catalog **#3416**. No new catalog submission or claim is needed. Current rules
introduce no additional permission gate: the user's existing authorization
covers local implementation/execution/review and focused draft publication.
Hosted task CI still requires the external maintainer action described above.

## Deferred, unconfirmed leads

- Cross-batch duplicate observation IDs: current processor/main and #43 lack
  input `obs_names.is_unique` validation. Internally unique reference/query
  outputs could still overlap by ID, which scorer #44 would not see because
  it lacks reference input. This is source-based and **not runtime-confirmed**;
  do not call it demonstrated leakage or duplicated biological cells. The
  existing standalone split auditor already checks overlap.
- Missing training labels: deferred source-based investigation, **not confirmed
  by this audit**. Do not conflate this with #42's completed scorer missing-label
  rejection or claim a new validated finding.

Neither deferred lead changes the selected random-control scope.
