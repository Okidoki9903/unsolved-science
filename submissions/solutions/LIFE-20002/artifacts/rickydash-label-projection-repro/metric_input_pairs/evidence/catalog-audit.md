# LIFE-20002 metric-pair validity: catalog and duplicate-work audit

Audit refreshed on 2026-12-02 at approximately 14:14–14:17 Asia/Singapore
(06:14–06:17 UTC). Prepared by a separate AI subagent for the current
continuation. This note records read-only repository/API inspection; it does
not establish execution results for the proposed metric-pair repair.

## Proposed bounded contribution

Investigate whether the label-projection accuracy and F1 components reject an
invalid solution/prediction pair before scoring: zero observations, duplicate
cell identities, or incompatible declared dataset/normalization metadata.
Document the exact input contract before deciding which metadata comparisons
are mandatory. The existing ordinary row-order guard is acknowledged rather
than claimed as new. Each proposed failure must be demonstrated through the
supported component path, with valid-input compatibility and independent
verification, before publication.

This is a benchmark correctness contribution. It does not establish better
classifier accuracy, biological generalization, new-study label transfer, or
a solution of LIFE-20002. Synthetic/corrupted pairs establish rejection behavior;
unchanged official predictions can establish valid-pair compatibility.

## Current source and contribution rules

- Catalog upstream `Okidoki9903/unsolved-science` main:
  `3924a870f2e90afc335a10e943d37cfaca94fcdc`.
- Task upstream `openproblems-bio/task_label_projection` main:
  `f37b6048a071ee81280b05e4b5c582903fa6287b`.
- Both main revisions are unchanged since the preceding instructions audit.
  There are no new applicable rule/schema changes in this refresh.
- Previously read in the catalog: `web/agent.txt` (repository source for the
  inaccessible website), `README.md`, `CONTRIBUTING.md`, `submissions/README.md`,
  submission/reproduction schemas, `tools/claim_guard.py`, relevant claims
  implementation, the complete LIFE-20002 record, and its merged audit. No
  applicable repository or ancestor `AGENTS.md` was found.
- LIFE-20002 remains open, `community_audit_needed`, `tier3_hybrid_lab`,
  `protocol_peer_review`, and `statement_status: missing`. The advertised
  `verifiers/pending/life-20002` path does not exist. No registered scientific
  verifier, milestone, or graveyard entry exists for this problem.
- `spec_audit` remains the applicable available category for an executed
  contract failure and executable correction. The schema has no dedicated
  infrastructure/reproduction category. No new solution or milestone claim is
  warranted by this work.
- Artifacts belong below
  `submissions/solutions/LIFE-20002/artifacts/`; the public contributor handle
  is `RickyDash` and must match the PR author. Reproduction manifests bind
  pinned dependencies, input provenance/license/checksum, commands, seeds,
  artifact hashes, and numerical claimed results. Their checks are static and
  do not execute or scientifically validate the experiment.
- Spec audits require maintainer review and never auto-merge. Preserve draft
  status and the user's prohibition on merging, auto-merge, force pushes,
  unrelated edits, permission changes, and paid compute.
- Queue-policy proposal [#3637](https://github.com/Okidoki9903/unsolved-science/pull/3637)
  remains open and unmerged. Its proposed caps/point-decay rules are not part
  of this main snapshot and introduce no current approval blocker.

Rule sources:
[contribution guide](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/CONTRIBUTING.md),
[submission rules](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/submissions/README.md),
[claim guard](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/tools/claim_guard.py).

## Related contributions and observed feedback

All six drafts below were open and unmerged at the refresh. For every one,
issue comments, formal reviews, and inline review comments were empty.

| Contribution | Exact head | Scope/status |
|---|---|---|
| [Catalog #3416](https://github.com/Okidoki9903/unsolved-science/pull/3416) | `90524461a9d3ad338fc4976a1097e33c531f8824` | Seed-zero and observed-batch split validity; both exact-head catalog checks passed |
| [Task #41](https://github.com/openproblems-bio/task_label_projection/pull/41) | `6b2691d6a8c79134ab4a122e9701de012c49e789` | Seed-zero repair |
| [Task #43](https://github.com/openproblems-bio/task_label_projection/pull/43) | `229ab9a6776a88162cc7a96ea3fdc6f68ab1a13a` | Observed batches, empty partitions, invalid holdout sizes; hosted Test remains `action_required` |
| [Task #42](https://github.com/openproblems-bio/task_label_projection/pull/42) | `e9c4d353b8d625bf6404a772ebfb0c39cbb5e093` | Other continuation's categorical/plain-string scoring and missing-label rejection; includes existing row-order rejection coverage |
| [Catalog #3823](https://github.com/Okidoki9903/unsolved-science/pull/3823) | `eff6be37f7fdc50d54a80760e1c11a16e96b1c8c` | Other continuation's label-encoding evidence |
| [Catalog #3825](https://github.com/Okidoki9903/unsolved-science/pull/3825) | `a16d154ccf9cbb1217dfac0600109b8cc2f836f1` | Active other continuation: PCA fit scope, completed macro-F1 sensitivity, newly registered numeric PCA provenance |

The one merged LIFE-20002 audit remains
`LIFE-20002/jakeybakeypants-spec-audit-single-cell-benchmark`
([#484](https://github.com/Okidoki9903/unsolved-science/pull/484)). It addresses
umbrella/tier ambiguity and integration/perturbation metric examples; preserve
its existing acknowledgement. Catalog rules require genuinely different
findings rather than rephrasing an existing audit.

Exact-ID and broader label-projection searches found no additional catalog
contribution covering metric-pair identity/emptiness. The complete task PR
listing still has #43 as its newest PR; no separate pair-validity repair was
identified. This is an absence in the inspected snapshot, not a proof against
future/concurrent work. Existing scaled/balanced logistic-regression variants
[#32](https://github.com/openproblems-bio/task_label_projection/pull/32) remain
open and should not be duplicated. Task issues #1, #19/#27, and #35 retain
their existing new-dataset-transfer, ontology-label, and missing-method scopes.

## Concurrent work excluded from this continuation

Do not modify the other continuation's task #42 or catalog #3823/#3825 branches.
Its fixed-class macro-F1 study is now completed, not merely planned. The new
numeric-provenance protocol at `a16d154ccf9cbb1217dfac0600109b8cc2f836f1`
registers reconstruction of supplied PCA coordinates from normalized
expression/loadings, checks of HVG masks and variance metadata, independent
eigenspace verification, and comparison of supplied 1,000-HVG and
1,500-feature embeddings. Avoid both macro-F1 sensitivity and this PCA
numeric-provenance scope.

Metric-pair validity should remain independent of encoding support. Preserve
#42's distinct work and missing-label rejection; use composition checks if
both patches affect the same scorer lines. Do not represent existing
row-order checks or categorical/string compatibility as new findings.

## Claims commands and access boundary

The prior instructions audit successfully ran `brief LIFE-20002`,
`claims --id LIFE-20002`, and `claims --json` (the latter generated at
2026-12-02T05:01:12Z). For this refresh, both commands below were attempted
again and stopped with exit **1**:

```bash
python tools/unsolved.py claims --id LIFE-20002
python tools/unsolved.py claims --json
```

The exact blocker was an HTTP **403 unauthenticated GitHub API rate limit**
on the lease-issue listing. This was a CLI transport failure, not loss of the
authenticated GitHub connection. The authenticated connector independently
succeeded and returned zero open lease issues and the three active catalog
drafts #3416, #3823, and #3825 for LIFE-20002. No lease was created and no access
control or credential setting was changed. No audit process remains running.

## Packaging recommendation

Extend existing catalog **#3416** with a separately dated metric-pair-validity
section/bundle, while keeping the task repair independently reviewable. This
keeps the continuing pipeline-correctness audit in one catalog contribution
and avoids creating another closely adjacent scoring audit beside #3823.
Preserve previous protocols and raw outputs byte-for-byte, register the new
comparison before inspecting results, and distinguish the current hypothesis
from later demonstrated behavior.

This is an editorial recommendation, not a new mandatory rule. A separate
catalog spec audit would be allowed only for a genuinely distinct loophole
with explicit prior-work acknowledgement. Given the user's continuing
project and the existing broad reproduction audit, another catalog submission
is unnecessary here. Explain the expanded #3416 scope in its README and PR
body rather than claiming another scientific solution.

Exact-head CI observed for #3416:
[chemistry/biology run 46821609922](https://github.com/Okidoki9903/unsolved-science/actions/runs/46821609922)
and [catalog run 46821609924](https://github.com/Okidoki9903/unsolved-science/actions/runs/46821609924)
both succeeded. Task #43's
[Test run 46820201063](https://github.com/openproblems-bio/task_label_projection/actions/runs/46820201063)
remains `action_required`; do not call it running or passed. Every subsequent
commit must be evaluated on its own checks.
