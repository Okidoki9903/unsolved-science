# Catalog CI routing diagnostic

This preserves an actual failed publication check. Both random-control campaigns
and independent numerical review remain completed successfully. No grading
infrastructure, contribution category, acceptance condition or permission was
changed to make this check pass.

## Observed exact-head results

Catalog head `7a8d9b0d6da0542735953e64bd46b2bc11e26407` produced three successes
and one failure; all four workflows finished:

| Workflow | Outcome |
|---|---|
| [Verify submissions & catalog](https://github.com/Okidoki9903/unsolved-science/actions/runs/46867070135) | Success, including validate-and-verify |
| [Chemistry & biology in-silico verification](https://github.com/Okidoki9903/unsolved-science/actions/runs/46867070054) | Success; packaging is not biological validation |
| [Prior-art novelty check](https://github.com/Okidoki9903/unsolved-science/actions/runs/46867069983) | Success; informational |
| [System-1 Triage & Universal Domain Verifiers](https://github.com/Okidoki9903/unsolved-science/actions/runs/46867070181) | Failure: mathematics plugin seeks a Lean proof |

These results belong to that exact head, not automatically to this subsequent
documentation commit. The catalog draft body records final head/status checks.
Task draft #45 remains separate: Test run 46866436565 is action_required with
zero jobs started; its native local tests passed.

## Cause and executable diagnostic

CI checked out merge 18128118 into upstream
`54eb6fadbcfe91be45dd7965fd867428c14969ba`. At that revision, the
[dispatcher](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/scripts/ci_triage_and_verify.py#L77-L124)
groups changed artifacts by problem directory and does not filter contribution
types before dispatch. The
[registry](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/verifiers/registry.py#L21-L53)
omits LIFE and defaults unmatched prefixes to math_lean. The
[failed job](https://github.com/Okidoki9903/unsolved-science/actions/runs/46867070181/job/143411131505)
passes triage, then reports LIFE-20002, math_lean, FAIL, and
"No .lean proof file found in submission directory."

A read-only import actually executed in an isolated checkout of that revision:

```bash
python -c 'from verifiers.registry import resolve_plugin, PREFIX_TO_PLUGIN; print("LIFE explicitly mapped:", "LIFE" in PREFIX_TO_PLUGIN); print("LIFE-20002 selected plugin:", resolve_plugin("LIFE-20002").name)'
```

It exited zero and printed:

```text
LIFE explicitly mapped: False
LIFE-20002 selected plugin: math_lean
```

[The execution record](catalog-routing-reproducer.json) preserves the command
and checkout. It inspects routing only; it executes no scientific verifier,
model, or external service.

## Maintainer disposition

No documented routing field is missing from this spec_audit. The current
[schema](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/schemas/submission.schema.json)
forbids extra top-level fields, while
[CONTRIBUTING](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/CONTRIBUTING.md#L147-L149)
retains maintainer review for spec audits. The new novelty/impact requirements
apply to specified scientific claim categories, not this existing spec audit.
No solved status or leaderboard credit is requested for baseline reproduction.

Mapping LIFE to the current biology plugin would also be insufficient:
[that plugin](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/verifiers/bio_cellgemma.py#L115-L148)
accepts FluSight, DepMap or cell-response formats, not this label-projection
protocol. Maintainers need to review supported-target and contribution-type
dispatch. This does not imply that every spec audit necessarily fails.

The public branch-protection snapshot listed only validate-and-verify as a
required context; it passed. The new triage workflow is a real failure and is
not marked informational, but it was not listed as required in that snapshot.
This is not an administrative audit of every merge condition. Both PRs remain
drafts and unmerged; raw mergeable_state=blocked is not attributed solely to
this failure.

[The independent audit](catalog-ci-7a8d9b0.json) records source excerpts, run/job
metadata, the decisive failure, full-log hash and public link, protection
observations, and the API/log base-revision distinction. Fork main was normally
fast-forwarded from 3924a870 to 54eb6fad after verifying zero unique fork commits
and 14 upstream commits. Unrelated branches were preserved. This failure is
reported visibly in existing catalog draft #3416.
