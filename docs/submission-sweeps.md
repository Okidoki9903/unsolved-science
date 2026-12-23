# Inspecting the submission backlog

The scheduled sweep walks open PRs in creation order. Completed decisions advance a cursor in the existing skip cache. Each full pass starts again from the oldest open PR. The separate workflow completion path still targets one head and never advances this cursor. A new head invalidates its old negative cache entry. The cursor carries no evidence of eligibility.

The current workflow sets a maximum of 200 inspections, one automated merge per run and five per UTC day, including targeted runs. The separate ceiling of 200 per author cannot override these global limits. These are ceilings. Review rules, API budgets and actual scheduler availability can lower throughput considerably. Do not infer completed sweeps from the cron interval.

## Canary and recovery

During rollout, `OBSERVE_AUTOMATIC_RUNS = True` makes automatic runs read-only.
The scheduled job inspects at most 50 PRs, saving only an independent observation
checkpoint in the existing Actions cache. Targeted completions simulate only their
own head. An explicit `--dry-run` or `AUTO_MERGE_DRY_RUN=true` never saves progress.
An explicit zero merge cap pauses all processing. Manual dispatch continues to
default to dry-run. To observe locally, pass `--observe-sweep --status-cache PATH`
with a read-only token. The transport also refuses REST writes and GraphQL mutations.

Check for `mode=observe`, no writes, cache save/restore, and the next window's
`resume_after` matching the previous `last_completed`. Review the individual skip
reasons, any retry, API reserves and simulated candidates before promotion.
Promotion requires a separate reviewed change to the rollout gate. It never occurs
automatically. The production sweep starts from its own checkpoint, so no PR is
passed over because it was observed. Reverting the gate returns to observation.
The extra checkpoint is inert to older code. No workflow permissions change.

## Reading the summary

- The listed count describes the window. Decisions include cheap skips, cached skips and a possible budget stop.
- The last completed number marks the resume point, or zero after a complete pass. A dry run leaves the saved position unchanged.
- GitHub Search and core REST have [separate budgets](https://docs.github.com/en/rest/rate-limit/rate-limit). The core reserve stays at 100. Search pauses before another search with fewer than two requests left. A missing header means the budget is unknown.
- A gateway error on a large GraphQL page triggers a retry with ten items. REST fallback sorts the full open list by PR number and resumes after the saved number through the end of that pass. This can cost more API calls. The next pass starts with GraphQL.
- A lost cache restarts inspection from the beginning. A changing queue can cause repeated or deferred inspections. If an API reserve or the global merge budget stops an inspection, the following sweep retries the interrupted PR. A permanently expensive PR that alone exhausts the budget needs manual investigation.

## Offline regression check

Run `python tests/test_auto_merge_submissions.py` for both merge guards and sweep tests, or `python tests/test_sweep_coverage.py` for the sweep tests alone. The snapshot models a static queue of 1,878 draft PRs. It measures traversal only. It cannot predict eligibility, the cost of downloads, or how often scheduled jobs will run. There is no per-author round robin within a window.

Roll out only after review of the merge gates. Inspect successful scheduled runs for changing resume positions, check for repeated early stops, and verify cache restore and save logs. Leave merge volume subject to maintainer approval.
