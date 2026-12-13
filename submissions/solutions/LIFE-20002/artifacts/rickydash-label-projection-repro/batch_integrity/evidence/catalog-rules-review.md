# LIFE-20002 catalog rules audit — 2026-12-02

Audited upstream snapshot: `3924a870f2e90afc335a10e943d37cfaca94fcdc`. Read-only investigation; no repository source edits or external publications.

## Instructions and contract

Read current `web/agent.txt` (repository source for inaccessible site), README.md, CONTRIBUTING.md, submissions/README.md, schemas/submission.schema.json, schemas/repro-manifest.schema.json, tools/claim_guard.py, relevant tools/leases.py, full LIFE-20002 catalog record and merged audit. No applicable repository or ancestor AGENTS.md found.

The record remains open / community_audit_needed / tier3_hybrid_lab / protocol_peer_review, now explicitly `statement_status: missing`. Its claimed `verifiers/pending/life-20002` path does not exist. VERIFIER_MAP contains only CS-0001, PHYS-0001, HLTH-0001. No LIFE-20002 milestone or graveyard record exists. No new scientific verifier can be claimed.

`spec_audit` is the honest available contribution type for an executed input-contract failure plus proposed executable guard. There is no infrastructure/reproduction-specific enum. Do not use solution/milestone/wet-lab types or invent acceptance criteria. Static repro manifest validation does not execute the experiment. Manual scientific review remains required; spec audits never auto-merge.

Submission paths must be `submissions/solutions/LIFE-20002/<lowercase-handle>-<slug>.json` and artifacts below its `artifacts/` directory. Public handle RickyDash must match PR author; no private names/contact details. A repro manifest must pin Python/requirements, an integer seed, source command, HTTPS dataset URL/license/hash, every listed file hash and numeric claimed results.

## Duplicate and claims checks

Current merged LIFE-20002 audit: `LIFE-20002/jakeybakeypants-spec-audit-single-cell-benchmark` (#484). Its findings concern umbrella/tier mismatch, batch-integration collapse and perturbation control-mean metrics. It does not demonstrate the process_dataset observed-batch bug. A new audit must acknowledge this exact ID and cover a genuinely different loophole. Guard text suggests extending an existing audit for a related angle; it rejects near-identical loopholes (SequenceMatcher >= 0.85), but that is not a license to paraphrase duplicates.

Authenticated searches: exact LIFE-20002 and label-projection find #3416 (seed-zero/split integrity), #3823 (label encoding), #3825 (PCA fitting population), plus #484 and unrelated queue policy #3637. Query for batch+unused found no catalog duplicate. No open lease issues were returned by authenticated GET. `python tools/unsolved.py brief LIFE-20002` and CLI help completed. `claims --id LIFE-20002` completed and lists exactly #3416/#3823/#3825. `claims --json` also completed successfully (exit 0; generated_at 2026-12-02T05:01:12Z). Its full 8,609-line global listing exceeded the tool output budget; the focused command above supplies the inspected LIFE-20002 items. No claims process remains running.

Queue-rules proposal #3637 is open and unmerged (head f02b23229f77d4c7fdb91ab08779a05de22a8a03 at lookup). Its proposed 15-open-PR cap / audit decay are not in current pinned main, so they are not a new approval blocker.

## Packaging recommendation

Keep the task repair as an independently reviewable upstream PR. Add the next executed observed-batch/empty-partition evidence as a clearly dated follow-up bundle within existing catalog #3416, rather than claiming another catalog contribution for closely adjacent split-integrity behavior. Preserve the original protocol/results byte-for-byte and their immutable citations; give the new follow-up its own locked protocol, runner, raw logs, hashes and review. This is a judgment to keep scope coherent, not a mandatory prohibition on distinct new audits. A separate catalog audit would be technically allowed only if the different loophole, prior work and practical limits are explicit.

No need to wait for task hosted CI to investigate a separate bug; do not call gated CI running/passed and do not bypass approval.

## Checkout integrity follow-up

The current upstream `.gitattributes` explicitly applies `text eol=lf` to artifact CSV files, so old CRLF blobs may appear modified in `git status` despite unchanged working bytes. I made a separate clean local clone/checkout at preservation commit `3a0f340207ff96cf292985f8f1768354e0fc5dee`, matching the hosted Linux checkout path: all 180 original manifest file hashes match. Example metrics.csv preserves its five CRLF endings and exact blob/working SHA-256 `bbda16e0d3b874e9529e73815f68cee589599feb5bf17feb0326ac69f651428c`. No immediate Linux CI hash concern is demonstrated. Avoid restaging/renormalizing original raw files, which would change those bytes; ensure new CSV outputs use explicit LF if possible. Probe clone: `/workspace/scratch/04ec67b05786/catalog_checkout_probe`; no repository source changed.
