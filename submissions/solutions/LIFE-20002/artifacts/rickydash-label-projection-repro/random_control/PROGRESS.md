# Publication checkpoint: completed science, failed upstream routing check

Observed 2 December 2026. Both scientific campaigns, numerical reviews and
uploads have finished. Task draft #45 is open at 461f0250; hosted Test 46866436565
is action_required with zero jobs. Catalog head 7a8d9b0d completed three successful
workflows and one failed new universal-dispatch workflow. The latter selects
math_lean for LIFE-20002 and asks for a Lean proof; it did not run a compatible
single-cell scientific verifier. The required validate-and-verify context passed.

The CI diagnostic and independent audit are preserved in
[evidence/CATALOG_CI_DIAGNOSTIC.md](evidence/CATALOG_CI_DIAGNOSTIC.md).
Fork main was safely fast-forwarded 3924a870 to current upstream 54eb6fad after
verifying 0 unique fork commits and 14 upstream commits. No grading rules,
contribution type, repository permissions or unrelated branches were changed.

The complete scientific evidence stays immutable at d334e0b719c2098caa285d8bb0b5acafd6359c64.
This documentation follows audited delivery 7a8d9b0d; later exact-head CI results
are recorded in existing catalog draft #3416. Do not infer all-green CI or reuse
an earlier head's status. Both relevant PRs remain draft/unmerged. The next
meaningful action is maintainer review of the task patch and catalog dispatch.

To resume, inspect the current head and checks at
https://github.com/Okidoki9903/unsolved-science/pull/3416 and
https://github.com/openproblems-bio/task_label_projection/pull/45 before changing
anything. README.md contains exact experiment commands; no rerun is needed to
recover the completed result. The following checkpoints remain dated history.

---

# Random-control continuation checkpoint

2026-12-02, Asia/Singapore. Both scientific campaigns and independent verification
have completed successfully. All raw evidence is published and the focused task draft is open. No scientific,
reviewer or upload process remains running. Final catalog description/ref/CI
checks follow this documentation commit. No paid compute or automation was created.

## Exact identities

- Catalog worktree: /workspace/scratch/04ec67b05786/catalog_random_control
- Dedicated branch: codex/life20002-random-control-20261202-0825
- Existing catalog delivery branch: codex/life20002-split-repro-20261201-04ec67
- Preserved delivery head: 6468f74f4c4bd9a70b4f946a323b0f185305a30f
- Upstream and fork main at last check: 3924a870f2e90afc335a10e943d37cfaca94fcdc
- Published protocol: 7b8570f6d8559305063bd9e9148d4f9b60b034c6
- Published pre-campaign amendment: 144af0a49b7a6847b666de3a8d769fb5f8b1ed36
- Local pre-execution runner: 86511aed; completed primary outputs: ef33ab39
- Published complete evidence: d334e0b719c2098caa285d8bb0b5acafd6359c64
- Equivalent reviewed local commit: 5884b9716a0c5a2ee69dfc1c973571b3c8c180af
- Evidence tree: 72e118f1f7c53fd34b52502ec9486c2a831552f9
- Focused task draft: https://github.com/openproblems-bio/task_label_projection/pull/45
- Task worktree: /workspace/scratch/04ec67b05786/task_random_control
- Task branch: codex/random-control-seed-20261202-0825
- Task base: f37b6048a071ee81280b05e4b5c582903fa6287b
- Published task patch: 461f02501f8f25c7430b9ceb1ebeef1539720428
- Equivalent local patch: 8e88c4a98cb1a982594bb30e2c32506abe60eade
- Task tree: 7f9a8ab851b2e3c131137e746a4bdfabc3fe7e37

## Hypothesis and disposition

The original random control exposes no seed; injecting a seed value does not
seed its NumPy choice. Controlled synthetic source checks reproduce that finding.
The optional local-RNG patch passes zero/nonzero/omitted/boundary tests while
preserving the original unseeded stream. The original executable warns about an
undefined --seed and succeeds; the initial rejection expectation was corrected
in a published amendment before either official-resource campaign.

Each completed campaign has 134 recorded component-related commands, eleven
setup commands, 38 scored cases, 76 scorer calls and 152 raw metric values.
Independent review reconstructs every seeded vector and all 256 scaled entries.
All 137 stable full-run files (132 small published outputs) match. The 32 seeds
are repeated, not counted as 64 samples. Fixed-method raw scores are unchanged;
random-anchor variability can change their scaled values. README.md explains
conditional uncertainty, unchanged macro-F1 scaling and scope limits.

## Commands actually completed and output locations

From this directory, using the existing pinned environment:

    /workspace/scratch/04ec67b05786/metric-env/bin/python reproduce.py --work-dir /workspace/scratch/04ec67b05786/random-control-run1
    /workspace/scratch/04ec67b05786/metric-env/bin/python reproduce.py --work-dir /workspace/scratch/04ec67b05786/random-control-run2

Both exited zero. Their results are copied unchanged to results/ and
fresh_results/. Independent verify_campaign.py ran on both full directories,
then verify_repeats.py compared their reports and the published small outputs.
Exact verifier commands and reports are in evidence/FINAL_REVIEW.md and the
run1/run2 verification logs. Both independent audits passed. This is native
Viash execution with two direct-Python original-script references, not Docker,
Nextflow or R execution. The same 31-package environment was reused.

## Publication, gates and exact continuation

Task draft #45 is open and unmerged at the published task revision above.
Native execution and independent review are complete. Hosted Test run
46866436565 is action_required with zero jobs started; it has not executed the
container tests. External human review remains outstanding.

Both the nested manifest (625 hashed files) and combined manifest (1268 hashed
files) pass static sci_check validation. unsolved.py check and
verify_submissions.py --base 3924a870f2e90afc335a10e943d37cfaca94fcdc --pr-author RickyDash
pass for the one existing spec_audit; manual scientific review remains required.
The complete evidence was uploaded through content-addressed Git objects. Its
published tree equals the reviewed local tree. No code/result changed after
execution. The README handoff review corrected the license/provenance link,
Linux requirement and whole-workflow determinism wording.

The last publication step is to guarded-fast-forward the named catalog delivery
branch from 6468f74f4c4bd9a70b4f946a323b0f185305a30f to the final documentation
commit, update existing draft #3416 and check both catalog workflows on that
exact head. The draft body records the final delivery SHA and check links once
observed; do not infer CI success from an earlier commit. Catalog PR metadata
writes may need the already signed-in browser because the connector returns 403;
Git object and task-PR access work. No new catalog claim is created.

To resolve current durable remote state without restarting experiments:

    git ls-remote https://github.com/RickyDash/unsolved-science.git refs/heads/codex/life20002-random-control-20261202-0825 refs/heads/codex/life20002-split-repro-20261201-04ec67
    git ls-remote https://github.com/RickyDash/task_label_projection.git refs/heads/codex/random-control-seed-20261202-0825

Then inspect https://github.com/Okidoki9903/unsolved-science/pull/3416 and
https://github.com/openproblems-bio/task_label_projection/pull/45 for actual
head/check/review status. Preserve concurrent edits and never force-push.

For an intentional future rerun, follow README.md and select fresh work
directories. The runner refuses overwrite. The next scientific decision belongs
to maintainers reviewing the focused patch; broader resource testing may follow
that review. No scientific job is still running, no paid compute is used, and
no maintainer approval or human review is implied.
