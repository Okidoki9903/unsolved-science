# Random-control continuation checkpoint

2026-12-02, Asia/Singapore. Both scientific campaigns and independent verification
have completed successfully. Publication is in progress; no scientific or
reviewer process remains running. A separate authorized upload is publishing
content-addressed Git blobs only. No paid compute or automation was created.

## Exact identities

- Catalog worktree: /workspace/scratch/04ec67b05786/catalog_random_control
- Dedicated branch: codex/life20002-random-control-20261202-0825
- Existing catalog delivery branch: codex/life20002-split-repro-20261201-04ec67
- Preserved delivery head: 6468f74f4c4bd9a70b4f946a323b0f185305a30f
- Upstream and fork main at last check: 3924a870f2e90afc335a10e943d37cfaca94fcdc
- Published protocol: 7b8570f6d8559305063bd9e9148d4f9b60b034c6
- Published pre-campaign amendment: 144af0a49b7a6847b666de3a8d769fb5f8b1ed36
- Local pre-execution runner: 86511aed; completed primary outputs: ef33ab39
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

## Next action and exact continuation

Finish static nested/parent manifest and submission checks; commit the bundle;
upload the exact Git tree; open the focused task draft from the already-published
task branch. Update existing catalog draft #3416 through a guarded non-forced
fast-forward after rechecking its head. Check CI on that exact final head.
Catalog PR edits may require the already authenticated browser because its
connector metadata write returns 403; Git object and task-PR access work.

To inspect current local progress without restarting completed experiments:

    git -C /workspace/scratch/04ec67b05786/catalog_random_control status --short
    git -C /workspace/scratch/04ec67b05786/catalog_random_control log -6 --oneline
    python tools/sci_check.py submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/random_control/repro.json --json

For an intentional future rerun, follow README.md and select fresh work
directories. The runner refuses overwrite. No scientific job is still running.
No maintainer approval, hosted CI success or human review is implied.
