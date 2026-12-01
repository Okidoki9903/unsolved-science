# Durable progress checkpoint

## Completed work — 2026-12-01

Scientific execution, independent AI subagent review, publication to the existing
fork, and a review draft are complete. No scientific job remains running.

- Review draft: https://github.com/RickyDash/unsolved-science/pull/1
  (open, draft, unmerged; contributor fork, not upstream).
- Published executed-results commit: `67fce37acf178f9f09ddf17ca59ce1a83f9f0f14`.
  Its Git tree was verified identical to tested local commit
  `8a895657dcd883b71e764b8a994892218a89e43a`.
- Remote branch: `codex/life20002-split-repro-20261201-04ec67`.
- Upstream catalog PR creation was attempted and returned GitHub HTTP 403,
  `Resource not accessible by integration`. No upstream catalog PR was created.
  The exact intended description is preserved in `CATALOG_PR.md`.
- Separate task-repository fork/PR remains blocked as described below.
- No hosted workflow runs or commit-status checks were reported for the
  executed-results commit when checked. No hosted CI success is claimed.

The earlier protocol-lock snapshot is retained below as history, not current
unfinished work.

- Published protocol commit, before baseline scores:
  `6ed517041919fb19b67f6532a863a7a3dc74a967` on fork branch
  `codex/life20002-split-repro-20261201-04ec67`.
- Local initial protocol commit `65b425c321622529507af11b2054a30cbedfcfe7` is
  preserved. HTTPS Git push lacked CLI credentials; the authenticated connector
  published the identical tree instead. Local publication branch
  `codex/life20002-split-repro-published-20261201-04ec67` tracks that remote lineage.
- Reviewed local task commit: `624dc5217caf7691b1823b8aa735da78272ca778`, branch
  `codex/seed-zero-repro-20261201-04ec67`, base `f37b6048a071ee81280b05e4b5c582903fa6287b`.
  Complete change preserved in `upstream.patch`.
- Task common: `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`; Python core helper:
  `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`; native Viash 0.9.7, Python 3.12.14,
  Java 21.0.13.1, Git 2.56.1. Exact dependencies are in `requirements.txt`.
- Seed-zero defect confirmed. Original regression fails deterministically;
  corrected component passes both registered test scripts. Nonzero and omitted
  cases remain compatible. Details and source/log hashes:
  `evidence/processor-test-evidence.json`.
- Primary execution: all 25 commands reached expected statuses (24 successes,
  one intentional original regression failure). Both seeds, unchanged methods
  and official metrics ran. Exact commands, exits and resource figures are in
  `results/commands.json`; raw outputs/logs are in `results/`.
- Fresh automatic reproduction also completed all 25 commands. Four prediction
  CSVs and two split reports were byte-identical; all 16 metric values reproduced.
  The pinned installed Python environment was reused. Evidence:
  `fresh_results/` and `evidence/fresh-reproduction.json`.
- Five split-audit tests passed, including eleven corruption subcases.
  Independent AI subagent review recomputed scores from TP/FP/FN counts and
  checked source/PCA/partition fidelity: `evidence/independent-review.md`.
- An initial measurement attempt stopped before any experiment command because
  GNU time was absent. The runner was repaired to use Linux `os.wait4`; the
  complete run is `runtime/real-execution-v2`, not `runtime/real-execution`.
- `submit-init` initially returned exit 1 because the manifest was pending.
  Submission schema-only validation subsequently passed. Final `sci_check.py`,
  `unsolved.py check`, and `verify_submissions.py` checks passed; all retain
  manual scientific-review requirements. Evidence: `evidence/submission-validation.json`.
- Upstream advanced during execution. The existing fork main was fast-forwarded
  from `eeea7bc22b9913dcdafa941639f91c50e2f9999b` to
  `4c252b987f143fad7bcd54bbc4f1f2ea9db0b782` after confirming no unique fork commits.
  That revision was merged into the isolated contribution branch. Relevant
  instructions, schemas, tools, and LIFE-20002 files had not changed.
  Both unrelated branches retained the heads recorded in the user handoff.

### Remaining limits and next action

Docker/Nextflow and normal upstream container CI were not run. The small resource
supports software correctness only; supplied PCA is retained. Seed-zero Logistic
Regression's default convergence warning is disclosed without retuning. The
official 2025 paper supplement was read; full main text remained inaccessible.

No `RickyDash/task_label_projection` fork was found. The connector lacks fork
creation, local Browser timed out, and the cloud browser showed GitHub signed
out. Therefore no task fork or upstream task PR is claimed. `UPSTREAM_PR.md`
contains the prepared draft. No pull request was merged; no auto-merge, force
push, deletion of other work, permission change or secret change occurred.

For the catalog contribution, once upstream PR access is available, open
https://github.com/Okidoki9903/unsolved-science/compare/main...RickyDash:codex/life20002-split-repro-20261201-04ec67?expand=1
and submit the preserved `CATALOG_PR.md` description as a draft. Recheck upstream
and duplicate work first. The contributor-fork PR is reviewable now; it is not an
upstream submission.

Resume the executed experiment exactly with:

```bash
git clone --branch codex/life20002-split-repro-20261201-04ec67 https://github.com/RickyDash/unsolved-science.git life20002-review
cd life20002-review
git checkout 67fce37acf178f9f09ddf17ca59ce1a83f9f0f14
cd submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro
REPRO_DIR=$(mktemp -d /tmp/life20002-repro.XXXXXX)
python3.12 -m venv "$REPRO_DIR/venv"
"$REPRO_DIR/venv/bin/python" -m pip install -r requirements.txt
"$REPRO_DIR/venv/bin/python" reproduce.py --work-dir "$REPRO_DIR/work"
"$REPRO_DIR/venv/bin/python" -m unittest -v test_audit_split.py
```

Linux, Git, curl, and Java compatible with Viash 0.9.7 are required. The runner
prepares pinned sources and downloads only the official small input. Once fork
creation is available, recheck upstream and duplicates, create/reuse the task
fork, apply `upstream.patch` to the pinned base, run normal Docker-backed
`viash test`, push a separate branch, and open the focused draft. Do not merge.
Re-run static checks after any artifact edit because `repro.json` binds hashes.

This work stops at the reported handoff; a checkpoint or draft PR does not mean
unattended computation continues.

## Historical state at protocol lock

- Authenticated GitHub account: `RickyDash`; push access to the existing catalog
  fork verified. Fork and upstream `main` are both
  `eeea7bc22b9913dcdafa941639f91c50e2f9999b`, zero ahead/behind.
- Catalog branch: `codex/life20002-split-repro-20261201-04ec67`.
- Task branch: `codex/seed-zero-repro-20261201-04ec67`, based on
  `f37b6048a071ee81280b05e4b5c582903fa6287b`.
- Unrelated quantum and matrix branches preserved; no reset or force push.
- All 36 task PRs inspected, including open #32; no duplicate seed repair found.
- Existing LIFE-20002 audit identified and read; no active relevant PR or lease
  found through authenticated checks. CLI `claims --id LIFE-20002` and
  `claims --json` failed with unauthenticated GitHub rate-limit errors.
- LIFE-20002 has no registered scientific verifier or milestone. The placeholder
  `verifiers/pending/life-20002` directory does not exist.
- Seed-zero source hypothesis remains present; focused repair and regression
  coverage are being tested. Runtime finding not yet established here.
- Official 2.83 MB input downloaded and SHA-256 recorded in PROTOCOL.md.
- Python 3.12.14, approximately 10 GB RAM, 9 reported CPUs; no Docker/Nextflow.
  Viash 0.9.7 installed locally; native executable build succeeded.
- No baseline predictions or final metrics have been run/inspected at this lock.

## Commands actually completed

`git clone` both repositories; `git fetch` both catalog remotes;
`git rev-list --left-right --count upstream/main...origin/main` returned `0 0`;
`git submodule update --init --recursive`; task and core source inspections;
catalog `--help`, `brief LIFE-20002`, and both claims commands above;
Viash `--version`, `run --help`, `test --help`, `config view --help`;
Viash native processor build using `.engines := []`;
official dataset download and `sha256sum`.

## Historical next action at protocol lock

At the earlier checkpoint, the next action was:

Finish deterministic before/after regression execution, inspect input provenance,
then run exactly the locked real-resource protocol. Continue in this catalog
branch and the task branch above. The final checkpoint will contain the complete
reproduction command, result paths and external contribution links.

This file records completed work; it does not promise unattended background work.
