# Batch-integrity follow-up checkpoint

## 2026-12-02 14:00 Asia/Singapore — executed and independently reviewed; upstream drafts published

- Catalog upstream and safely fast-forwarded fork main:
  `3924a870f2e90afc335a10e943d37cfaca94fcdc`.
- Existing catalog PR #3416 is updated with this follow-up; original head
  `6b7b7475fb2a43d2d23b8ae7ec14de31857062fc` is preserved in its history.
  Its live head identifies the final documentation commit.
- Isolated catalog branch: `codex/life20002-batch-integrity-20261202-0457`;
  published pre-execution protocol `64cbd008de2396a915e584404b5fdec47b356273`.
- Task base: `f37b6048a071ee81280b05e4b5c582903fa6287b`.
- Published task branch: `codex/observed-batch-splits-20261202-0457`;
  commit `229ab9a6776a88162cc7a96ea3fdc6f68ab1a13a`, tree
  `952bc9a2d407c3f28ae5e97364849c343074bdde`.
  Local commit `4a23fc6988d0db27c4ca2b21bf9b850963229691` has the identical tree.
- Original seed-zero PR #41, metric PR #42, and catalog #3823/#3825 preserved.
  Other continuation's macro-F1 scope avoided. No new catalog claim planned.

## Actual work and results

Read current instructions, full catalog entry/brief, claims, prior audits and
relevant task APIs/workflows/tests/issues/PRs. `claims --id LIFE-20002` and
`claims --json` both completed successfully. No applicable new duplicate found.
No registered scientific verifier or milestone exists for LIFE-20002.

Built actual Viash 0.9.7 native executables under Python 3.12.16 and pinned
requirements; no Docker/Podman or Nextflow execution. Downloaded official
600-cell resource and verified SHA-256. Source revisions and environment appear
in results JSON, including 9 visible CPUs, about 10 GB RAM and one BLAS thread.

Two complete campaigns each executed 34 commands (29 successes and five
expected nonzero exits), including all fourteen official/perturbed processor
cases, both test scripts, four classifier predictions and eight scorer calls.
The original processor silently produced 600/0 and 0/600 train/query splits;
the candidate prevents these. Valid memberships, all four predictions and all
sixteen metric values are unchanged. A fresh-source/download campaign reproduced
21 raw/data files byte-for-byte. The same pinned Python environment was reused.

Primary outputs: `results/`; fresh outputs: `fresh_results/`.
The full local execution directories are `/workspace/scratch/04ec67b05786/batch-run1`
and `/workspace/scratch/04ec67b05786/batch-run2`; full expression/split inputs stay
there rather than in Git. A preliminary audit-run dtype assertion failed before
scoring; its cause/correction/command statuses remain in `evidence/development-*`.

Separate AI review resolved one sorting comment; fourteen extra native probes
passed on identical production logic. Combined batch+seed-zero native suites passed three scripts.
Final independent full-output/metric review passed both campaigns and recomputed
all sixteen scores from counts. All reviewer processes and both scientific
campaigns have stopped successfully. Container CI and external human scientific review remain pending.

## Published review and next action

- Focused task draft: https://github.com/openproblems-bio/task_label_projection/pull/43
- Existing catalog draft: https://github.com/Okidoki9903/unsolved-science/pull/3416
- Executed evidence: `b8834e4d964056dbea4b53df4cb1185485352832`.
- Task hosted Test run46820201063 requires maintainer approval and has started
  zero jobs. No approval setting was changed. Native tests are complete.
- Final catalog documentation must receive its own CI; inspect the current PR
  head/checks before continuing. Both manifests and the author-aware submission
  check pass locally after refreshing hashes. Static checks do not run models.

Next external step is maintainer approval/review of task #43 and the existing
seed-zero #41. Respond to concrete feedback or CI failures. Before any new work,
fetch all live project branches and review the other continuation's PCA/macro-F1
updates; do not duplicate them. All scientific and reviewer jobs from this turn
are stopped successfully. Original raw CSV bytes are preserved despite the new
upstream .gitattributes normalization warning.

## Resume exactly

Clone `RickyDash/unsolved-science`, fetch this named catalog branch, and read this
file and `PROTOCOL.md`. From this directory:

```bash
REPRO_DIR=$(mktemp -d /tmp/life20002-batch.XXXXXX)
python3.12 -m venv "$REPRO_DIR/venv"
"$REPRO_DIR/venv/bin/python" -m pip install -r requirements.txt
"$REPRO_DIR/venv/bin/python" reproduce.py --work-dir "$REPRO_DIR/run"
```

Use a fresh run directory. Dataset, Viash, task, common and core hashes are
verified before execution. No paid resources or background service were created.
Do not merge, enable auto-merge, force-push, or change repository permissions.
