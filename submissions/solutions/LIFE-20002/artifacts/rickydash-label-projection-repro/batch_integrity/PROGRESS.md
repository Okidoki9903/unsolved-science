# Batch-integrity follow-up checkpoint

## 2026-12-02, Asia/Singapore — protocol stage

- Catalog base: `3924a870f2e90afc335a10e943d37cfaca94fcdc`.
- Prior catalog contribution: PR #3416, head
  `6b7b7475fb2a43d2d23b8ae7ec14de31857062fc`, preserved in this branch.
- Working catalog branch: `codex/life20002-batch-integrity-20261202-0457`.
- Task base: `f37b6048a071ee81280b05e4b5c582903fa6287b`.
- Working task branch: `codex/observed-batch-splits-20261202-0457`.
- Current hypothesis: unused batch categories and invalid holdout counts can
  produce empty train/test outputs; full executable comparison still pending.
- Duplicate check: no matching task issue/PR among current records. Existing
  task #41 (seed zero), #42 (metric label encoding), #32 (classifier variants)
  and catalog #3823/#3825 are distinct. Avoid the other continuation's planned
  macro-F1 sensitivity study. Extend #3416 rather than create another catalog PR.
- Read current repository contribution instructions and public task contract.
  Native environment restored; Python 3.12.16, 9 visible CPUs, about 10 GB RAM,
  15 GB disk free. No Docker or Podman. Downloaded the official small resource
  and Viash 0.9.7 and verified the protocol hashes. Pinned dependencies installed
  in a new virtual environment; installation is not experiment completion.
- Next action: build original and candidate native components, execute locked
  comparisons, preserve raw outcomes, review independently, update #3416 and
  prepare a focused task draft if evidence supports the repair.

Resume from this branch and `PROTOCOL.md`; execution script and result paths will
be added at the next checkpoint. No scientific campaign is running at this
protocol commit. Other ongoing setup commands are local, not persistent services.
