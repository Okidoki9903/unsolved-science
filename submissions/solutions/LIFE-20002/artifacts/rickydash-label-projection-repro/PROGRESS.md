# Progress checkpoint

## State at protocol lock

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

## Next action and resume

Finish deterministic before/after regression execution, inspect input provenance,
then run exactly the locked real-resource protocol. Continue in this catalog
branch and the task branch above. The final checkpoint will contain the complete
reproduction command, result paths and external contribution links.

This file records completed work; it does not promise unattended background work.
