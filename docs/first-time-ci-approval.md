# Why Some Fork PRs Show Zero CI Checks (First-Time Contributor Approval)

## Verified Diagnosis (2026-12-01)

When inspecting open submission PRs that appeared to have **no checks** (including `#1929`, `#2421`, `#3445`, and 23 flagship audit PRs from a first-time contributor):

- `.github/workflows/verify-pr.yml` has **no path filter** — it triggers on every `pull_request` targeting `main` (and now also on `ready_for_review` when a draft PR becomes ready).
- Every inspected PR **did** create a `Verify submissions & catalog` workflow run, which immediately paused with:
  - `author_association: FIRST_TIME_CONTRIBUTOR`
  - `status: completed`, `conclusion: action_required`
- GitHub does not display an `action_required` workflow run as a standard check run on the PR checks tab until a maintainer approves it, making the PR look as if CI never triggered.

## How Maintainers Unblock First-Time Contributors

### Option A — Approve individual runs (keeps default fork protection)

1. In the GitHub PR UI, click **Approve and run** in the workflow banner, **or**
2. List waiting runs from the CLI:
   ```bash
   gh api "repos/Okidoki9903/unsolved-science/actions/runs?status=action_required&per_page=50" \
     --jq '.workflow_runs[] | [.id, .name, .actor.login, .head_branch] | @tsv'
   ```
   and approve a verified submission-only run:
   ```bash
   gh api -X POST "repos/Okidoki9903/unsolved-science/actions/runs/<RUN_ID>/approve"
   ```

### Option B — Repository Actions setting (only for read-only workflows)

In GitHub: **Settings → Actions → General → Fork pull request workflows from outside collaborators**:

- **Require approval for first-time contributors** *(GitHub default — current cause of `action_required`)*
- **Require approval for first-time contributors who are new to GitHub** *(unblocks established GitHub accounts immediately while still gating brand-new accounts)*

Security note: `verify-pr.yml` runs with `permissions: contents: read`, never uses `pull_request_target`, has no access to repository secrets on fork PRs, and executes registered verifiers from `origin/main` rather than the PR branch.
