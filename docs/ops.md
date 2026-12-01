# Operations & Reliability Runbook

## 1. Scheduled Workflow Heartbeat (Why GitHub `schedule:` Stops Firing)

### Diagnosis (verified 2026-12-01)

Inspecting the repository workflows and Actions settings confirmed:

- `auto-merge-submissions.yml`, `live-counter.yml`, and `deploy.yml` are all `state: active`.
- Repository Actions permissions are enabled (`enabled: true`, default branch `main`).
- Cron expressions (`*/15 * * * *`) are syntactically valid.
- **Root cause:** GitHub Actions drops or delays high-frequency `schedule:` triggers (`*/15 * * * *`) on busy public repositories during heavy `pull_request` / `workflow_run` load. Under sustained PR bursts, `auto-merge-submissions.yml` went hours without a `schedule` run and `live-counter.yml` recorded zero `schedule` runs, leaving `web/data/live.json` stale beyond the 45-minute front-end staleness cutoff.

### Architecture (Defense in Depth)

1. **Keep native GitHub `schedule:` triggers** in `auto-merge-submissions.yml`, `live-counter.yml`, and `deploy.yml` (no removal).
2. **External Cloudflare Worker Cron Trigger** (`infra/heartbeat-worker/`):
   - Runs every 15 minutes (`*/15 * * * *` — 96 runs/day, well within Cloudflare Workers' free tier of 100,000 requests/day).
   - Queries `GET https://api.github.com/rate_limit` first; skips dispatching cleanly if either `core.remaining < 300` or `graphql.remaining < 300`.
   - Calls `POST /repos/Okidoki9903/unsolved-science/actions/workflows/{workflow}/dispatches` with `{"ref": "main"}` for:
     - `auto-merge-submissions.yml`
     - `live-counter.yml` (which in turn dispatches `deploy.yml` to regenerate `web/data/live.json` and deploy Cloudflare Pages without committing to protected `main`).
3. **Fallback sweep in `auto-merge-submissions.yml`**: when `schedule` has not fired recently, `workflow_run` completions also sweep a bounded batch (max 10 PRs) using the persisted GraphQL cursor.

### Token Scope & Secret Handling

Create a **fine-grained GitHub Personal Access Token** scoped strictly to `Okidoki9903/unsolved-science`:

- **Repository access:** Only select repositories -> `Okidoki9903/unsolved-science`
- **Permissions:**
  - `Actions`: **Read and write**
  - `Metadata`: **Read-only** (mandatory default)
  - All other permissions (Contents, Pull requests, Administration, Secrets, etc.): **No access**

Deploy the Worker:

```bash
cd infra/heartbeat-worker
wrangler secret put GITHUB_DISPATCH_TOKEN
wrangler deploy
```

### Verification Checklist

1. Confirm 3 consecutive runs at ~15-minute intervals:
   ```bash
   gh run list --repo Okidoki9903/unsolved-science --workflow live-counter.yml --limit 5
   gh run list --repo Okidoki9903/unsolved-science --workflow auto-merge-submissions.yml --limit 5
   ```
2. Confirm `live.json` is fresh (`updated_at` < 20 minutes old):
   ```bash
   curl -fsS https://unsolvedscience.org/data/live.json
   ```
3. Rotate `GITHUB_DISPATCH_TOKEN` before expiration by running `wrangler secret put GITHUB_DISPATCH_TOKEN` again in `infra/heartbeat-worker/`.
