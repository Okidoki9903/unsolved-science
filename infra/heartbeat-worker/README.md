# Unsolved Science Heartbeat Worker

Free-tier Cloudflare Worker Cron Trigger (`*/15 * * * *`) that dispatches
`auto-merge-submissions.yml` and `live-counter.yml` via GitHub `workflow_dispatch`
when GitHub Actions throttles native `schedule:` triggers.

## Setup (one-time)

1. Create a fine-grained GitHub Personal Access Token scoped **only** to
   `Okidoki9903/unsolved-science` with:
   - **Actions**: Read and write
   - **Metadata**: Read-only (required by GitHub)
   - All other permissions: **No access**
2. Store the token as a Worker secret and deploy:

```bash
cd infra/heartbeat-worker
wrangler secret put GITHUB_DISPATCH_TOKEN
wrangler deploy
```

3. Verify live logs:

```bash
wrangler tail
```

See `docs/ops.md` for full operational diagnostics and verification steps.
