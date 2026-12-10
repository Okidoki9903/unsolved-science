# Site Data Regeneration & Cloudflare Pages Deployment

## Why `updated_at` can appear stuck while deploys are green

All files under `web/data/` (`verified.json`, `leaderboard.json`, `graveyard.json`, `empirical_track.json`, `wetlab_export.json`, `benchmark.json`, `live.json`) are **generated** from `submissions/` and never edited by hand.

Three factors previously made the live feeds look frozen at `2026-12-01`:

1. **`updated_at` reflects the latest merged submission date**, not the build timestamp. When no contributor submission PR has been merged since `2026-12-01`, `updated_at` stays `2026-12-01` even when `deploy.yml` runs cleanly.
   - `scripts/build_community.py` now emits both **`generated_at`** (UTC ISO-8601 build time) and **`latest_submission_date`** alongside backwards-compatible `updated_at`.
2. **`.github/workflows/deploy.yml` previously set `paths-ignore: ["submissions/**"]`** on `push: branches: [main]`, so merging a submission PR did not trigger an immediate rebuild/deploy (it waited for the 15-minute cron). That ignore rule has been removed; rapid merges are safely coalesced by `concurrency: { group: deploy-site, cancel-in-progress: true }`.
3. **Committed snapshots in `web/data/` intentionally lag behind `submissions/`** to prevent merge conflicts across concurrent contributor PRs (see `web/data/README.md`). Fresh JSON feeds are rebuilt during `deploy.yml` and uploaded directly to Cloudflare Pages.

---

## Exact local regeneration commands (never hand-edit `web/data/*`)

```bash
# 1. Validate catalog and submissions
python scripts/validate_problems.py
python scripts/verify_submissions.py

# 2. Rebuild leaderboard, verified showcase, graveyard, empirical track, wet-lab export, and model benchmark
python scripts/build_community.py --strict

# 3. Rebuild /review/ expert-review packets (deploy-only artifacts)
python scripts/build_review_packets.py --web-dir web --drafts-dir review_drafts

# 4. Audit unlabeled machine-checked entries (e.g., ARXC-30050) and verify key cards
python scripts/audit_unlabeled_verified.py --summary --check-cards ARXC-30050 FORM-21075 FORM-21939
```

To inspect unlabeled entries as draft skeletons for `submissions/triage/novelty_overrides.json` (read-only):

```bash
python scripts/audit_unlabeled_verified.py --draft-overlay
```

To gate CI or local review on zero unlabeled entries:

```bash
python scripts/audit_unlabeled_verified.py --fail-on-unlabeled
```

---

## Cloudflare Pages deploy steps for maintainers

1. **Automated deploy via GitHub Actions (`.github/workflows/deploy.yml`)**:
   - Triggered automatically on every push to `main` (including merged submissions and triage overlays), every 15 minutes via `cron`, or manually via **Actions -> Rebuild & deploy site -> Run workflow**.
   - Requires repository secrets:
     - `CLOUDFLARE_API_TOKEN` (Cloudflare Pages Edit permission)
     - `CLOUDFLARE_ACCOUNT_ID`
     - `UNSOLVED_ED25519_PRIVATE_KEY` *(optional: signs leaderboard certificates with Ed25519; otherwise SHA-256 content hashes only)*
2. **Manual Cloudflare Pages deploy from a clean local `main` checkout** (after running steps 1–3 above):
   ```bash
   npx wrangler pages deploy web --project-name=unsolved-science --branch=main --commit-dirty=true
   ```
3. **Verify live endpoints after deploy**:
   - `https://unsolvedscience.org/data/verified.json` -> confirm `generated_at` is current and `counts.total` matches `audit_unlabeled_verified.py`.
   - `https://unsolvedscience.org/data/leaderboard.json` -> confirm `generated_at` and `latest_submission_date` are present.
