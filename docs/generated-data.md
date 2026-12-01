# Generated Site Data & Single Source of Truth

## Deploy-Generated Files (`deploy.yml` is the single source of truth)

The following files under `web/data/` are regenerated deterministically on every
Cloudflare Pages deploy by `.github/workflows/deploy.yml` (without pushing back
to protected `main`):

| File | Generator | Live URL |
|---|---|---|
| `web/data/verified.json` | `scripts/build_community.py --strict` | `https://unsolvedscience.org/data/verified.json` |
| `web/data/leaderboard.json` | `scripts/build_community.py --strict` | `https://unsolvedscience.org/data/leaderboard.json` |
| `web/data/empirical_track.json` | `scripts/build_community.py --strict` | `https://unsolvedscience.org/data/empirical_track.json` |
| `web/data/benchmark.json` | `scripts/build_community.py --strict` | `https://unsolvedscience.org/data/benchmark.json` |
| `web/data/graveyard.json` | `scripts/build_community.py --strict` | `https://unsolvedscience.org/data/graveyard.json` |
| `web/data/live.json` | `scripts/update_live_counter.py` | `https://unsolvedscience.org/data/live.json` |

Submission PRs must **never** edit files under `web/data/`; any committed snapshot in
Git is a baseline schema anchor only, while the live site always serves the freshly
built deploy output.

## Wet-Lab Prediction PR Diagnosis (`#3505`, `#3507`)

Both PR `#3505` (`BIO-0003`) and PR `#3507` (`HLTH-20006`) **passed**
`verify_submissions.py` and **passed** `chem-bio-verify`. They failed solely in
`tests/test_empirical_track.py::test_new_wet_lab_prediction_does_not_require_feed_refresh`,
which previously asserted `generated["counts"]["predictions"] == committed["counts"]["predictions"] + 1`.
Whenever a PR itself added a new `wet_lab_prediction`, adding the temporary test fixture
produced `committed + 2`, failing every wet-lab prediction PR. That test now compares
against the pre-fixture regenerated count (`before["counts"]["predictions"] + 1`).
