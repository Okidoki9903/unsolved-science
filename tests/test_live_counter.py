#!/usr/bin/env python3
"""Tests for deploy-time web/data/live.json generation and no-commit live-counter.yml."""
from __future__ import annotations

import datetime as dt
import json
import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import update_live_counter as ulc  # noqa: E402


class LiveCounterTests(unittest.TestCase):
    def test_compute_live_metrics_counts_real_community_activity_and_excludes_maintainers(self) -> None:
        now = dt.datetime(2026, 12, 1, 14, 30, 0, tzinfo=dt.timezone.utc)
        payload = {
            "data": {
                "repository": {
                    "defaultBranchRef": {
                        "target": {
                            "history": {
                                "nodes": [
                                    {"author": {"user": {"login": "alice"}}},
                                    {"author": {"user": {"login": "Okidoki9903"}}},
                                ]
                            }
                        }
                    },
                    "pullRequests": {
                        "nodes": [
                            {
                                "updatedAt": "2026-12-01T14:10:00Z",
                                "author": {"login": "bob"},
                                "commits": {"nodes": [{"commit": {"statusCheckRollup": {"state": "PENDING"}}}]},
                            },
                            {
                                "updatedAt": "2026-12-01T12:00:00Z",
                                "author": {"login": "carol"},
                                "commits": {"nodes": [{"commit": {"statusCheckRollup": {"state": "EXPECTED"}}}]},
                            },
                            {
                                "updatedAt": "2026-12-01T14:20:00Z",
                                "author": {"login": "Okidoki9903"},
                                "commits": {"nodes": [{"commit": {"statusCheckRollup": {"state": "PENDING"}}}]},
                            },
                        ]
                    },
                }
            }
        }
        metrics = ulc.compute_live_metrics(payload, now)
        self.assertEqual(metrics["updated_at"], "2026-12-01T14:30:00Z")
        self.assertEqual(metrics["window_minutes"], 60)
        # alice (commit < 60m) + bob (PR updated < 60m); carol > 60m; maintainer excluded
        self.assertEqual(metrics["active_contributors_60m"], 2)
        # bob (PENDING) + carol (EXPECTED); maintainer PR excluded
        self.assertEqual(metrics["open_prs_in_ci"], 2)

    def test_incomplete_graphql_response_preserves_existing_counter(self) -> None:
        for payload in ([], {"data": None}, {"data": {"repository": None}}):
            with self.subTest(payload=payload), tempfile.TemporaryDirectory() as tmp:
                out = pathlib.Path(tmp) / "live.json"
                previous = '{"active_contributors_60m": 5, "open_prs_in_ci": 2}\n'
                out.write_text(previous, encoding="utf-8")
                with (
                    patch.dict(ulc.os.environ, {"GITHUB_TOKEN": "test-token"}),
                    patch.object(sys, "argv", ["update_live_counter.py", "--out", str(out)]),
                    patch.object(ulc.urllib.request, "urlopen") as urlopen,
                ):
                    response = urlopen.return_value.__enter__.return_value
                    response.headers = {}
                    response.read.return_value = json.dumps(payload).encode("utf-8")
                    self.assertEqual(ulc.main(), 0)
                self.assertEqual(out.read_text(encoding="utf-8"), previous)

    def test_live_counter_workflow_dispatches_deploy_without_pushing_to_main(self) -> None:
        wf = (ROOT / ".github" / "workflows" / "live-counter.yml").read_text(encoding="utf-8")
        self.assertIn("deploy.yml/dispatches", wf)
        self.assertIn("actions: write", wf)
        self.assertNotIn("git push", wf)
        self.assertNotIn("git commit", wf)
        self.assertNotIn("contents: write", wf)
        self.assertIn("< 100", wf)

    def test_deploy_workflow_generates_live_json_before_cloudflare_deploy(self) -> None:
        wf = (ROOT / ".github" / "workflows" / "deploy.yml").read_text(encoding="utf-8")
        gen_idx = wf.find("python scripts/update_live_counter.py --out web/data/live.json")
        dep_idx = wf.find("pages deploy web")
        self.assertGreater(gen_idx, 0, "deploy.yml must run update_live_counter.py")
        self.assertGreater(dep_idx, gen_idx, "update_live_counter.py must run before Cloudflare deploy")

    def test_frontend_hides_stale_live_json_over_45_minutes(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn("ageMin > 45", app)
        self.assertIn('fetch("/data/live.json"', app)


if __name__ == "__main__":
    unittest.main()
