"""Offline coverage, resumption and API budget tests. No authenticated requests."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / ".github" / "scripts"))
import auto_merge_submissions as am  # noqa: E402


class Snapshot(am.GitHubClient):
    def __init__(self, n=1878):
        super().__init__("unused", "test/repo")
        self.n = n
        self.pages = []
        self.rest = 0
        self.fail = False

    def graphql(self, query, variables):
        self.pages.append(variables["first"])
        if self.fail:
            raise am.GitHubError(502, "Bad Gateway")
        offset = int(variables["after"] or 0)
        stop = min(self.n, offset + variables["first"])
        ids = range(offset + 1, stop + 1)
        return {"repository": {"pullRequests": {
            "nodes": [{"number": i, "isDraft": True, "state": "OPEN", "headRefOid": str(i)} for i in ids],
            "edges": [{"cursor": str(i)} for i in ids],
            "pageInfo": {"hasNextPage": stop < self.n, "endCursor": str(stop)}}}}

    def list_open_prs(self):
        self.rest += 1
        return [{"number": i, "draft": True} for i in range(self.n, 0, -1)]

    def _request(self, *args, **kwargs):
        raise AssertionError("unexpected REST call")


def window(client, cache, size=200):
    return am.select_prs(client, sha=None, numbers=[], max_inspect=size,
                         resume=am.resume_position(cache))[0]


class SweepCoverage(unittest.TestCase):
    def test_oldest_first_windows_cover_a_static_backlog_and_wrap(self):
        client, cache, seen = Snapshot(), {}, []
        self.assertIn("CREATED_AT, direction: ASC", am.OPEN_PRS_GRAPHQL_QUERY)
        for _ in range(10):
            prs = window(client, cache)
            self.assertLessEqual(len(prs), 200)
            results = am.process_queue(client, prs, dry_run=True, limits=am.RunLimits(), update_behind=False)
            seen.extend(r.number for r in results)
            am.advance_sweep(cache, prs, results)
        self.assertEqual(seen, list(range(1, 1879)))
        self.assertEqual(len(client.pages), 38)
        self.assertEqual(client.rest, 0)
        self.assertEqual(window(client, cache)[0]["number"], 1)

    def test_interruption_retries_the_blocked_item_and_keeps_tail(self):
        client, cache = Snapshot(5), {}
        prs = window(client, cache)
        limit = am.RateLimitBudgetExhausted(1)
        am.advance_sweep(cache, prs, [am.MergeResult(1, False, "draft"), am.MergeResult(2, False, str(limit))])
        self.assertEqual([p["number"] for p in window(client, cache)], [2, 3, 4, 5])
        am.advance_sweep(cache, prs[1:], [am.MergeResult(2, True, "merged")])
        self.assertEqual(window(client, cache)[0]["number"], 3)
        am.advance_sweep(cache, prs[2:], [am.MergeResult(3, False, str(limit))])
        self.assertEqual(window(client, cache)[0]["number"], 3)

    def test_graphql_failure_retries_smaller_then_rest_resumes(self):
        client, cache = Snapshot(68), {}
        prs = window(client, cache, 20)
        am.advance_sweep(cache, prs, [am.MergeResult(1, False, "draft")])
        client.fail = True
        prs = window(client, cache, 50)
        self.assertEqual(client.pages[-2:], [50, 10])
        self.assertEqual([p["number"] for p in prs], list(range(2, 52)))
        am.advance_sweep(cache, prs, [am.MergeResult(p["number"], False, "draft") for p in prs])
        self.assertEqual(window(client, cache, 50)[0]["number"], 52)
        self.assertEqual(client.rest, 2)

    def test_maintenance_of_negative_cache_never_evicts_resume(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "status.json"
            path.write_bytes(b"\xff")
            self.assertEqual(am.load_status_cache(path), {})
            cache = {am.RESUME_KEY: '{"number":9,"cursor":"9"}'}
            cache.update({f"{i}:foo": "dead_end" for i in range(4100)})
            am.save_status_cache(path, cache)
            restored = am.load_status_cache(path)
            self.assertEqual(len(restored), am.MAX_CACHE_ENTRIES)
            self.assertEqual(am.resume_position(restored), (9, "9"))
            self.assertEqual(am.resume_position({am.RESUME_KEY: "broken"}), (0, None))

    def test_targeted_event_and_dry_run_leave_position_alone(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "status.json"
            cache = {am.RESUME_KEY: '{"number":3,"cursor":"3"}'}
            am.save_status_cache(path, cache)
            client = Snapshot(6)
            with patch.object(am, "GitHubClient", return_value=client):
                for flag in ("--targeted-only", "--dry-run"):
                    self.assertEqual(am.main(["--status-cache", str(path), "--token", "unused", flag]), 0)
                    self.assertEqual(am.load_status_cache(path), cache)
            self.assertEqual(len(client.pages), 1)

    def test_separate_search_and_core_budgets(self):
        client = Snapshot()
        for resource, n in (("core", 440), ("search", 29)):
            client._record_rate_limit(SimpleNamespace(headers={
                "X-RateLimit-Resource": resource, "X-RateLimit-Remaining": str(n)}))
        client.ensure_rate_limit_budget()
        client.ensure_rate_limit_budget(search=True)
        self.assertEqual(client.rate_remaining, 440)
        client.search_remaining = 1
        client.ensure_rate_limit_budget()
        with self.assertRaises(am.RateLimitBudgetExhausted):
            client.ensure_rate_limit_budget(search=True)
        client.rate_remaining = 99
        with self.assertRaises(am.RateLimitBudgetExhausted):
            client.ensure_rate_limit_budget()


if __name__ == "__main__":
    unittest.main()
