"""Offline coverage, resumption and API budget tests. No authenticated requests."""
from __future__ import annotations

import contextlib
import io
import json
import os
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
    def test_scheduled_observation_has_its_own_bounded_checkpoint(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "status.json"
            initial = {am.RESUME_KEY: '{"number":3,"cursor":"3"}', "7:old": "spec_audit"}
            am.save_status_cache(path, initial)
            client = Snapshot(106)
            env = {"GITHUB_EVENT_NAME": "schedule", "AUTO_MERGE_DRY_RUN": "false"}
            flags = ["--status-cache", str(path), "--token", "unused", "--max-inspect", "999"]
            with patch.object(am, "GitHubClient", return_value=client), patch.dict(os.environ, env, clear=True), \
                    patch.object(am, "OBSERVE_AUTOMATIC_RUNS", True):
                for first, last in ((1, 50), (51, 100), (101, 0)):
                    log = io.StringIO()
                    with contextlib.redirect_stdout(log):
                        self.assertEqual(am.main(flags), 0)
                    self.assertIn("mode=observe", log.getvalue())
                    self.assertIn(f"first={first} ", log.getvalue())
                    self.assertTrue(client.read_only)
                    cache = am.load_status_cache(path)
                    self.assertEqual(json.loads(cache.pop(am.OBSERVE_KEY, "{}")).get("number", 0), last)
                    self.assertEqual(cache, initial)
                    previous = path.read_bytes()
                    self.assertEqual(am.main(flags + ["--dry-run"]), 0)
                    self.assertEqual(path.read_bytes(), previous)
                    self.assertEqual(am.main(flags + ["--targeted-only"]), 0)
                    self.assertEqual(path.read_bytes(), previous)
            self.assertEqual(client.pages, [50] * 6)

    def test_manual_observation_uses_smaller_limit_and_isolates_skips(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "cache.json"
            client = Snapshot(8)
            client.fail = True
            def simulate(client, prs, **kwargs):
                self.assertTrue(kwargs["dry_run"])
                self.assertFalse(kwargs["update_behind"])
                self.assertEqual([r["number"] for r in prs], [1, 2])
                kwargs["status_cache"]["1:simulated"] = "dead_end"
                return [am.MergeResult(1, False, "dead_end"),
                        am.MergeResult(2, False, "budget", retry_next_sweep=True)]
            with patch.object(am, "GitHubClient", return_value=client), patch.dict(os.environ, {}, clear=True), \
                    patch.object(am, "process_queue", side_effect=simulate):
                self.assertEqual(am.main(["--observe-sweep", "--status-cache", str(path),
                                          "--token", "unused", "--max-inspect", "2"]), 0)
            cache = am.load_status_cache(path)
            self.assertEqual(list(cache), [am.OBSERVE_KEY])
            self.assertEqual(json.loads(cache[am.OBSERVE_KEY]), {"number": 1, "cursor": None})

    def test_simulation_rejects_writes_before_transport(self):
        client = am.GitHubClient("unused", "test/repo")
        client.read_only = True
        with patch.object(am.urllib.request, "urlopen") as send:
            for method in ("POST", "PUT", "PATCH", "DELETE"):
                with self.assertRaises(RuntimeError):
                    client._request(method, "/dummy")
            with self.assertRaises(RuntimeError):
                client.graphql("mutation { example }", {})
            client.graphql_remaining = 1
            with self.assertRaisesRegex(am.RateLimitBudgetExhausted, "graphql"):
                client.graphql(am.OPEN_PRS_GRAPHQL_QUERY, {})
            send.assert_not_called()

    def test_access_denial_does_not_retry_or_change_transport(self):
        for code in (401, 403, 429):
            client = Snapshot(4)
            with patch.object(client, "graphql", side_effect=am.GitHubError(code, "denied")) as query:
                with self.assertRaises(am.GitHubError):
                    window(client, {})
                self.assertEqual(query.call_count, 1)
                self.assertEqual(client.rest, 0)

    def test_repeated_pr_is_not_processed_twice(self):
        client = Snapshot(3)
        payload = client.graphql("", {"first": 3, "after": None})
        payload["repository"]["pullRequests"]["nodes"][1]["number"] = 1
        rows = client.list_open_prs()
        with patch.object(client, "graphql", return_value=payload), \
                patch.object(client, "list_open_prs", return_value=rows + [rows[0]]) as rest:
            self.assertEqual([p["number"] for p in window(client, {})], [1, 2, 3])
            rest.assert_called_once()

    def test_rest_gateway_interruption_resumes_on_first_unread_head(self):
        for code in (403, 502, 503, 504):
            client = Snapshot(4)
            prs = window(client, {})
            for pr in prs[1:]:
                pr["draft"] = False
            with patch.object(client, "list_check_runs", side_effect=am.GitHubError(code, "stop")) as get:
                results = am.process_queue(client, prs, dry_run=True, limits=None, update_behind=False)
                get.assert_called_once_with("2")
            self.assertTrue(results[-1].retry_next_sweep)
            cache = {}
            am.advance_sweep(cache, prs, results)
            self.assertEqual(window(client, cache)[0]["number"], 2)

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
        am.advance_sweep(cache, prs, [am.MergeResult(1, False, "draft"), am.MergeResult(2, False, str(limit), retry_next_sweep=True)])
        self.assertEqual([p["number"] for p in window(client, cache)], [2, 3, 4, 5])
        am.advance_sweep(cache, prs[1:], [am.MergeResult(2, True, "merged")])
        self.assertEqual(window(client, cache)[0]["number"], 3)
        am.advance_sweep(cache, prs[2:], [am.MergeResult(3, False, str(limit), retry_next_sweep=True)])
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

    def test_repeated_or_missing_cursor_falls_back_without_losing_position(self):
        client = Snapshot(7)
        cache = {am.RESUME_KEY: '{"number":3,"cursor":"3"}'}
        for edges, end in (([{"cursor": "3"}], "3"), ([], "4"), ([{"cursor": "4"}], "stale")):
            response = {"repository": {"pullRequests": {
                "nodes": [{"number": 4}], "edges": edges,
                "pageInfo": {"hasNextPage": True, "endCursor": end}}}}
            with patch.object(client, "graphql", return_value=response):
                self.assertEqual([pr["number"] for pr in window(client, cache, 2)], [4, 5])
        self.assertEqual(client.rest, 3)

    def test_resume_after_partial_batch_and_daily_stop(self):
        client = Snapshot(6)
        cache = {}
        prs = window(client, cache)
        am.advance_sweep(cache, prs, [
            am.MergeResult(1, False, "draft"),
            am.MergeResult(2, False, "budget paused", retry_next_sweep=True),
        ])
        self.assertEqual(am.resume_position(cache), (1, "1"))
        self.assertEqual(window(client, cache)[0]["number"], 2)

    def test_actual_rate_limit_keeps_first_blocked_pr(self):
        client, cache = Snapshot(4), {}
        prs = window(client, cache)
        prs[1]["draft"] = False
        prs[1].pop("_prefetched_check_runs", None)
        with patch.object(client, "list_check_runs", side_effect=am.RateLimitBudgetExhausted(3)):
            results = am.process_queue(client, prs, dry_run=True, limits=None, update_behind=False)
        self.assertEqual([r.number for r in results], [1, 2])
        self.assertTrue(results[1].retry_next_sweep)
        am.advance_sweep(cache, prs, results)
        self.assertEqual(am.resume_position(cache), (1, "1"))

    def test_rest_resume_survives_closures_and_new_arrivals(self):
        client, cache = Snapshot(6), {}
        client.fail = True
        prs = window(client, cache, 3)
        am.advance_sweep(cache, prs, [am.MergeResult(p["number"], False, "draft") for p in prs])
        self.assertEqual(am.resume_position(cache), (3, None))
        with patch.object(client, "list_open_prs", return_value=[
                {"number": i} for i in (7, 6, 5, 2, 1)]):
            tail = window(client, cache)
            self.assertEqual([p["number"] for p in tail], [5, 6, 7])
            am.advance_sweep(cache, tail, [am.MergeResult(p["number"], False, "draft") for p in tail])
            self.assertEqual(am.resume_position(cache), (0, None))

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
