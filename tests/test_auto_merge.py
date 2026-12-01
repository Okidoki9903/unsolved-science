#!/usr/bin/env python3
"""Unit tests for GraphQL batching, cursor resume, <300 rate-limit stop, cache race fix,
and workflow_run small-batch sweeps (mocked GraphQL responses, no network)."""
from __future__ import annotations

import pathlib
import sys
import tempfile
import unittest
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import auto_merge_submissions as am  # noqa: E402


def _gql_node(
    number: int,
    *,
    sha: str,
    author: str = "alice",
    path: str = "submissions/solutions/MATH-10170/alice-sol.json",
    conclusion: str = "SUCCESS",
    labels: list[str] | None = None,
) -> dict[str, Any]:
    return {
        "number": number,
        "title": f"PR #{number}",
        "state": "OPEN",
        "isDraft": False,
        "locked": False,
        "createdAt": f"2026-12-01T00:{number % 60:02d}:00Z",
        "mergeable": "MERGEABLE",
        "mergeStateStatus": "CLEAN",
        "baseRefName": "main",
        "headRefOid": sha,
        "author": {"login": author},
        "labels": {"nodes": [{"name": lb} for lb in (labels or [])]},
        "files": {
            "pageInfo": {"hasNextPage": False},
            "nodes": [{"path": path, "changeType": "ADDED"}],
        },
        "commits": {
            "nodes": [
                {
                    "commit": {
                        "oid": sha,
                        "statusCheckRollup": {
                            "contexts": {
                                "nodes": [
                                    {
                                        "__typename": "CheckRun",
                                        "databaseId": 100 + number,
                                        "name": "validate-and-verify",
                                        "status": "COMPLETED",
                                        "conclusion": conclusion,
                                    }
                                ]
                            }
                        },
                    }
                }
            ]
        },
    }


class _MockGraphQLClient(am.GitHubClient):
    """Subclass of GitHubClient overriding only graphql() and REST lookups."""

    def __init__(self, pages: dict[str | None, dict[str, Any]], *, remaining_seq: list[int] | None = None) -> None:
        super().__init__("mock-token", "Okidoki9903/unsolved-science")
        self.pages = pages
        self.remaining_seq = list(remaining_seq or [4500, 4500, 4500])
        self.graphql_calls: list[dict[str, Any]] = []
        self.sha_prs: dict[str, list[dict[str, Any]]] = {}

    def graphql(self, query: str, variables: dict[str, Any]) -> dict[str, Any]:
        self.ensure_rate_limit_budget()
        self.graphql_calls.append(dict(variables))
        after = variables.get("after")
        page = self.pages.get(after) or {"nodes": [], "pageInfo": {"hasNextPage": False, "endCursor": None}}
        rem = self.remaining_seq.pop(0) if self.remaining_seq else 4500
        self.rate_remaining = rem
        return {
            "rateLimit": {"remaining": rem, "resetAt": "2026-12-01T20:00:00Z"},
            "repository": {"pullRequests": page},
        }

    def prs_for_sha(self, sha: str) -> list[dict[str, Any]]:
        return list(self.sha_prs.get(sha, []))

    def open_prs_for_head(self, head: str) -> list[dict[str, Any]]:
        return []


class GraphQLCursorAndRateLimitTests(unittest.TestCase):
    def test_single_graphql_call_populates_files_checks_and_persists_cursor(self) -> None:
        pages = {
            None: {
                "nodes": [
                    _gql_node(1, sha="sha-1", labels=["queue:audit-ready"]),
                    _gql_node(2, sha="sha-2", conclusion="FAILURE"),
                ],
                "pageInfo": {"hasNextPage": True, "endCursor": "CUR-PAGE-1"},
            },
            "CUR-PAGE-1": {
                "nodes": [_gql_node(3, sha="sha-3")],
                "pageInfo": {"hasNextPage": False, "endCursor": "CUR-PAGE-2"},
            },
        }
        client = _MockGraphQLClient(pages)
        cache: dict[str, str] = {}

        # First run fetches page 1 (max_prs=2) in ONE GraphQL call and saves cursor.
        batch1 = client.list_open_prs_graphql(max_prs=2, status_cache=cache)
        self.assertEqual([p["number"] for p in batch1], [1, 2])
        self.assertEqual(len(client.graphql_calls), 1)
        self.assertIsNone(client.graphql_calls[0]["after"])
        self.assertEqual(cache.get(am.CACHE_CURSOR_KEY), "CUR-PAGE-1")
        self.assertEqual(batch1[0]["labels"], [{"name": "queue:audit-ready"}])
        self.assertIn("_prefetched_files", batch1[0])
        self.assertIn("_prefetched_check_runs", batch1[0])

        # Second run resumes from CUR-PAGE-1 and clears cursor once hasNextPage=False.
        batch2 = client.list_open_prs_graphql(max_prs=2, status_cache=cache)
        self.assertEqual([p["number"] for p in batch2], [3])
        self.assertEqual(client.graphql_calls[1]["after"], "CUR-PAGE-1")
        self.assertNotIn(am.CACHE_CURSOR_KEY, cache)

    def test_stops_pagination_when_rate_limit_drops_below_300_and_preserves_cursor(self) -> None:
        pages = {
            None: {
                "nodes": [_gql_node(10, sha="sha-10")],
                "pageInfo": {"hasNextPage": True, "endCursor": "CUR-STOP"},
            },
            "CUR-STOP": {
                "nodes": [_gql_node(11, sha="sha-11")],
                "pageInfo": {"hasNextPage": False, "endCursor": "CUR-END"},
            },
        }
        # Page 1 reports 280 remaining (< 300): loop must stop before fetching page 2.
        client = _MockGraphQLClient(pages, remaining_seq=[280, 279])
        cache: dict[str, str] = {}
        batch = client.list_open_prs_graphql(max_prs=100, status_cache=cache)
        self.assertEqual([p["number"] for p in batch], [10])
        self.assertEqual(len(client.graphql_calls), 1)
        self.assertEqual(cache.get(am.CACHE_CURSOR_KEY), "CUR-STOP")

        # Next call while still < 300 raises RateLimitBudgetExhausted before network.
        with self.assertRaises(am.RateLimitBudgetExhausted):
            client.list_open_prs_graphql(max_prs=100, status_cache=cache)

    def test_stale_cursor_wraps_back_to_first_page(self) -> None:
        pages = {
            "STALE-CUR": {"nodes": [], "pageInfo": {"hasNextPage": False, "endCursor": None}},
            None: {
                "nodes": [_gql_node(20, sha="sha-20")],
                "pageInfo": {"hasNextPage": False, "endCursor": None},
            },
        }
        client = _MockGraphQLClient(pages)
        cache = {am.CACHE_CURSOR_KEY: "STALE-CUR"}
        batch = client.list_open_prs_graphql(max_prs=10, status_cache=cache)
        self.assertEqual([p["number"] for p in batch], [20])
        self.assertEqual([c["after"] for c in client.graphql_calls], ["STALE-CUR", None])
        self.assertNotIn(am.CACHE_CURSOR_KEY, cache)

    def test_workflow_run_sweeps_small_batch_max_10_plus_triggering_pr(self) -> None:
        batch_nodes = [_gql_node(n, sha=f"sha-{n}") for n in range(1, 11)]
        pages = {
            None: {
                "nodes": batch_nodes,
                "pageInfo": {"hasNextPage": True, "endCursor": "CUR-10"},
            }
        }
        client = _MockGraphQLClient(pages)
        trigger_pr = {"number": 5, "state": "open", "head": {"sha": "sha-5"}, "user": {"login": "alice"}}
        client.sha_prs["sha-5"] = [trigger_pr]
        cache: dict[str, str] = {}

        prs, targeted = am.select_prs(
            client,
            sha="sha-5",
            numbers=[],
            targeted_only=True,
            batch_sweep_max=10,
            status_cache=cache,
        )
        self.assertFalse(targeted)
        self.assertEqual(len(prs), 10)  # PR #5 deduplicated
        self.assertEqual(prs[0]["number"], 5)
        self.assertEqual(len(client.graphql_calls), 1)
        self.assertEqual(client.graphql_calls[0]["first"], 10)
        self.assertEqual(cache.get(am.CACHE_CURSOR_KEY), "CUR-10")

    def test_cache_save_preserves_metadata_keys_during_trimming(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = pathlib.Path(td) / "cache.json"
            cache = {f"{i}:sha": "spec_audit" for i in range(am.MAX_CACHE_ENTRIES + 50)}
            cache[am.CACHE_CURSOR_KEY] = "KEEP-ME"
            am.save_status_cache(path, cache)
            loaded = am.load_status_cache(path)
            self.assertEqual(loaded.get(am.CACHE_CURSOR_KEY), "KEEP-ME")

    def test_workflow_fixes_cache_race_and_concurrency_group(self) -> None:
        wf = (ROOT / ".github" / "workflows" / "auto-merge-submissions.yml").read_text(encoding="utf-8")
        self.assertIn("group: auto-merge\n", wf)
        self.assertIn("cancel-in-progress: false", wf)
        self.assertIn("automerge-status-cache-${{ github.run_id }}-${{ github.run_attempt }}", wf)
        self.assertIn("--batch-sweep-max 10", wf)


if __name__ == "__main__":
    unittest.main(verbosity=2)
