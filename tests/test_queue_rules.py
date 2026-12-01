#!/usr/bin/env python3
"""Unit tests for PR queue rules (Block 3):
  - Open-PR cap per author (max 15, queue:over-cap, no auto-close)
  - Bundle size cap (max 10 for spec_audit / reduction / dead_end; solutions uncapped)
  - Spec-audit fingerprinting & diminishing points (1-5: 100%, 6-25: 20%, 26+: 0%)
  - Daily audit point cap (2,000 pts/day; Lean / machine-verified results uncapped)
  - 36 x 50 burst fixture asserting exact resulting points
  - Priority lane ordering + queue:audit-ready labeling
  - Rate-limit stop (< 300) + GraphQL cursor resume + cron-stale fallback sweep
  - Composition with T0-T5 credibility tiers
  - /queue/ page + web/data/queue.json snapshot builder
"""
from __future__ import annotations

import datetime as dt
import json
import pathlib
import sys
import unittest
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / ".github" / "scripts"))

import auto_merge_submissions as am  # noqa: E402
import build_community as bc  # noqa: E402
import build_queue_data as bqd  # noqa: E402
import queue_rules as qr  # noqa: E402
import submission_lib as sl  # noqa: E402


def _audit(pid: str, loophole: str, *, date: str = "2026-12-01", handle: str = "farmer") -> dict[str, Any]:
    return {
        "schema_version": "1.0",
        "problem_id": pid,
        "contribution_type": "spec_audit",
        "github_handle": handle,
        "models_or_engines": ["human"],
        "summary": loophole[:120],
        "date": date,
        "spec_issue": {
            "loophole": loophole,
            "proposed_fix": "Replace template stub with a self-contained verifiable statement.",
        },
    }


class _LabelTrackingClient:
    """Minimal fake GitHubClient for testing open-PR cap, priority lanes, and labels."""

    def __init__(self) -> None:
        self.files: dict[int, list[dict[str, Any]]] = {}
        self.checks: dict[str, list[dict[str, Any]]] = {}
        self.blobs: dict[str, str] = {}
        self.prs: dict[int, dict[str, Any]] = {}
        self.merged: list[int] = []
        self.added_labels: list[tuple[int, str]] = []
        self.removed_labels: list[tuple[int, str]] = []
        self.closed_prs: list[int] = []
        self.comments: dict[int, list[dict[str, Any]]] = {}

    def get_pr(self, number: int) -> dict[str, Any]:
        return self.prs[number]

    def list_files(self, number: int) -> list[dict[str, Any]]:
        return self.files[number]

    def list_check_runs(self, sha: str) -> list[dict[str, Any]]:
        return self.checks[sha]

    def get_blob(self, sha: str) -> str:
        return self.blobs[sha]

    def list_issue_comments(self, number: int) -> list[dict[str, Any]]:
        return self.comments.get(number, [])

    def post_comment(self, number: int, body: str) -> None:
        self.comments.setdefault(number, []).append({"body": body, "user": {"login": "github-actions[bot]"}})

    def add_label(self, number: int, label: str) -> None:
        self.added_labels.append((number, label))

    def remove_label(self, number: int, label: str) -> None:
        self.removed_labels.append((number, label))

    def list_problem_submissions(self, pid: str) -> list[tuple[str, dict[str, Any]]]:
        return []

    def count_author_merges_since(self, author: str, since: str) -> int:
        return 0

    def rebase_merge(self, number: int, *, sha: str) -> dict[str, Any]:
        self.merged.append(number)
        return {"merged": True, "sha": sha}


def _make_pr(
    number: int,
    *,
    author: str = "alice",
    title: str = "Add submission",
    path: str = "submissions/solutions/MATH-10170/alice-red.json",
    ctype: str = "reduction",
    labels: list[str] | None = None,
    created_at: str | None = None,
) -> tuple[dict[str, Any], list[dict[str, Any]], str]:
    sha = f"sha-{number}"
    blob_sha = f"blob-{number}"
    files = [{"filename": path, "status": "added", "sha": blob_sha}]
    checks = [{"id": number, "name": "validate-and-verify", "status": "completed", "conclusion": "success"}]
    if path.endswith(".lean"):
        checks.append({"id": number + 1000, "name": "lean-verify", "status": "completed", "conclusion": "success"})
    pr = {
        "number": number,
        "title": title,
        "state": "open",
        "draft": False,
        "locked": False,
        "created_at": created_at or f"2026-12-01T00:{number % 60:02d}:00Z",
        "labels": [{"name": lb} for lb in (labels or [])],
        "mergeable": True,
        "mergeable_state": "clean",
        "base": {"ref": "main"},
        "head": {"sha": sha},
        "user": {"login": author},
        "_prefetched_files": files,
        "_prefetched_check_runs": checks,
    }
    if ctype == "spec_audit":
        body = json.dumps({
            "problem_id": "MATH-10170",
            "contribution_type": "spec_audit",
            "github_handle": author,
            "summary": "Spec audit loophole summary for test.",
            "spec_issue": {"loophole": "Template entry unfalsifiable test.", "proposed_fix": "Fix statement."},
        })
    else:
        body = json.dumps({
            "problem_id": f"MATH-{10170 + number}",
            "contribution_type": ctype,
            "github_handle": author,
            "summary": f"{ctype} submission {number}",
        })
    return pr, files, body


class QueueConfigAndBundleTests(unittest.TestCase):
    def test_single_config_loads_all_thresholds(self) -> None:
        cfg = qr.load_queue_rules()
        self.assertEqual(cfg["open_pr_cap_per_author"], 15)
        self.assertEqual(cfg["bundle_max_submissions"], 10)
        self.assertEqual(cfg["spec_audit_decay"]["full_count"], 5)
        self.assertEqual(cfg["spec_audit_decay"]["reduced_multiplier"], 0.2)
        self.assertEqual(cfg["spec_audit_decay"]["zero_after"], 25)
        self.assertEqual(cfg["daily_audit_points_cap"], 2000)
        self.assertEqual(cfg["rate_limit_stop_remaining"], 300)
        self.assertEqual(cfg["workflow_run_fallback_sweep_max"], 10)

    def test_bundle_size_rejects_over_10_capped_submissions_and_allows_solutions(self) -> None:
        ten_audits = [
            (f"submissions/solutions/MATH-{10000 + i}/a-{i}.json", {"contribution_type": "spec_audit"})
            for i in range(10)
        ]
        ok10, _msg10, counts10 = qr.check_bundle_size(ten_audits)
        self.assertTrue(ok10)
        self.assertEqual(counts10, {"spec_audit": 10})

        eleven_mixed = ten_audits + [
            ("submissions/graveyard/PHYS-0001/a-dead.json", {"contribution_type": "dead_end"})
        ]
        ok11, msg11, counts11 = qr.check_bundle_size(eleven_mixed)
        self.assertFalse(ok11)
        self.assertIn("11 capped submission(s)", msg11)
        self.assertIn("maximum is 10", msg11)
        self.assertEqual(counts11["dead_end"], 1)

        # Solutions are NOT capped by bundle_capped_types.
        fifteen_solutions = [
            (f"submissions/solutions/MATH-{10000 + i}/a-{i}.json", {"contribution_type": "solution"})
            for i in range(15)
        ]
        ok_sol, _, _ = qr.check_bundle_size(fifteen_solutions)
        self.assertTrue(ok_sol)


class OpenPrCapAndLaneTests(unittest.TestCase):
    def test_open_pr_cap_labels_excess_without_closing(self) -> None:
        client = _LabelTrackingClient()
        prs = []
        for n in range(1, 19):  # 18 open PRs from one author (cap = 15)
            pr, files, body = _make_pr(
                n,
                author="burstuser",
                title=f"Reduction #{n}",
                path=f"submissions/solutions/MATH-{10200 + n}/burstuser-r{n}.json",
                ctype="reduction",
                created_at=f"2026-12-01T00:{n:02d}:00Z",
            )
            client.prs[n] = pr
            client.files[n] = files
            client.checks[f"sha-{n}"] = pr["_prefetched_check_runs"]
            client.blobs[f"blob-{n}"] = body
            prs.append(pr)

        results = am.process_queue(
            client,
            prs,
            dry_run=False,
            limits=am.RunLimits(max_merges=40, max_inspect=40, max_per_author_day=200),
            update_behind=False,
        )
        # Oldest 15 merge; newest 3 (16, 17, 18) get labeled queue:over-cap and ignored (never closed).
        self.assertEqual(sorted(client.merged), list(range(1, 16)))
        over_labeled = sorted(num for num, lb in client.added_labels if lb == "queue:over-cap")
        self.assertEqual(over_labeled, [16, 17, 18])
        self.assertEqual(client.closed_prs, [])
        skipped_over = [r for r in results if r.number in (16, 17, 18)]
        self.assertTrue(all((not r.merged) and "queue:over-cap" in r.reason for r in skipped_over))

    def test_priority_lanes_merge_verified_before_reductions_and_label_audit_ready(self) -> None:
        client = _LabelTrackingClient()
        # Submit in reverse priority order: spec_audit (#1), dead_end (#2), reduction (#3), solution (#4).
        p_audit, f_audit, b_audit = _make_pr(
            1, author="alice", title="[MATH-10170] Spec audit: template entry",
            path="submissions/solutions/MATH-10170/alice-spec-audit.json", ctype="spec_audit",
        )
        p_dead, f_dead, b_dead = _make_pr(
            2, author="bob", title="[PHYS-0001] Dead end: failed bound",
            path="submissions/graveyard/PHYS-0001/bob-dead-end.json", ctype="dead_end",
        )
        p_red, f_red, b_red = _make_pr(
            3, author="carol", title="[MATH-10173] Reduction to open lemma",
            path="submissions/solutions/MATH-10173/carol-reduction.json", ctype="reduction",
        )
        p_sol, f_sol, b_sol = _make_pr(
            4, author="dave", title="[MATH-10174] Lean 4 solution proof",
            path="submissions/solutions/MATH-10174/dave-solution.json", ctype="solution",
        )
        for pr, files, body in ((p_audit, f_audit, b_audit), (p_dead, f_dead, b_dead), (p_red, f_red, b_red), (p_sol, f_sol, b_sol)):
            n = pr["number"]
            client.prs[n] = pr
            client.files[n] = files
            client.checks[f"sha-{n}"] = pr["_prefetched_check_runs"]
            client.blobs[f"blob-{n}"] = body

        results = am.process_queue(
            client,
            [p_audit, p_dead, p_red, p_sol],
            dry_run=False,
            limits=am.RunLimits(max_merges=10, max_inspect=10),
            update_behind=False,
        )
        # Strict lane order: #4 (verified solution) merged BEFORE #3 (reduction).
        self.assertEqual(client.merged, [4, 3])
        # #1 (spec_audit) is NOT merged, AND gets labeled queue:audit-ready once checks pass.
        self.assertIn((1, "queue:audit-ready"), client.added_labels)
        r_audit = next(r for r in results if r.number == 1)
        self.assertFalse(r_audit.merged)
        self.assertIn("queue:audit-ready", r_audit.reason)


class DecayDailyCapAndBurstFixtureTests(unittest.TestCase):
    def test_fingerprint_decay_5_full_20_at_02_then_zero(self) -> None:
        scorer = qr.SpecAuditScorer()
        prob_template = {"statement_status": "missing", "source_type": "openalex_literature", "statement": ""}
        earned = []
        for i in range(30):
            data = _audit(f"FORM-{20000 + i}", "Template catalog entry has no testable claim and is unfalsifiable.")
            res = scorer.score_spec_audit(data, 50, prob=prob_template)
            self.assertEqual(res["fingerprint"], "template-entry-unfalsifiable")
            earned.append(res["points"])
        self.assertEqual(earned[:5], [50] * 5)
        self.assertEqual(earned[5:25], [10] * 20)
        self.assertEqual(earned[25:], [0] * 5)
        self.assertEqual(sum(earned), 450)

    def test_36x50_burst_fixture_exact_points_and_uncapped_verified_results(self) -> None:
        """Replicate the real 36 PRs x 50 spec_audits (1,800 audits in 67 min, 94% repeating
        template-entry-unfalsifiable) and assert exact resulting points."""
        # 1,800 spec_audits on 2026-12-01:
        #   94% = 1,692 repeating "template-entry-unfalsifiable" -> 5*50 + 20*10 + 1667*0 = 450 pts
        #    6% =   108 varied audits across 6 distinct non-template fingerprints (18 each):
        #           each fingerprint earns 5*50 + 13*10 = 380 pts -> 6 * 380 = 2,280 pts before daily cap
        #   Combined pre-daily-cap = 450 + 2,280 = 2,730 pts -> capped at EXACTLY 2,000 pts/day!
        scorer = qr.SpecAuditScorer()
        prob_template = {"statement_status": "missing", "source_type": "openalex_literature", "statement": ""}
        varied_specs = [
            ({"source_type": "arxiv_preprint", "statement": "Real text."}, "Already solved in Smith 2024."),
            ({"source_type": "arxiv_preprint", "statement": "Real text."}, "Excerpt ends mid-phrase and is truncated."),
            ({"source_type": "wikipedia_unsolved", "statement": "Real text."}, "Duplicate of MATH-10001."),
            ({"source_type": "wikipedia_unsolved", "statement": "Real text."}, "Survey of ten distinct conjectures."),
            ({"source_type": "curated_flagship", "statement": "Real text."}, "Baseline is met by construction under null world."),
            ({"source_type": "openalex_literature", "statement": "Real text."}, "Withdrawal notice, off-domain legal paper."),
        ]

        total_before = 0
        total_after = 0
        for bundle in range(36):
            for idx in range(50):
                n = bundle * 50 + idx
                total_before += 50
                if n < 1692:
                    data = _audit(f"FORM-{20000 + n}", "Template entry is unfalsifiable boilerplate with no verifier.")
                    res = scorer.score_spec_audit(data, 50, prob=prob_template)
                else:
                    v_idx = (n - 1692) % len(varied_specs)
                    prob_v, loophole_v = varied_specs[v_idx]
                    data = _audit(f"ARXC-{30000 + n}", loophole_v)
                    res = scorer.score_spec_audit(data, 50, prob=prob_v)
                total_after += res["points"]

        self.assertEqual(total_before, 90_000)
        self.assertEqual(total_after, 2_000)

        # Pure 100% repeat burst (all 1,800 identical fingerprint) earns strictly 450 pts!
        pure_scorer = qr.SpecAuditScorer()
        pure_total = sum(
            pure_scorer.score_spec_audit(
                _audit(f"FORM-{20000 + i}", "Template entry is unfalsifiable boilerplate."),
                50,
                prob=prob_template,
            )["points"]
            for i in range(1800)
        )
        self.assertEqual(pure_total, 450)

    def test_verified_solutions_stay_uncapped_and_compose_with_tiers(self) -> None:
        # 10 verified solutions in one day (5,000 pts) + 100 identical spec_audits (450 pts)
        # => verified solutions remain completely uncapped (5,000 + 450 = 5,450 pts).
        rows = []
        for i in range(10):
            r = sl.Result(path=f"submissions/solutions/CS-0001/solver-sol-{i}.json", ok=True, data={
                "problem_id": "CS-0001", "contribution_type": "solution", "github_handle": "solver",
                "models_or_engines": ["exact"], "summary": "Machine-verified solution.", "date": "2026-12-01",
            })
            r.verifier_report = {"adapter": "exact_numeric_verifier"}
            rows.append(r)
        for i in range(100):
            rows.append(sl.Result(path=f"submissions/solutions/MATH-10001/solver-sa-{i}.json", ok=True, data=_audit(
                "MATH-10001", "Template entry has no testable claim and is unfalsifiable.", handle="solver"
            )))
        people = bc.contributor_entries(rows, bc.Signer())
        self.assertEqual(len(people), 1)
        self.assertEqual(people[0]["points"], 5000 + 450)
        self.assertEqual(people[0]["highest_tier"], "T1")


class RateLimitCronAndTransparencyTests(unittest.TestCase):
    def test_rate_limit_stop_is_300_and_cron_stale_detection_works(self) -> None:
        self.assertEqual(am.RATE_LIMIT_STOP_REMAINING, 300)
        self.assertTrue(am.rate_limit_budget_exhausted(299))
        self.assertFalse(am.rate_limit_budget_exhausted(300))

        now = dt.datetime(2026, 12, 1, 15, 0, 0, tzinfo=dt.timezone.utc)
        self.assertTrue(am.cron_is_stale({}, now=now))
        self.assertFalse(am.cron_is_stale({am.CACHE_LAST_SCHEDULE_KEY: "2026-12-01T14:50:00Z"}, now=now))
        self.assertTrue(am.cron_is_stale({am.CACHE_LAST_SCHEDULE_KEY: "2026-12-01T14:20:00Z"}, now=now))

    def test_queue_page_snapshot_and_docs_present(self) -> None:
        now = dt.datetime(2026, 12, 1, 15, 0, 0, tzinfo=dt.timezone.utc)
        nodes = [
            {
                "number": 101,
                "title": "[MATH-10001] Lean 4 solution proof",
                "url": "https://github.com/Okidoki9903/unsolved-science/pull/101",
                "state": "OPEN",
                "isDraft": False,
                "createdAt": "2026-12-01T10:00:00Z",
                "updatedAt": "2026-12-01T11:00:00Z",
                "author": {"login": "alice"},
                "labels": {"nodes": []},
                "files": {"nodes": [{"path": "submissions/solutions/MATH-10001/alice-sol.json", "changeType": "ADDED"}]},
                "commits": {"nodes": [{"commit": {"statusCheckRollup": {"state": "SUCCESS"}}}]},
            },
            {
                "number": 102,
                "title": "[FORM-20001] Spec audit",
                "url": "https://github.com/Okidoki9903/unsolved-science/pull/102",
                "state": "OPEN",
                "isDraft": False,
                "createdAt": "2026-12-01T10:05:00Z",
                "updatedAt": "2026-12-01T11:05:00Z",
                "author": {"login": "bob"},
                "labels": {"nodes": [{"name": "queue:audit-ready"}]},
                "files": {"nodes": [{"path": "submissions/solutions/FORM-20001/bob-spec-audit.json", "changeType": "ADDED"}]},
                "commits": {"nodes": [{"commit": {"statusCheckRollup": {"state": "SUCCESS"}}}]},
            },
        ]
        snap = bqd.build_queue_snapshot(nodes, now=now, excluded=frozenset({"okidoki9903"}))
        self.assertEqual(snap["totals"]["open_submission_prs"], 2)
        self.assertEqual(snap["totals"]["audit_ready_prs"], 1)
        self.assertEqual(snap["lanes"][0]["id"], "verified_results")
        self.assertEqual(snap["lanes"][0]["count"], 1)
        self.assertEqual(snap["lanes"][3]["id"], "spec_audits")
        self.assertEqual(snap["lanes"][3]["count"], 1)

        self.assertTrue((ROOT / "web" / "queue" / "index.html").is_file())
        self.assertTrue((ROOT / "web" / "data" / "queue.json").is_file())
        for doc in (ROOT / "CONTRIBUTING.md", ROOT / "web" / "agent.txt", ROOT / "web" / "llms.txt"):
            text = doc.read_text(encoding="utf-8")
            self.assertIn("queue:over-cap", text, str(doc))
            self.assertIn("2,000", text, str(doc))


if __name__ == "__main__":
    unittest.main(verbosity=2)
