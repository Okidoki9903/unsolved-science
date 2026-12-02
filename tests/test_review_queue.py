#!/usr/bin/env python3
"""Tests for the flag-only /verified review queue and Sample A triage (audit item 9)."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import flag_verified_review_queue as rq  # noqa: E402
import submission_lib as sl  # noqa: E402

QUEUE_PATH = ROOT / "audits" / "2026-11-30-verified-review-queue.json"


class ReviewQueueTests(unittest.TestCase):
    def test_short_lean_and_broad_claim_flagged(self) -> None:
        entry = {
            "problem_id": "ARXM-99999",
            "submission_path": "submissions/solutions/ARXM-99999/test.json",
            "proof_path": "submissions/solutions/ARXM-99999/artifacts/Test.lean",
            "kind": "lean4",
            "contribution_type": "solution",
            "summary": "Answers Conjecture 1 and gives a complete classification of all cases.",
        }
        rec = rq.evaluate_entry(entry, lean_lines=30, theorems=["aux1", "aux2"], triage_status=None)
        self.assertIsNotNone(rec)
        assert rec is not None
        self.assertIn("short_lean_file", rec["flags"])
        self.assertIn("broad_summary_claim", rec["flags"])
        self.assertNotIn("known_result_keyword", rec["flags"])
        self.assertFalse(rec["already_triaged"])

    def test_known_result_keyword_flagged(self) -> None:
        entry = {
            "problem_id": "FORM-99999",
            "submission_path": "submissions/solutions/FORM-99999/test.json",
            "proof_path": "submissions/solutions/FORM-99999/artifacts/Test.lean",
            "kind": "lean4",
            "contribution_type": "solution",
            "summary": "Formalization of the published theorem from prior literature; the result is not new.",
        }
        rec = rq.evaluate_entry(
            entry,
            lean_lines=400,
            theorems=[f"t{i}" for i in range(20)],
            triage_status="formalized_known_result",
        )
        self.assertIsNotNone(rec)
        assert rec is not None
        self.assertEqual(rec["flags"], ["known_result_keyword"])
        self.assertTrue(rec["already_triaged"])
        self.assertEqual(rec["triage_status"], "formalized_known_result")

    def test_substantial_neutral_lean_entry_not_flagged(self) -> None:
        entry = {
            "problem_id": "MATH-99999",
            "submission_path": "submissions/solutions/MATH-99999/test.json",
            "proof_path": "submissions/solutions/MATH-99999/artifacts/Test.lean",
            "kind": "lean4",
            "contribution_type": "milestone",
            "summary": "Formalizes the base inequality and auxiliary spectral estimates for the operator.",
        }
        rec = rq.evaluate_entry(
            entry,
            lean_lines=250,
            theorems=[f"t{i}" for i in range(12)],
            triage_status=None,
        )
        self.assertIsNone(rec)

    def test_scan_is_read_only_and_matches_committed_queue_schema(self) -> None:
        self.assertTrue(QUEUE_PATH.is_file(), f"Missing {QUEUE_PATH}")
        committed = json.loads(QUEUE_PATH.read_text(encoding="utf-8"))
        self.assertEqual(committed["generated_from"], "scripts/flag_verified_review_queue.py")
        self.assertIn("never auto-relabels", committed["policy"])

        live = rq.scan_verified_entries()
        self.assertGreater(live["counts"]["total_verified"], 0)
        self.assertEqual(
            live["counts"]["flagged_total"],
            live["counts"]["already_triaged"] + live["counts"]["unreviewed_flagged"],
        )
        self.assertEqual(len(live["queue"]), live["counts"]["flagged_total"])
        for item in live["queue"]:
            self.assertTrue(item["flags"])
            self.assertTrue(item["reasons"])
            self.assertTrue((ROOT / item["submission_path"]).is_file())

    def test_scan_counts_maintainer_novelty_override_as_triaged(self) -> None:
        cases = {
            "reviewed.json": ({}, {"class": "assumed_core_step"}, "assumed_core_step"),
            "inline.json": (
                {"triage": {"status": "partial_progress"}},
                {"class": "special_case"},
                "partial_progress",
            ),
            "unlabeled.json": ({}, {"class": "unlabeled"}, None),
            "self_labeled.json": ({"novelty": {"class": "special_case"}}, {}, None),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            entries = []
            overrides = []
            for path, (submission, override, _) in cases.items():
                (root / path).write_text(json.dumps(submission), encoding="utf-8")
                entries.append({"submission_path": path, "summary": "Checks a published result."})
                if override:
                    overrides.append({"submission_path": path, **override})
            overlay = root / "novelty_overrides.json"
            overlay.write_text(json.dumps({"overrides": overrides}), encoding="utf-8")

            with (
                mock.patch.object(rq, "ROOT", root),
                mock.patch.object(sl, "NOVELTY_OVERRIDES_PATH", overlay),
                mock.patch.object(rq.bc, "verified_showcase", return_value={"entries": entries}),
            ):
                result = rq.scan_verified_entries()

        self.assertEqual(result["counts"]["already_triaged"], 2)
        self.assertEqual(result["counts"]["unreviewed_flagged"], 2)
        self.assertEqual(
            {item["submission_path"]: item["triage_status"] for item in result["queue"]},
            {path: expected for path, (_, _, expected) in cases.items()},
        )

    def test_triaged_submissions_validate_against_schema(self) -> None:
        schema = sl.load_schema("submission.schema.json")
        triaged = 0
        for p in sl.all_submission_files():
            data = json.loads(p.read_text(encoding="utf-8"))
            if isinstance(data, dict) and "triage" in data:
                triaged += 1
                errs = sl.validate_schema(data, schema)
                self.assertEqual(errs, [], f"{p}: {errs}")
        # At least 28: HLTH-0001 from Phase 1 + 27 Sample A entries from Phase 2.2
        self.assertGreaterEqual(triaged, 28)


if __name__ == "__main__":
    unittest.main()
