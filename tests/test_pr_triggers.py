#!/usr/bin/env python3
"""Tests verifying every submission PR triggers validate-and-verify (Block 6)."""
from __future__ import annotations

import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
VERIFY_WF = ROOT / ".github" / "workflows" / "verify-pr.yml"
FIRST_TIME_DOC = ROOT / "docs" / "first-time-ci-approval.md"


class PrTriggerTests(unittest.TestCase):
    def test_verify_pr_has_no_path_filter_and_includes_ready_for_review(self) -> None:
        text = VERIFY_WF.read_text(encoding="utf-8")
        # Extract on: block up to permissions:
        on_block = text.split("permissions:", 1)[0]
        self.assertIn("pull_request:", on_block)
        self.assertIn("ready_for_review", on_block)
        self.assertNotIn("paths:", on_block, "verify-pr.yml must not filter paths so every submission PR runs")
        self.assertNotIn("paths-ignore:", on_block)
        self.assertNotIn("pull_request_target", on_block)

    def test_verify_pr_permissions_remain_read_only(self) -> None:
        text = VERIFY_WF.read_text(encoding="utf-8")
        self.assertRegex(text, re.compile(r"permissions:\s*\n\s*contents:\s*read"))

    def test_first_time_contributor_approval_doc_exists(self) -> None:
        self.assertTrue(FIRST_TIME_DOC.is_file())
        doc = FIRST_TIME_DOC.read_text(encoding="utf-8")
        self.assertIn("action_required", doc)
        self.assertIn("FIRST_TIME_CONTRIBUTOR", doc)
        self.assertIn("Approve and run", doc)


if __name__ == "__main__":
    unittest.main(verbosity=2)
