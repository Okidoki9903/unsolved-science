#!/usr/bin/env python3
"""Tests for catalog statement_status='missing' tagging and progress accounting (audit item 11)."""
from __future__ import annotations

import pathlib
import sys
import unittest
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402
import validate_problems as vp  # noqa: E402


class CatalogStatementStatusTests(unittest.TestCase):
    def test_every_template_entry_is_marked_missing(self) -> None:
        for pid, prob in sl.catalog().items():
            stmt = str(prob.get("statement") or "")
            if vp.is_template_statement(stmt):
                self.assertEqual(prob.get("statement_status"), "missing", pid)

    def test_progress_summary_excludes_missing_statements_from_open(self) -> None:
        catalog = {
            "MATH-1": {"status": "open"},
            "MATH-2": {"status": "open", "statement_status": "missing"},
            "MATH-3": {"status": "resolved_elsewhere", "statement_status": "missing"},
        }
        with patch.object(sl, "catalog", return_value=catalog):
            summary = bc.progress_summary([], [])
        self.assertEqual(summary["statement_missing_total"], 2)
        self.assertEqual(summary["statement_missing"], 1)
        self.assertEqual(summary["solved_externally"], 1)
        self.assertEqual(
            summary["solved"]
            + summary["solved_externally"]
            + summary["in_progress"]
            + summary["statement_missing"]
            + summary["open"],
            summary["total_problems"],
        )
        # Only problems with actual written statements count as open
        self.assertEqual(summary["open"], 1)
        self.assertIn("statement_missing", summary["definitions"])

    def test_frontend_stub_badge_present(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        styles = (ROOT / "web" / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn("function statementMissingBadge(", app)
        self.assertIn("Statement missing", app)
        self.assertIn(".stub-badge", styles)


if __name__ == "__main__":
    unittest.main()
