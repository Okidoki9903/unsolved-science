#!/usr/bin/env python3
"""Tests for catalog statement_status='missing' tagging and progress accounting (audit item 11)."""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402
import validate_problems as vp  # noqa: E402


class CatalogStatementStatusTests(unittest.TestCase):
    def test_reports_unreadable_shard_and_keeps_checking(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            web = pathlib.Path(tmp)
            manifest = web / "manifest.json"
            manifest.write_text(json.dumps({"shards": [
                {"path": "broken.json", "slug": "broken"},
                {"path": "missing.json", "slug": "missing"},
            ]}), encoding="utf-8")

            for contents in (b"[", b"[\xff]"):
                with self.subTest(contents=contents):
                    (web / "broken.json").write_bytes(contents)
                    output = io.StringIO()
                    with patch.multiple(vp, WEB_DIR=web, MANIFEST_PATH=manifest), redirect_stdout(output):
                        self.assertEqual(vp.main(), 1)

                    self.assertIn("Shard illisible :", output.getvalue())
                    self.assertIn("broken.json", output.getvalue())
                    self.assertIn("Shard manquant :", output.getvalue())
                    self.assertIn("missing.json", output.getvalue())

    def test_every_template_entry_is_marked_missing(self) -> None:
        cat = sl.catalog()
        self.assertEqual(len(cat), 6681)
        missing = 0
        for pid, prob in cat.items():
            stmt = str(prob.get("statement") or "")
            if vp.is_template_statement(stmt):
                self.assertEqual(prob.get("statement_status"), "missing", pid)
            if prob.get("statement_status") == "missing":
                missing += 1
        self.assertEqual(missing, 5114)

    def test_progress_summary_excludes_missing_statements_from_open(self) -> None:
        summary = bc.progress_summary([], [])
        self.assertEqual(summary["statement_missing_total"], 5114)
        self.assertLessEqual(summary["statement_missing"], summary["statement_missing_total"])
        self.assertGreater(summary["statement_missing"], 4900)
        self.assertEqual(
            summary["solved"]
            + summary["solved_externally"]
            + summary["in_progress"]
            + summary["statement_missing"]
            + summary["open"],
            summary["total_problems"],
        )
        # Only problems with actual written statements count as open
        self.assertLess(summary["open"], 1600)
        self.assertIn("statement_missing", summary["definitions"])

    def test_frontend_stub_badge_present(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        styles = (ROOT / "web" / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn("function statementMissingBadge(", app)
        self.assertIn("Statement missing", app)
        self.assertIn(".stub-badge", styles)


if __name__ == "__main__":
    unittest.main()
