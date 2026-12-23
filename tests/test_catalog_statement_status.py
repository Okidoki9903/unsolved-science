#!/usr/bin/env python3
"""Tests for catalog statement_status='missing' tagging and progress accounting (audit item 11)."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402
import validate_problems as vp  # noqa: E402


class CatalogStatementStatusTests(unittest.TestCase):
    def test_every_template_entry_is_marked_missing(self) -> None:
        cat = sl.catalog()
        manifest = json.loads((ROOT / "web/data/catalog_manifest.json").read_text(encoding="utf-8"))
        self.assertTrue(cat)
        self.assertEqual(len(cat), manifest["total_problems"])
        self.assertEqual(len(cat), sum(shard["count"] for shard in manifest["shards"]))
        self.assertEqual(len(cat), sum(manifest["by_source"].values()))
        for pid, prob in cat.items():
            stmt = str(prob.get("statement") or "")
            if vp.is_template_statement(stmt):
                self.assertEqual(prob.get("statement_status"), "missing", pid)

    def test_progress_summary_excludes_missing_statements_from_open(self) -> None:
        summary = bc.progress_summary([], [])
        # With no submissions or dead ends, only external resolutions take
        # precedence over missing statements. Check both overlapping sets.
        cat = sl.catalog()
        missing = {pid for pid, p in cat.items() if p.get("statement_status") == "missing"}
        external = {pid for pid, p in cat.items() if p.get("status") == "resolved_elsewhere"
                    or (p.get("status") == "solved" and (p.get("resolution") or {}).get("type") == "external")}
        self.assertEqual(summary["total_problems"], len(cat))
        self.assertEqual(summary["statement_missing_total"], len(missing))
        self.assertEqual(summary["statement_missing"], len(missing - external))
        self.assertEqual(summary["solved_externally"], len(external))
        self.assertEqual(
            summary["solved"]
            + summary["solved_externally"]
            + summary["in_progress"]
            + summary["statement_missing"]
            + summary["open"],
            summary["total_problems"],
        )
        # Only problems with actual written statements count as open
        self.assertEqual(summary["open"], len(set(cat) - missing - external))
        self.assertIn("statement_missing", summary["definitions"])

    def test_frontend_stub_badge_present(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        styles = (ROOT / "web" / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn("function statementMissingBadge(", app)
        self.assertIn("Statement missing", app)
        self.assertIn(".stub-badge", styles)


if __name__ == "__main__":
    unittest.main()
