#!/usr/bin/env python3
"""Tests for catalog statement_status='missing' tagging and progress accounting (audit item 11)."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402
import validate_problems as vp  # noqa: E402


class CatalogStatementStatusTests(unittest.TestCase):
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

    def test_catalog_validator_checks_statement_text(self) -> None:
        problem = sl.catalog()["CS-0001"]
        subfield = {key: problem[key] for key in ("domain", "field", "subfield")}
        subfield["id"] = problem["scinet_subfield_id"]

        with tempfile.TemporaryDirectory() as tmp:
            web_dir = pathlib.Path(tmp)
            subfields_path = web_dir / "subfields.json"
            manifest_path = web_dir / "catalog_manifest.json"
            shard_path = web_dir / "test.json"
            subfields_path.write_text(json.dumps([subfield]), encoding="utf-8")
            manifest_path.write_text(json.dumps({"shards": [{"slug": "test", "path": "test.json"}]}), encoding="utf-8")
            with mock.patch.multiple(vp, WEB_DIR=web_dir, SUBFIELDS_PATH=subfields_path, MANIFEST_PATH=manifest_path):
                for statement in ("", " \n\t", None, ["list"]):
                    with self.subTest(statement=statement), contextlib.redirect_stdout(io.StringIO()) as output:
                        shard_path.write_text(json.dumps([dict(problem, statement=statement)]), encoding="utf-8")
                        self.assertEqual(vp.main(), 1, output.getvalue())
                        self.assertIn("[CS-0001] Énoncé", output.getvalue())

                stub = dict(problem, statement="", statement_status="missing")
                shard_path.write_text(json.dumps([stub]), encoding="utf-8")
                with contextlib.redirect_stdout(io.StringIO()) as output:
                    self.assertEqual(vp.main(), 0, output.getvalue())
                    self.assertIn("0 avec énoncé, 1 statement_status=missing", output.getvalue())


if __name__ == "__main__":
    unittest.main()
