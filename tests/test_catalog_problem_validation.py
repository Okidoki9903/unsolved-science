#!/usr/bin/env python3
"""Tests for validation of catalog problem records."""
from __future__ import annotations

import contextlib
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

import submission_lib as sl  # noqa: E402
import validate_problems as vp  # noqa: E402


class CatalogProblemValidationTests(unittest.TestCase):
    def test_non_object_problem_reports_shard_and_index(self) -> None:
        problem = sl.catalog()["CS-0001"]
        with tempfile.TemporaryDirectory() as tmp:
            web = pathlib.Path(tmp)
            manifest = web / "manifest.json"
            manifest.write_text(
                json.dumps({"shards": [{"slug": "formal", "path": "formal.json"}]}),
                encoding="utf-8",
            )
            (web / "formal.json").write_text(
                json.dumps([problem, None]), encoding="utf-8"
            )
            output = io.StringIO()
            with patch.multiple(vp, WEB_DIR=web, MANIFEST_PATH=manifest):
                with contextlib.redirect_stdout(output):
                    self.assertEqual(vp.main(), 1)
            self.assertIn("[<formal:1>]", output.getvalue())
            self.assertIn("objet JSON", output.getvalue())


if __name__ == "__main__":
    unittest.main()
