#!/usr/bin/env python3
"""Tests for folding merged spec audits back into the problem records (#4, #23)."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import fold_spec_audits as fa  # noqa: E402


def audit(pid: str, handle: str, date: str) -> dict:
    return {"problem_id": pid, "contribution_type": "spec_audit", "github_handle": handle, "date": date}


class CollectTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = pathlib.Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write(self, name: str, data: object) -> pathlib.Path:
        path = self.dir / name
        path.write_text(data if isinstance(data, str) else json.dumps(data), encoding="utf-8")
        return path

    def test_keeps_spec_audits_only_sorted_by_date(self) -> None:
        files = [
            self.write("b.json", audit("X-1", "bob", "2026-12-01")),
            self.write("a.json", audit("x-1", "alice", "2026-11-30")),
            self.write("s.json", {"problem_id": "X-1", "contribution_type": "solution", "github_handle": "carol", "date": "2026-11-29"}),
        ]
        got = fa.collect_audits(files)
        self.assertEqual([e["by"] for e in got["X-1"]], ["alice", "bob"])

    def test_malformed_files_are_skipped(self) -> None:
        files = [self.write("bad.json", "{not json"), self.write("nodate.json", audit("X-2", "dave", "")),
                 self.write("baddate.json", audit("X-3", "erin", "2026/12/01"))]
        self.assertEqual(fa.collect_audits(files), {})


class FoldTests(unittest.TestCase):
    INDEX = {"A": [{"path": "p", "by": "alice", "date": "2026-11-30"}]}

    def test_only_the_audit_list_changes(self) -> None:
        items = [{"id": "A", "status": "open", "spec_audit": "community_audit_needed"}]
        self.assertEqual(fa.fold(items, self.INDEX), 1)
        self.assertEqual(items[0], {"id": "A", "status": "open", "spec_audit": "community_audit_needed", "spec_audits": self.INDEX["A"]})

    def test_rerun_is_a_no_op_and_a_removed_audit_is_dropped(self) -> None:
        items = [{"id": "A"}, {"id": "B", "spec_audits": [{"path": "p", "by": "x", "date": "d"}]}]
        self.assertEqual(fa.fold(items, self.INDEX), 2)
        self.assertEqual(fa.fold(items, self.INDEX), 0)
        self.assertEqual(items[1], {"id": "B"})


if __name__ == "__main__":
    unittest.main()
