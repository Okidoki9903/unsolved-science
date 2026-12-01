#!/usr/bin/env python3
"""Unit tests ensuring submission PRs cannot modify files under web/data/ (Block 7)."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import auto_merge_submissions as am  # noqa: E402
import verify_submissions as vs  # noqa: E402


class SubmissionWebDataGuardTests(unittest.TestCase):
    def test_submission_pr_editing_milestones_json_fails(self) -> None:
        changed = [
            "submissions/solutions/MATH-10001/alice-spec-audit.json",
            "web/data/milestones.json",
        ]
        res = vs.check_no_web_data_in_submission_pr(changed)
        self.assertEqual(len(res), 1)
        self.assertFalse(res[0].ok)
        self.assertEqual(res[0].path, "web/data/milestones.json")
        self.assertIn("must not modify", res[0].errors[0])

    def test_submission_pr_editing_verified_json_fails(self) -> None:
        changed = [
            "submissions/solutions/CS-0001/alice-m1.json",
            "web/data/verified.json",
        ]
        res = vs.check_no_web_data_in_submission_pr(changed)
        self.assertEqual(len(res), 1)
        self.assertFalse(res[0].ok)
        self.assertEqual(res[0].path, "web/data/verified.json")
        self.assertIn("web/data/", res[0].errors[0])

    def test_submission_only_pr_passes(self) -> None:
        changed = [
            "submissions/solutions/CS-0001/alice-m1.json",
            "submissions/solutions/CS-0001/artifacts/proof.lean",
        ]
        self.assertEqual(vs.check_no_web_data_in_submission_pr(changed), [])

    def test_maintainer_catalog_pr_without_submissions_passes(self) -> None:
        changed = [
            "web/data/milestones.json",
            "web/data/verified.json",
        ]
        self.assertEqual(vs.check_no_web_data_in_submission_pr(changed), [])

    def test_automerge_rejects_web_data_paths(self) -> None:
        files = [
            {"filename": "submissions/solutions/CS-0001/alice-m1.json", "status": "added"},
            {"filename": "web/data/verified.json", "status": "modified"},
        ]
        dec = am.evaluate_files(files)
        self.assertFalse(dec)


if __name__ == "__main__":
    unittest.main(verbosity=2)
