#!/usr/bin/env python3
"""Tests for site regeneration pipeline (generated_at, deploy.yml trigger, unlabeled audit, key cards)."""
from __future__ import annotations

import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "tools"))

import audit_unlabeled_verified as auv  # noqa: E402
import build_community as bc  # noqa: E402

ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
ISO_UTC_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")


class SiteRegenPipelineTests(unittest.TestCase):
    def test_end_to_end_restores_old_and_missing_outputs_on_error(self):
        import e2e_submission_pipeline as e2e
        with tempfile.TemporaryDirectory() as td:
            before = pathlib.Path(td) / "original.json"
            absent = pathlib.Path(td) / "deploy-only.json"
            before.write_bytes(b"{}\r\n")

            def interrupt():
                before.write_bytes(b"changed")
                absent.write_bytes(b"generated")
                raise RuntimeError("simulated interrupted build")

            with (mock.patch.object(e2e, "FEEDS", [before, absent]),
                  mock.patch.object(e2e, "exercise", side_effect=interrupt)):
                with self.assertRaisesRegex(RuntimeError, "interrupted build"):
                    e2e.main()
            self.assertEqual(before.read_bytes(), b"{}\r\n")
            self.assertFalse(absent.exists())

    def test_pinned_export_timestamps_and_lf_bytes(self):
        stamp = "2026-12-10T02:30:00Z"
        with mock.patch.dict(os.environ, {"UNSOLVED_BUILD_TIMESTAMP": stamp}):
            self.assertEqual(bc._utc_today_iso(), stamp[:10])
            self.assertEqual(bc.catalog_notes()["generated_at"], stamp)
            self.assertEqual(bc.wetlab_export([])["generated_at"], stamp)
        with tempfile.TemporaryDirectory() as td:
            path = pathlib.Path(td) / "data.json"
            path.write_bytes(b"{}\r\n")
            self.assertTrue(bc.write_if_changed(path, {}))
            self.assertEqual(path.read_bytes(), b"{}\n")
            self.assertFalse(bc.write_if_changed(path, {}))

    def test_verified_showcase_emits_fresh_generated_at_and_keeps_key_cards_consistent(self) -> None:
        clean_env = {k: v for k, v in os.environ.items() if k != "UNSOLVED_BUILD_TIMESTAMP"}
        with mock.patch.dict(os.environ, clean_env, clear=True):
            vf = bc.verified_showcase()
            vf2 = bc.verified_showcase()
        self.assertRegex(vf.get("generated_at", ""), ISO_DATE_RE)
        self.assertEqual(vf["generated_at"], vf2["generated_at"])
        self.assertEqual(vf.get("latest_submission_date"), vf.get("updated_at"))

        with mock.patch.dict(os.environ, {"UNSOLVED_BUILD_TIMESTAMP": "2026-12-10T02:30:00Z"}):
            vf_deploy = bc.verified_showcase()
        self.assertRegex(vf_deploy.get("generated_at", ""), ISO_UTC_RE)
        self.assertEqual(vf_deploy["generated_at"], "2026-12-10T02:30:00Z")

        by_pid: dict[str, list[dict]] = {}
        for e in vf["entries"]:
            by_pid.setdefault(e["problem_id"], []).append(e)

        # FORM-21939: remains new_result
        self.assertIn("FORM-21939", by_pid)
        self.assertTrue(any(e["novelty_class"] == "new_result" for e in by_pid["FORM-21939"]))

        # FORM-21075: remains special_case, machine-checked Lean 4
        self.assertIn("FORM-21075", by_pid)
        self.assertTrue(
            any(e["kind"] == "lean4" and e["novelty_class"] == "special_case" for e in by_pid["FORM-21075"])
        )

        # ARXC-30050: present as machine-checked Lean 4 (not dropped during regen)
        self.assertIn("ARXC-30050", by_pid)
        self.assertTrue(any(e["kind"] == "lean4" for e in by_pid["ARXC-30050"]))

    def test_audit_unlabeled_verified_reports_arxc_30050_and_supports_fail_gate(self) -> None:
        report = auv.collect_audit(check_cards=["ARXC-30050", "FORM-21075", "FORM-21939"])
        self.assertEqual(report["missing_cards"], [])
        self.assertGreater(report["unlabeled_count"], 0)
        unlabeled_pids = {e["problem_id"] for e in report["unlabeled_entries"]}
        self.assertIn("ARXC-30050", unlabeled_pids)

        # CLI --fail-on-unlabeled returns exit 1 while unlabeled entries remain
        proc = subprocess.run(
            [sys.executable, "scripts/audit_unlabeled_verified.py", "--fail-on-unlabeled"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 1)

        # CLI --draft-overlay emits valid JSON skeletons
        draft_proc = subprocess.run(
            [sys.executable, "scripts/audit_unlabeled_verified.py", "--draft-overlay"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        draft = json.loads(draft_proc.stdout)
        self.assertEqual(len(draft["overrides_draft"]), report["unlabeled_count"])

    def test_deploy_workflow_rebuilds_on_submission_merges_with_guards(self) -> None:
        wf = (ROOT / ".github" / "workflows" / "deploy.yml").read_text(encoding="utf-8")
        self.assertNotIn("paths-ignore", wf, "deploy.yml must not ignore submissions/** merges on main")
        self.assertIn("timeout-minutes:", wf)
        self.assertIn("concurrency:", wf)
        self.assertIn("python scripts/build_community.py --strict", wf)
        self.assertIn("python scripts/audit_unlabeled_verified.py --summary", wf)


if __name__ == "__main__":
    unittest.main(verbosity=2)
