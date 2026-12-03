#!/usr/bin/env python3
"""Artifact path hygiene: root artifacts/ (and nearby mistakes) must be rejected with a git mv hint."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import submission_lib as sl  # noqa: E402


class DisallowedPathTests(unittest.TestCase):
    def test_root_and_nearby_mistakes_are_flagged(self) -> None:
        bad = [
            "artifacts/my-script.py",
            "artifacts/nested/proof.lean",
            "artifact/typo.py",
            "submissions/artifacts/my-script.py",
            "submissions/solutions/artifacts/my-script.py",
            "submissions/graveyard/artifacts/my-script.py",
            "submissions/graveyard/PHYS-0001/loose-script.py",
        ]
        for path in bad:
            self.assertTrue(sl.is_disallowed_artifact_path(path), path)

    def test_valid_submission_paths_are_allowed(self) -> None:
        good = [
            "submissions/solutions/PHYS-0001/alice-solution.json",
            "submissions/solutions/PHYS-0001/artifacts/my-script.py",
            "submissions/solutions/PHYS-0001/artifacts/alice-solution/Proof.lean",
            "submissions/graveyard/PHYS-0001/alice-dead-end.json",
            "submissions/graveyard/PHYS-0001/artifacts/my-script.py",
            "submissions/README.md",
            "formal/Proof.lean",
            "tools/unsolved.py",
            "verifiers/cs-0001-matmul-rank/verify.py",
        ]
        for path in good:
            self.assertFalse(sl.is_disallowed_artifact_path(path), path)


class ExpectedPathTests(unittest.TestCase):
    def test_single_graveyard_home_maps_root_artifact(self) -> None:
        files = [
            "artifacts/my-script.py",
            "submissions/graveyard/PHYS-0001/alice-dead-end.json",
        ]
        self.assertEqual(
            sl.expected_artifact_path("artifacts/my-script.py", sl.submission_homes(files)),
            "submissions/graveyard/PHYS-0001/artifacts/my-script.py",
        )

    def test_single_solutions_home_preserves_nested_suffix(self) -> None:
        files = [
            "artifacts/my-proof/Proof.lean",
            "submissions/solutions/CS-0001/alice-solution.json",
        ]
        self.assertEqual(
            sl.expected_artifact_path("artifacts/my-proof/Proof.lean", sl.submission_homes(files)),
            "submissions/solutions/CS-0001/artifacts/my-proof/Proof.lean",
        )

    def test_filename_id_disambiguates_two_homes(self) -> None:
        files = [
            "artifacts/helper-cs-0001.py",
            "submissions/solutions/CS-0001/alice-solution.json",
            "submissions/graveyard/PHYS-0001/alice-dead-end.json",
        ]
        self.assertEqual(
            sl.expected_artifact_path("artifacts/helper-cs-0001.py", sl.submission_homes(files)),
            "submissions/solutions/CS-0001/artifacts/helper-cs-0001.py",
        )

    def test_no_home_yields_both_templates(self) -> None:
        err = sl.artifact_layout_error("artifacts/my-script.py", None)
        self.assertIn("git mv artifacts/my-script.py submissions/solutions/<PROBLEM-ID>/artifacts/my-script.py", err)
        self.assertIn("git mv artifacts/my-script.py submissions/graveyard/<PROBLEM-ID>/artifacts/my-script.py", err)
        self.assertIn("top-level artifacts/ directory is not allowed", err)


class LayoutResultTests(unittest.TestCase):
    def test_pr_diff_emits_copy_pasteable_git_mv(self) -> None:
        results = sl.check_artifact_layout([
            "artifacts/my-script.py",
            "submissions/graveyard/PHYS-0001/alice-dead-end.json",
        ])
        self.assertEqual(len(results), 1)
        r = results[0]
        self.assertFalse(r.ok)
        self.assertEqual(r.path, "artifacts/my-script.py")
        self.assertEqual(r.contribution_type, "misplaced_artifact")
        self.assertEqual(len(r.errors), 1)
        err = r.errors[0]
        expected = "submissions/graveyard/PHYS-0001/artifacts/my-script.py"
        self.assertIn(expected, err)
        self.assertIn(
            f"mkdir -p submissions/graveyard/PHYS-0001/artifacts && git mv artifacts/my-script.py {expected}",
            err,
        )

    def test_correct_layout_is_silent(self) -> None:
        results = sl.check_artifact_layout([
            "submissions/graveyard/PHYS-0001/alice-dead-end.json",
            "submissions/graveyard/PHYS-0001/artifacts/my-script.py",
        ])
        self.assertEqual(results, [])

    def test_working_tree_scan_finds_root_and_loose_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "submissions" / "solutions" / "CS-0001").mkdir(parents=True)
            (root / "submissions" / "graveyard" / "PHYS-0001" / "artifacts").mkdir(parents=True)
            (root / "artifacts").mkdir()
            (root / "artifacts" / "my-script.py").write_text("print(0)\n", encoding="utf-8")
            (root / "submissions" / "graveyard" / "PHYS-0001" / "alice-dead-end.json").write_text("{}\n", encoding="utf-8")
            (root / "submissions" / "graveyard" / "PHYS-0001" / "artifacts" / "ok.py").write_text("ok\n", encoding="utf-8")
            (root / "submissions" / "solutions" / "CS-0001" / "loose.py").write_text("x\n", encoding="utf-8")
            found = sl.stray_artifact_paths(root)
        self.assertEqual(
            found,
            ["artifacts/my-script.py", "submissions/solutions/CS-0001/loose.py"],
        )


class ReferencedArtifactTests(unittest.TestCase):
    def test_pr_rechecks_manifest_when_its_artifact_is_edited_or_moved(self) -> None:
        import contextlib
        import io
        import subprocess
        from unittest import mock

        with mock.patch.object(sys, "path", [str(ROOT / "scripts"), *sys.path]):
            import verify_submissions as vs

        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            submissions = root / "submissions"
            solutions = submissions / "solutions"
            home = solutions / "CS-0001"
            manifest = home / "rynkatze-spec-audit-ring-vs-q.json"
            artifact = home / "artifacts" / "rynkatze-spec-audit-ring-vs-q-reproducer.json"
            artifact.parent.mkdir(parents=True)
            manifest.write_bytes((ROOT / manifest.relative_to(root)).read_bytes())
            artifact.write_text("{}", encoding="utf-8")

            def git(*args: str) -> None:
                subprocess.run(
                    ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid", *args],
                    cwd=root, check=True, capture_output=True,
                )

            def verify(base: str) -> tuple[int, str]:
                output = io.StringIO()
                with (
                    mock.patch.object(vs, "ROOT", root),
                    mock.patch.multiple(
                        sl, ROOT=root, SUBMISSIONS=submissions, SOLUTIONS_DIR=solutions,
                        GRAVEYARD_DIR=submissions / "graveyard",
                    ),
                    mock.patch.object(sl, "catalog", return_value={"CS-0001": {"id": "CS-0001"}}),
                    mock.patch.object(sys, "argv", ["verify_submissions.py", "--base", base]),
                    mock.patch.dict("os.environ", {"GITHUB_STEP_SUMMARY": ""}),
                    contextlib.redirect_stdout(output),
                ):
                    status = vs.main()
                return status, output.getvalue()

            git("init")
            git("add", ".")
            git("commit", "-m", "Add audit and its evidence")
            status, output = verify("HEAD")
            self.assertEqual(status, 0, output)
            self.assertIn("0 file(s)", output)

            artifact.write_text('{"updated": true}', encoding="utf-8")
            git("commit", "-am", "Update audit evidence")
            status, output = verify("HEAD^")
            self.assertEqual(status, 0, output)
            self.assertIn(f"[PASS] {manifest.relative_to(root)}", output)

            git("mv", str(artifact), str(artifact.with_name("renamed.json")))
            git("commit", "-m", "Rename audit evidence")
            status, output = verify("HEAD^")
            self.assertEqual(status, 1, output)
            self.assertIn("artifact_file not found", output)


class WorkingTreeScanTests(unittest.TestCase):
    def test_repo_has_no_stray_artifact_paths(self) -> None:
        self.assertEqual(sl.stray_artifact_paths(), [])


if __name__ == "__main__":
    unittest.main()
