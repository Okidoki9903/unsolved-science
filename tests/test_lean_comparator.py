"""End-to-end tests for the Lean CI checker, with optional Docker isolation."""

from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
SELFTEST = ROOT / "formal" / "selftest"
sys.path.insert(0, str(ROOT / "tools"))
import lean_check  # noqa: E402


class Comparator(unittest.TestCase):
    def test_changed_auxiliary_file_replays_alongside_declared_proof(self):
        sandbox = os.environ.get("UNSOLVED_LEAN_TEST_SANDBOX") == "1"
        if lean_check.lean_bin() is None and not sandbox:
            self.skipTest("Lean toolchain not installed")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            challenge = root / "formal/challenges/TEST-1.lean"
            challenge.parent.mkdir(parents=True)
            shutil.copyfile(SELFTEST / "ComparatorChallenge.lean", challenge)
            git = ["git", "-C", tmp, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid"]
            subprocess.run([*git, "init", "-q"], check=True)
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-qm", "Pin challenge"], check=True)
            base = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()

            submission = root / "submissions/solutions/TEST-1"
            package = submission / "artifacts/example-proof"
            package.mkdir(parents=True)
            primary = package / "Proof.lean"
            shutil.copyfile(SELFTEST / "ComparatorSolution.lean", primary)
            (submission / "example-proof.json").write_text(json.dumps({
                "problem_id": "TEST-1",
                "proof_file": "artifacts/example-proof/Proof.lean",
            }), encoding="utf-8")
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-qm", "Add declared proof"], check=True)
            proof_commit = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()

            aux = package / "AuxCheck.lean"
            aux.write_text("theorem auxiliary (n : Nat) : n + 0 = n := Nat.add_zero n\n", encoding="utf-8")
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-qm", "Add auxiliary check"], check=True)

            def run_changed(comparison_base):
                output = StringIO()
                args = ["--changed", comparison_base, "--require-compile", "--require-kernel-recheck"]
                if sandbox:
                    args.append("--sandbox")
                with patch.object(lean_check, "ROOT", root), redirect_stdout(output):
                    status = lean_check.main(args)
                return status, output.getvalue()

            for comparison_base in (base, proof_commit):
                with self.subTest(base=comparison_base):
                    status, report = run_changed(comparison_base)
                    self.assertEqual(status, 0, report)
                    self.assertIn("2/2 Lean file(s) passed.", report)
                    self.assertEqual(report.count("lake check passed"), 2, report)
                    self.assertEqual(report.count("lake comparator matched"), 1, report)

            shutil.copyfile(SELFTEST / "should_fail/comparator/FixedCase.lean", primary)
            status, report = run_changed(proof_commit)
            self.assertEqual(status, 1, report)
            self.assertIn("theorem statement do not match", report)

    def test_pinned_statement(self):
        sandbox = os.environ.get("UNSOLVED_LEAN_TEST_SANDBOX") == "1"
        if lean_check.lean_bin() is None and not sandbox:
            self.skipTest("Lean toolchain not installed")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            challenge = root / "formal" / "challenges" / "TEST-1.lean"
            challenge.parent.mkdir(parents=True)
            shutil.copyfile(SELFTEST / "ComparatorChallenge.lean", challenge)
            git = ["git", "-C", tmp, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid"]
            subprocess.run([*git, "init", "-q"], check=True)
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-qm", "Pin challenge"], check=True)
            base = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()

            # PR verification must use the base challenge even when the PR removes it.
            challenge.unlink()
            proofs = root / "submissions" / "solutions" / "TEST-1" / "artifacts"
            proofs.mkdir(parents=True)
            with patch.object(lean_check, "ROOT", root):
                solution = proofs / "Matching proof.lean"
                shutil.copyfile(SELFTEST / "ComparatorSolution.lean", solution)
                result = lean_check.check_file(solution, sandbox=sandbox, base=base)
                self.assertTrue(result.ok, result.errors)
                self.assertTrue(result.kernel_rechecked)
                self.assertTrue(any("matched the pinned" in n for n in result.notes), result.notes)
                cases = {
                    "FixedCase.lean": "theorem statement do not match",
                    "ExtraHypothesis.lean": "theorem statement do not match",
                    "ChangedDefinition.lean": "Const does not match",
                }
                for name, diagnostic in cases.items():
                    fixture = SELFTEST / "should_fail" / "comparator" / name
                    with self.subTest(fixture=name):
                        path = proofs / fixture.name
                        shutil.copyfile(fixture, path)
                        result = lean_check.check_file(path, sandbox=sandbox, base=base)
                        self.assertTrue(result.kernel_rechecked, result.errors)
                        self.assertFalse(result.ok)
                        self.assertIn(diagnostic, " ".join(result.errors))

                link = proofs / "Link.lean"
                link.symlink_to(solution.name)
                result = lean_check.check_file(link, static_only=True)
                self.assertFalse(result.ok)
                self.assertIn("without symlinks", " ".join(result.errors))

                subprocess.run([*git, "add", "."], check=True)
                subprocess.run([*git, "commit", "-qm", "Submit proofs"], check=True)
                self.assertIn(solution, lean_check.changed_lean(base))
                plan = root / "plan"
                self.assertEqual(lean_check.main(["--changed", base, "--plan", str(plan)]), 0)
                self.assertEqual(plan.read_text(encoding="utf-8"), "files=5\nmathlib=false\n")


if __name__ == "__main__":
    unittest.main()
