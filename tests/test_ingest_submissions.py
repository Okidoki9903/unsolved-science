#!/usr/bin/env python3
"""Unit tests for scripts/ingest_submissions.py (SSH-signed batch verification & grouped commit)."""
from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import scripts.ingest_submissions as ingest  # noqa: E402


def _init_temp_git_repo(path: pathlib.Path) -> None:
    (path / "submissions" / "solutions").mkdir(parents=True, exist_ok=True)
    (path / "submissions" / "graveyard").mkdir(parents=True, exist_ok=True)
    (path / "README.md").write_text("# temp repo\n", encoding="utf-8")
    subprocess.run(["git", "init", "-q"], cwd=path, check=True)
    subprocess.run(
        ["git", "-c", "user.name=Init", "-c", "user.email=init@example.com", "add", "README.md"],
        cwd=path,
        check=True,
    )
    subprocess.run(
        ["git", "-c", "user.name=Init", "-c", "user.email=init@example.com", "commit", "-q", "-m", "init"],
        cwd=path,
        check=True,
    )


class TestIngestSubmissions(unittest.TestCase):
    def test_batch_groups_passing_items_into_one_commit_with_coauthors_and_rejects_bad_items(self) -> None:
        strassen_payload = json.loads(
            (ROOT / "verifiers" / "cs-0001-matmul-rank" / "example_strassen_2x2.json").read_text(encoding="utf-8")
        )

        # Two valid submissions from two distinct authors + three invalid submissions
        pending = [
            {
                "submission_id": "11111111-aaaa-bbbb-cccc-000000000001",
                "github_user": "alice-dev",
                "problem_id": "CS-0001",
                "created_at": "2026-12-05T10:00:00Z",
                "payload": {
                    "contribution_type": "milestone",
                    "milestone_id": "CS-0001.M1",
                    "models_or_engines": ["local-solver"],
                    "summary": "Strassen 2x2 exact rank-7 tensor verification via SSH-signed API.",
                    "payload": strassen_payload,
                    "novelty": {
                        "class": "reproduction",
                        "searched": ["github_repo", "arxiv"],
                        "claim_delta": "Reproduces known Strassen 2x2 rank-7 baseline via signed API batch test.",
                    },
                    "impact": {
                        "what": "Checks the exact 2x2 matrix multiplication rank-7 decomposition.",
                        "why_it_matters": "Exercises automated tensor-rank verification end-to-end.",
                        "honest_size": "ant",
                        "honest_size_reason": "Reproduces a known 1969 decomposition for pipeline validation.",
                        "if_scaled": "If extended to 4x4 with rank below 49, it could speed up dense linear algebra.",
                        "limits": "Applies only to 2x2 matrices and does not improve any frontier record.",
                    },
                },
            },
            {
                "submission_id": "22222222-aaaa-bbbb-cccc-000000000002",
                "github_user": "bob-researcher",
                "problem_id": "PHYS-0001",
                "created_at": "2026-12-05T10:05:00Z",
                "payload": {
                    "contribution_type": "dead_end",
                    "category": "theoretical_barrier",
                    "models_or_engines": ["local-analysis"],
                    "approach": "Purely 2D local planar stabilizer layout on square lattice without non-local checks",
                    "reason": "Blocked by the Bravyi-Poulin-Terhal bound k*d^2 = O(n) for geometrically local 2D stabilizer codes.",
                    "summary": "Documented 2D local qLDPC obstruction submitted via SSH-signed API.",
                },
            },
            # Invalid #1: fails real CS-0001 verifier (bad tensor decomposition)
            {
                "submission_id": "33333333-aaaa-bbbb-cccc-000000000003",
                "github_user": "charlie-bad",
                "problem_id": "CS-0001",
                "created_at": "2026-12-05T10:06:00Z",
                "payload": {
                    "contribution_type": "milestone",
                    "milestone_id": "CS-0001.M1",
                    "models_or_engines": ["local-solver"],
                    "summary": "Invalid rank-1 tensor decomposition that must fail the real CS-0001 verifier.",
                    "payload": {"n": 2, "U": [[[1, 0], [0, 0]]], "V": [[[1, 0], [0, 0]]], "W": [[[1, 0], [0, 0]]]},
                    "novelty": {
                        "class": "reproduction",
                        "searched": ["github_repo"],
                        "claim_delta": "Intentionally broken tensor to verify rejection path.",
                    },
                    "impact": {
                        "what": "Tests verifier rejection of an invalid tensor decomposition.",
                        "why_it_matters": "Ensures invalid API submissions never enter main.",
                        "honest_size": "ant",
                        "honest_size_reason": "Negative test payload only.",
                        "if_scaled": "Could catch malformed automated submissions before merge.",
                        "limits": "Synthetic failure case.",
                    },
                },
            },
            # Invalid #2: handle spoofing (payload.github_handle != SSH-authenticated github_user)
            {
                "submission_id": "44444444-aaaa-bbbb-cccc-000000000004",
                "github_user": "dave-spoof",
                "problem_id": "PHYS-0001",
                "created_at": "2026-12-05T10:07:00Z",
                "payload": {
                    "github_handle": "someone-else",
                    "contribution_type": "dead_end",
                    "category": "theoretical_barrier",
                    "models_or_engines": ["local-analysis"],
                    "approach": "Spoofed handle attempt",
                    "reason": "Should be rejected immediately because handle does not match SSH identity.",
                },
            },
            # Invalid #3: duplicate of item #1 payload in the same batch
            {
                "submission_id": "55555555-aaaa-bbbb-cccc-000000000005",
                "github_user": "eve-dup",
                "problem_id": "CS-0001",
                "created_at": "2026-12-05T10:08:00Z",
                "payload": {
                    "contribution_type": "milestone",
                    "milestone_id": "CS-0001.M1",
                    "models_or_engines": ["local-solver"],
                    "summary": "Duplicate Strassen 2x2 tensor payload submitted in the same batch.",
                    "payload": strassen_payload,
                    "novelty": {
                        "class": "reproduction",
                        "searched": ["github_repo"],
                        "claim_delta": "Duplicate test payload.",
                    },
                    "impact": {
                        "what": "Tests duplicate payload rejection within one ingest batch.",
                        "why_it_matters": "Prevents duplicate claims entering in the same batch.",
                        "honest_size": "ant",
                        "honest_size_reason": "Duplicate test case.",
                        "if_scaled": "Could stop spam duplicates automatically.",
                        "limits": "Test only.",
                    },
                },
            },
        ]

        with tempfile.TemporaryDirectory() as td:
            tmp_repo = pathlib.Path(td)
            _init_temp_git_repo(tmp_repo)

            # Pre-load real catalog and milestones before pointing submission roots at tmp_repo
            ingest.sl.catalog()
            ingest.sl.milestones()
            with (
                mock.patch.object(ingest.sl, "ROOT", tmp_repo),
                mock.patch.object(ingest.sl, "SUBMISSIONS", tmp_repo / "submissions"),
                mock.patch.object(ingest.sl, "SOLUTIONS_DIR", tmp_repo / "submissions" / "solutions"),
                mock.patch.object(ingest.sl, "GRAVEYARD_DIR", tmp_repo / "submissions" / "graveyard"),
                mock.patch.object(ingest, "_existing_payload_hashes", return_value=set()),
            ):
                result = ingest.process_batch(pending, repo_root=tmp_repo, commit=True, push=False, dry_run=False)

            self.assertEqual(result["processed"], 5)
            self.assertEqual(result["accepted_count"], 2, result["rejected"])
            self.assertEqual(result["rejected_count"], 3)
            self.assertTrue(result["commit_sha"])

            # Verify exactly ONE new commit was created (2 total commits including init)
            count = subprocess.check_output(["git", "rev-list", "--count", "HEAD"], cwd=tmp_repo, text=True).strip()
            self.assertEqual(count, "2")

            # Verify anonymous committer and exact Co-authored-by trailers for both distinct authors
            commit_msg = subprocess.check_output(["git", "log", "-1", "--format=%an <%ae>%n%B"], cwd=tmp_repo, text=True)
            self.assertIn("Unsolved Maintainer <maintainers@unsolved.science>", commit_msg)
            self.assertIn("Co-authored-by: alice-dev <alice-dev@users.noreply.github.com>", commit_msg)
            self.assertIn("Co-authored-by: bob-researcher <bob-researcher@users.noreply.github.com>", commit_msg)
            self.assertNotIn("charlie-bad", commit_msg)

            # Verify rejected files were cleaned up and only the 2 accepted files exist
            all_json = sorted(p.relative_to(tmp_repo).as_posix() for p in (tmp_repo / "submissions").rglob("*.json"))
            self.assertEqual(len(all_json), 2, all_json)
            self.assertTrue(any(p.startswith("submissions/solutions/CS-0001/alice-dev-") for p in all_json))
            self.assertTrue(any(p.startswith("submissions/graveyard/PHYS-0001/bob-researcher-") for p in all_json))

            # Verify rejection reasons are populated and descriptive
            rej_by_id = {r["submission_id"]: r["reason"] for r in result["rejected"]}
            self.assertIn("verifier rejected", rej_by_id["33333333-aaaa-bbbb-cccc-000000000003"].lower())
            self.assertIn("does not match", rej_by_id["44444444-aaaa-bbbb-cccc-000000000004"])
            self.assertIn("duplicate", rej_by_id["55555555-aaaa-bbbb-cccc-000000000005"].lower())

    def test_skip_gracefully_when_env_not_configured(self) -> None:
        clean_env = {k: v for k, v in os.environ.items() if k not in ("INGEST_API_URL", "INGEST_API_TOKEN")}
        with mock.patch.dict(os.environ, clean_env, clear=True):
            rc = ingest.main([])
        self.assertEqual(rc, 0)

    def test_disallow_external_file_references_in_api_payload(self) -> None:
        doc, area, err = ingest.normalize_submission_record(
            {
                "submission_id": "abc",
                "github_user": "alice-dev",
                "problem_id": "CS-0001",
                "payload": {"contribution_type": "solution", "proof_file": "artifacts/evil.lean"},
            }
        )
        self.assertIsNone(doc)
        self.assertIn("proof_file", err or "")


if __name__ == "__main__":
    unittest.main(verbosity=2)
