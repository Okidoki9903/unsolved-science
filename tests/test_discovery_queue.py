"""Read-only review routing over untrusted metadata."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import discovery_queue as dq  # noqa: E402


def snapshot(number=1, **kwargs):
    doc = dict(problem_id="MATH-10000", contribution_type="reduction",
               novelty={"class": "new_result"}, summary="Two counterexamples",
               artifact_file="artifacts/table.json")
    doc.update(kwargs)
    root = "submissions/solutions/MATH-10000/"
    return dict(number=number, headRefOid="a" * 40, path=root + "work.json", doc=doc,
                files=[{"path": root + name} for name in ("work.json", "artifacts/table.json", "artifacts/p.lean")],
                checks={"validate-and-verify": "SUCCESS", "lean-verify": "SUCCESS"})


class ReviewQueueTests(unittest.TestCase):
    def test_claim_routes_to_recomputation_even_with_failed_triage(self):
        row = snapshot()
        row["checks"]["triage-and-verify"] = "FAILURE"
        item = dq.route(row)
        self.assertEqual(item["lane"], "recompute")
        self.assertIn("counterexample", item["signals"])
        self.assertIn("inspect triage diagnostic", item["pending"])
        for key in ("points", "solved", "eligible", "author", "verified"):
            self.assertNotIn(key, item)

    def test_lean_green_still_needs_statement_review(self):
        row = snapshot(proof_file="artifacts/p.lean")
        self.assertEqual(dq.route(row)["lane"], "statement")
        row["checks"]["lean-verify"] = "SKIPPED"
        self.assertEqual(dq.route(row)["lane"], "validation")

    def test_incomplete_or_unsafe_evidence_never_opened(self):
        for path in ("artifacts/../../outside", "/tmp/none", "artifacts/missing.json", r"artifacts\bad"):
            self.assertEqual(dq.route(snapshot(artifact_file=path))["lane"], "validation")
        row = snapshot()
        row["checks"] = {}
        self.assertEqual(dq.route(row)["lane"], "validation")

    def test_duplicates_and_mixed_heads_are_rejected(self):
        first = snapshot()
        second = snapshot()
        second["headRefOid"] = "b" * 40
        second["path"] = second["files"][0]["path"] = "submissions/solutions/MATH-10000/other.json"
        for other in (first, second, {}, snapshot(number=True)):
            with self.assertRaises(ValueError):
                dq.build(map(json.dumps, [first, other]))

    def test_reproducible_groups_preserve_reproductions(self):
        rows = [snapshot(8), snapshot(3), snapshot(2, novelty={"class": "reproduction"})]
        report = dq.build(map(json.dumps, rows))
        self.assertEqual(report, dq.build(map(json.dumps, reversed(rows))))
        self.assertEqual(report["lanes"], {"recompute": 2, "replication": 1})
        self.assertEqual([r["number"] for r in report["queue"]], [3, 8, 2])

    def test_limits_claims_and_reports_bad_rows_without_echoing_input(self):
        item = dq.route(snapshot(summary="x" * 2000))
        self.assertTrue(item["truncated"])
        self.assertEqual(len(item["claim"]), 1200)
        for bad in ("invalid", " " * (dq.MAX_LINE + 1)):
            with self.assertRaisesRegex(ValueError, "snapshot at line 1"):
                dq.build([bad])


if __name__ == "__main__":
    unittest.main()
