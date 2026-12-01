#!/usr/bin/env python3
"""Unit tests for Block 4: statement enrichment (A-01), not_actionable filter, and duplicate-of-A01 scoring."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "tools"))

import build_community as bc  # noqa: E402
import enrich_statements as es  # noqa: E402
import submission_lib as sl  # noqa: E402


class StatementEnrichmentTests(unittest.TestCase):
    def test_arxiv_extract_marks_extracted_unreviewed_with_quote_and_url(self) -> None:
        prob = {
            "id": "ARXM-99999",
            "title": "Sample Graph Conjecture",
            "statement": "Peer-reviewed open frontier in math. Ready for anti-loophole formalization.",
            "statement_status": "missing",
            "sources": ["arXiv:2401.01234v1"],
        }
        xml = """<?xml version="1.0" encoding="UTF-8"?>
        <feed xmlns="http://www.w3.org/2005/Atom">
          <entry>
            <summary>We study chromatic bounds on sparse graphs. It remains open whether every triangle-free planar graph of girth at least 6 admits a balanced 3-coloring with bounded discrepancy.</summary>
          </entry>
        </feed>"""

        def fake_get(url: str) -> tuple[int, str]:
            self.assertIn("export.arxiv.org", url)
            return 200, xml

        updated, outcome = es.enrich_entry(prob, http_get=fake_get)
        self.assertEqual(outcome, "extracted_unreviewed")
        self.assertEqual(updated["statement_status"], "extracted_unreviewed")
        self.assertIn("remains open whether every triangle-free planar graph", updated["statement_source_quote"])
        self.assertEqual(updated["statement_source_url"], "https://arxiv.org/abs/2401.01234v1")

    def test_openalex_abstract_reconstructs_and_extracts(self) -> None:
        prob = {
            "id": "FORM-99999",
            "title": "Optimal Regret Bound",
            "statement": "Peer-reviewed open frontier. Ready for anti-loophole formalization.",
            "statement_status": "missing",
            "sources": ["https://openalex.org/W123456789"],
        }
        payload = json.dumps({
            "doi": "https://doi.org/10.1234/example",
            "abstract_inverted_index": {
                "Does": [0], "there": [1], "exist": [2], "a": [3], "polynomial-time": [4],
                "algorithm": [5], "achieving": [6], "optimal": [7], "regret": [8],
                "under": [9], "heavy-tailed": [10], "bandit": [11], "feedback?": [12],
            },
        })
        updated, outcome = es.enrich_entry(prob, http_get=lambda _u: (200, payload))
        self.assertEqual(outcome, "extracted_unreviewed")
        self.assertEqual(updated["statement_source_url"], "https://doi.org/10.1234/example")
        self.assertIn("Does there exist a polynomial-time algorithm", updated["statement_source_quote"])

    def test_unextractable_entry_marked_not_actionable(self) -> None:
        prob = {
            "id": "SOC-99999",
            "title": "Broad Review",
            "statement": "Peer-reviewed open frontier. Ready for anti-loophole formalization.",
            "statement_status": "missing",
            "sources": [],
        }
        updated, outcome = es.enrich_entry(prob, http_get=lambda _u: (404, ""))
        self.assertEqual(outcome, "not_actionable")
        self.assertEqual(updated["statement_status"], "not_actionable")

    def test_grokipedia_queried_before_wikipedia(self) -> None:
        seen_urls: list[str] = []

        def fake_get(url: str) -> tuple[int, str]:
            seen_urls.append(url)
            if "grokipedia.com" in url:
                return 200, (
                    "<html><body><p>A well-known open problem asks whether every even integer greater than 2 "
                    "can be expressed as the sum of two prime numbers, and this conjecture remains unsolved today.</p></body></html>"
                )
            return 404, ""

        prob = {"id": "MATH-99999", "title": "Goldbach Conjecture", "statement_status": "missing", "sources": []}
        updated, outcome = es.enrich_entry(prob, http_get=fake_get)
        self.assertEqual(outcome, "extracted_unreviewed")
        self.assertTrue(seen_urls[0].startswith("https://grokipedia.com/page/"))
        self.assertEqual(len(seen_urls), 1)

    def test_batch_size_cap_enforces_max_500(self) -> None:
        with self.assertRaises(ValueError):
            es.run_batch(max_entries=501)

    def test_duplicate_of_a01_earns_zero_points_while_substantive_audit_keeps_points(self) -> None:
        template_prob = {
            "id": "MATH-10001",
            "domain": "Formal Sciences",
            "statement": "Peer-reviewed open frontier in math. Ready for anti-loophole formalization.",
            "statement_status": "missing",
        }
        a01_audit = {
            "problem_id": "MATH-10001",
            "contribution_type": "spec_audit",
            "github_handle": "alice",
            "models_or_engines": ["human"],
            "summary": "Template entry is unfalsifiable because statement is missing.",
            "date": "2026-12-01",
            "spec_issue": {
                "loophole": "Template entry is unfalsifiable and boilerplate with no verifier.",
                "proposed_fix": "Replace with a real statement.",
            },
        }
        substantive_audit = {
            "problem_id": "MATH-10001",
            "contribution_type": "spec_audit",
            "github_handle": "bob",
            "models_or_engines": ["human"],
            "summary": "Already solved in arXiv:2401.01234 Theorem 3.",
            "date": "2026-12-01",
            "spec_issue": {
                "loophole": "This problem was already proved in arXiv:2401.01234 Theorem 3.",
                "proposed_fix": "Mark resolved_elsewhere citing arXiv:2401.01234.",
            },
        }
        self.assertTrue(bc.is_duplicate_of_a01(a01_audit, template_prob))
        self.assertFalse(bc.is_duplicate_of_a01(substantive_audit, template_prob))

        # Check end-to-end leaderboard points for a real template entry in catalog.
        cat = sl.catalog()
        real_missing_pid = next(pid for pid, p in cat.items() if p.get("statement_status") == "missing")
        a01_audit["problem_id"] = real_missing_pid
        substantive_audit["problem_id"] = real_missing_pid
        rows = [
            sl.Result(path=f"submissions/solutions/{real_missing_pid}/alice-a01.json", ok=True, data=a01_audit),
            sl.Result(path=f"submissions/solutions/{real_missing_pid}/bob-real.json", ok=True, data=substantive_audit),
        ]
        people = {c["handle"]: c for c in bc.contributor_entries(rows, bc.Signer())}
        self.assertEqual(people["alice"]["points"], 0)
        self.assertIn("duplicate-of-A01", people["alice"]["verified_baselines"][0]["title"])
        self.assertEqual(people["bob"]["points"], 50)

    def test_frontend_hides_not_actionable_by_default_and_provides_filter(self) -> None:
        html = (ROOT / "web" / "problems" / "index.html").read_text(encoding="utf-8")
        js = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn('id="statement-filter"', html)
        self.assertIn('value="not_actionable"', html)
        self.assertIn('p.statement_status === "not_actionable"', js)


if __name__ == "__main__":
    unittest.main(verbosity=2)
