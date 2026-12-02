#!/usr/bin/env python3
"""A re-run of the importer adds new problems only: existing records, ids, statuses and audit fields stay as they are."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import ingest_massive as im  # noqa: E402


def problem(pid: str, title: str, url: str, **extra: object) -> dict:
    return {
        "id": pid, "title": title, "domain": "Formal Sciences", "field": "Mathematics", "subfield": "Number Theory",
        "scinet_subfield_id": "mathematics__number-theory", "status": "open", "spec_audit": "community_audit_needed",
        "source_type": "openalex_literature", "statement": "s",
        "verification": {"tier": "tier1_formal", "verifier_repo": f"verifiers/pending/{pid.lower()}"},
        "agent_prompt_hint": f"Audit & formalize open problem {pid}.",
        "sources": [{"label": "x", "url": url}], **extra,
    }


class RerunTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        d = pathlib.Path(self.tmp.name)
        self.saved = (im.SHARDS_DIR, im.MANIFEST_FILE, im.REPORT_FILE)
        im.SHARDS_DIR, im.MANIFEST_FILE, im.REPORT_FILE = d / "shards", d / "manifest.json", d / "report.json"
        self.existing = [
            problem("FORM-20001", "Open problems in sieve theory", "https://doi.org/10.1/abc",
                    status="resolved_elsewhere", resolved_elsewhere={"reason": "r", "source": "s", "marked_on": "2026-12-01"}),
            problem("FORM-20007", "Open questions on prime gaps", "https://openalex.org/W1",
                    spec_audits=[{"path": "p", "by": "alice", "date": "2026-11-30"}]),
        ]
        im.SHARDS_DIR.mkdir()
        shards = []
        for dom, slug in im.DOMAIN_SLUGS.items():
            items = self.existing if dom == "Formal Sciences" else []
            (im.SHARDS_DIR / f"{slug}.json").write_text(json.dumps(items, separators=(",", ":")), encoding="utf-8")
            shards.append({"domain": dom, "slug": slug, "path": f"./data/shards/{slug}.json"})
        (im.SHARDS_DIR / "flagship.json").write_text("[]", encoding="utf-8")
        im.MANIFEST_FILE.write_text(json.dumps({"shards": shards}), encoding="utf-8")
        im.merge_and_write([], [])
        self.before = self.snapshot()

    def tearDown(self) -> None:
        im.SHARDS_DIR, im.MANIFEST_FILE, im.REPORT_FILE = self.saved
        self.tmp.cleanup()

    def snapshot(self) -> dict[str, bytes]:
        return {p.name: p.read_bytes() for p in im.SHARDS_DIR.iterdir()} | {"manifest": im.MANIFEST_FILE.read_bytes()}

    def shard(self) -> list[dict]:
        return json.loads((im.SHARDS_DIR / "formal-sciences.json").read_text(encoding="utf-8"))

    def test_refetching_the_same_sources_changes_nothing(self) -> None:
        refetched = [problem("FORM-20001", "Open Problems in Sieve Theory.", "https://doi.org/10.1/ABC/"),
                     problem("FORM-20002", "Renamed upstream", "https://openalex.org/W1")]
        im.merge_and_write([], refetched)
        self.assertEqual(self.snapshot(), self.before)

    def test_new_problem_gets_the_next_free_id_even_when_the_fetcher_reused_one(self) -> None:
        im.merge_and_write([], [problem("FORM-20001", "A survey of open problems in additive combinatorics", "https://doi.org/10.1/new")])
        shard = self.shard()
        self.assertEqual(shard[:2], self.existing)
        self.assertEqual(shard[2]["id"], "FORM-20008")
        self.assertEqual(shard[2]["verification"]["verifier_repo"], "verifiers/pending/form-20008")
        self.assertIn("FORM-20008", shard[2]["agent_prompt_hint"])
        self.assertEqual(shard[2]["tags"], ["survey"])

    def test_new_seed_record_is_kept_even_if_its_title_exists(self) -> None:
        seed = problem("NT-0001", "Open questions on prime gaps", "https://example.org/seed")
        im.merge_and_write([seed], [])
        self.assertIn("NT-0001", [p["id"] for p in self.shard()])
        flagship = json.loads((im.SHARDS_DIR / "flagship.json").read_text(encoding="utf-8"))
        self.assertEqual([p["id"] for p in flagship], ["NT-0001"])

    def test_dry_run_writes_nothing(self) -> None:
        im.merge_and_write([], [problem("FORM-20003", "Open problems in sumsets", "https://doi.org/10.1/x")], dry_run=True)
        self.assertEqual(self.snapshot(), self.before)

    def test_missing_shard_stops_the_run(self) -> None:
        (im.SHARDS_DIR / "formal-sciences.json").unlink()
        with self.assertRaises(SystemExit):
            im.merge_and_write([], [])

    def test_missing_manifest_with_shards_stops_the_run(self) -> None:
        im.MANIFEST_FILE.unlink()
        with self.assertRaises(SystemExit):
            im.merge_and_write([], [])

    def test_unknown_domain_stops_the_run(self) -> None:
        with self.assertRaises(SystemExit):
            im.merge_and_write([], [problem("X-20001", "Open problems in alchemy", "https://doi.org/10.1/al", domain="Alchemy")])
        self.assertEqual(self.snapshot(), self.before)

    def test_full_range_stops_the_run(self) -> None:
        with self.assertRaises(SystemExit):
            im.assign_ids([problem("FORM-20001", "t", "u")], {"FORM-29999"})


class KeyAndTitleTests(unittest.TestCase):
    def test_arxiv_doi_abs_and_pdf_links_are_the_same_paper(self) -> None:
        keys = {im.source_key(problem("X-1", "t", u)) for u in (
            "https://doi.org/10.48550/arXiv.2101.00001", "http://arxiv.org/abs/2101.00001v2", "https://arxiv.org/pdf/2101.00001v1.pdf")}
        self.assertEqual(keys, {"arxiv:2101.00001"})

    def test_result_titles_anywhere_in_the_title(self) -> None:
        for bad in (
            "A FORMAL PROOF OF THE KEPLER CONJECTURE",
            "A Simple Proof of the A2 Conjecture",
            "Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture",
            "The ternary Goldbach conjecture is true",
            "Solutions to four open problems on quorum colorings of graphs",
            "Disproving the Peres conjecture by showing Bell nonlocality from bound entanglement",
            "Steering Bound Entangled States: A Counterexample to the Stronger Peres Conjecture",
        ):
            self.assertTrue(im.is_solution_announcing_title(bad), bad)

    def test_open_problem_titles_are_kept(self) -> None:
        for ok in (
            "Towards a proof of the Riemann hypothesis",
            "Partial solutions to the Erdos unit distance problem",
            "Open problems and solutions for graph colouring",
            "Polynomials with solutions of bounded height",
            "Consequences if the Riemann hypothesis is true",
            "Super-resolution for microscopy: open problems",
            "Solving the happy ending problem for arbitrary n",
            "Review: solutions for grand challenges in goat and sheep production",
            "Open problems in deep learning: solutions for the next decade",
            "Counterexamples for machine learning: open questions",
            "Proof of concept for a quantum memory: open problems",
            "Type I error control when the null hypothesis is true",
            "A tool for protein design and a proof of principle of its use",
        ):
            self.assertFalse(im.is_solution_announcing_title(ok), ok)


if __name__ == "__main__":
    unittest.main()
