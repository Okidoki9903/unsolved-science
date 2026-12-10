#!/usr/bin/env python3
"""Schema, catalog-consistency, and UI/CLI checks for seed/catalog_notes.json."""
from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
FORBIDDEN_HYPE_RE = re.compile(r"\b(?:ai refuted|ai solved|breakthrough)\b", re.I)


class CatalogNotesTests(unittest.TestCase):
    def test_seed_validates_against_schema_and_catalog(self) -> None:
        seed_path = ROOT / "seed" / "catalog_notes.json"
        self.assertTrue(seed_path.is_file())
        data = json.loads(seed_path.read_text(encoding="utf-8"))
        schema = sl.load_schema("catalog-notes.schema.json")
        errs = sl.validate_schema(data, schema)
        self.assertEqual(errs, [], f"Schema validation errors: {errs}")

        catalog = sl.catalog()
        seen_pids: set[str] = set()
        for row in data["notes"]:
            pid = row["problem_id"]
            self.assertIn(pid, catalog, f"Unknown problem_id in catalog_notes.json: {pid}")
            self.assertNotIn(pid, seen_pids, f"Duplicate note for {pid}")
            seen_pids.add(pid)
            self.assertEqual(row["card_url"], f"/problems/#{pid}")
            # Sober factual wording: no leaked emails, no sensationalist wording
            blob = " ".join(str(row.get(k, "")) for k in ("note", "open_follow_up", "paper_ref", "source"))
            self.assertIsNone(EMAIL_RE.search(blob), f"Email found in catalog note for {pid}")
            self.assertIsNone(FORBIDDEN_HYPE_RE.search(blob), f"Sensational phrasing in {pid}")

    def test_form_21075_and_arxc_30050_notes_present_and_accurate(self) -> None:
        generated = bc.catalog_notes()
        by_pid = {n["problem_id"]: n for n in generated["notes"]}

        self.assertIn("FORM-21075", by_pid)
        f = by_pid["FORM-21075"]
        self.assertIn("Z_8", f["note"])
        self.assertIn("Result 3.15", f["note"])
        self.assertIn("Abobala", f["note"])
        self.assertIn("2026-12-04", f["note"])
        self.assertIn("order 12", f["note"])
        self.assertEqual(f["paper_url"], "https://doi.org/10.54216/gjmsa.010104")

        self.assertIn("ARXC-30050", by_pid)
        a = by_pid["ARXC-30050"]
        self.assertIn("Gutin", a["note"])
        self.assertIn("Conjecture 5.4", a["note"])
        self.assertIn("weaken", a["open_follow_up"].lower())
        self.assertEqual(a["paper_url"], "http://arxiv.org/abs/0805.3901v3")

    def test_cli_brief_displays_catalog_notes(self) -> None:
        for pid, needle in (("FORM-21075", "Result 3.15"), ("ARXC-30050", "Conjecture 5.4")):
            out = subprocess.check_output(
                [sys.executable, "tools/unsolved.py", "brief", pid],
                cwd=ROOT,
                text=True,
            )
            self.assertIn("CATALOG & AUTHOR NOTES:", out, pid)
            self.assertIn(needle, out, pid)
            self.assertIn("Open follow-up:", out, pid)

    def test_frontend_loads_and_renders_catalog_notes(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn('catalogNotes: ["data/catalog_notes.json"', app)
        self.assertIn("Catalog &amp; author notes", app)


if __name__ == "__main__":
    unittest.main(verbosity=2)
