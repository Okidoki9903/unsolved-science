#!/usr/bin/env python3
"""Regression tests for regenerating the catalog's language templates."""
from __future__ import annotations

import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent


class BuildNarrativesTests(unittest.TestCase):
    def test_regenerates_templates_and_enriches_flagship_in_sharded_catalog(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            script = root / "scripts" / "build_narratives.py"
            script.parent.mkdir()
            shutil.copyfile(ROOT / "scripts" / script.name, script)
            data = root / "web" / "data"
            shards = data / "shards"
            shards.mkdir(parents=True)
            manifest = data / "catalog_manifest.json"
            manifest.write_text(json.dumps({
                "flagship_path": "./data/shards/flagship.json",
                "shards": [{"path": "./data/shards/formal-sciences.json"}],
            }), encoding="utf-8")
            flagship = {"id": "CS-0001", "plain_hook": {"en": "Curated English copy"}}
            other = {"id": "MATH-10000", "statement": "A curated technical statement.",
                     "source_type": "openalex_literature", "impact_cascade": {"en": ["Example"]}}
            paths = [shards / "flagship.json", shards / "formal-sciences.json"]
            for path, records in zip(paths, [[flagship], [flagship, other]]):
                path.write_text(json.dumps(records), encoding="utf-8")

            run = subprocess.run([sys.executable, str(script)], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            templates = json.loads((data / "field_narratives.json").read_text(encoding="utf-8"))
            self.assertEqual(set(templates["Formal Sciences"]), {"en", "fr", "es", "zh", "ar", "hi"})
            for path in paths:
                updated = json.loads(path.read_text(encoding="utf-8"))[0]
                self.assertEqual(updated["plain_hook"]["en"], "Curated English copy")
                self.assertTrue(updated["plain_hook"]["fr"])
                self.assertTrue(updated["impact_cascade"]["zh"]["unlock_1"])
            self.assertEqual(json.loads(paths[1].read_text(encoding="utf-8"))[1], other)


if __name__ == "__main__":
    unittest.main()
