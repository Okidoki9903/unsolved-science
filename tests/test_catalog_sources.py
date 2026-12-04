"""Regression tests for catalog source validation."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import validate_problems as vp  # noqa: E402


class CatalogSourcesTests(unittest.TestCase):
    def test_catalog_requires_source_objects_with_text_labels_and_urls(self):
        subfields = json.loads(vp.SUBFIELDS_PATH.read_text(encoding="utf-8"))
        manifest = json.loads(vp.MANIFEST_PATH.read_text(encoding="utf-8"))
        path = vp.WEB_DIR / manifest["shards"][0]["path"]
        problem = json.loads(path.read_text(encoding="utf-8"))[0]
        source = {"label": "Reference", "url": "https://example.org/reference"}

        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            (root / "subfields.json").write_text(json.dumps(subfields), encoding="utf-8")
            (root / "manifest.json").write_text(
                json.dumps({"shards": [{"path": "shard.json", "slug": "test"}]}),
                encoding="utf-8",
            )
            with patch.multiple(
                vp,
                WEB_DIR=root,
                SUBFIELDS_PATH=root / "subfields.json",
                MANIFEST_PATH=root / "manifest.json",
            ):
                cases = (
                    ([], 0),
                    ([source], 0),
                    (1, 1),
                    ([source["url"]], 1),
                    ([{"label": "Reference"}], 1),
                    ([{**source, "label": 1}], 1),
                    ([{**source, "url": None}], 1),
                )
                for sources, expected in cases:
                    with self.subTest(sources=sources), contextlib.redirect_stdout(io.StringIO()) as output:
                        (root / "shard.json").write_text(
                            json.dumps([{**problem, "sources": sources}]), encoding="utf-8"
                        )
                        self.assertEqual(vp.main(), expected, output.getvalue())
                        if expected:
                            self.assertIn(f"[{problem['id']}] sources", output.getvalue())


if __name__ == "__main__":
    unittest.main()
