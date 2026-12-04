"""Check that catalog validation catches stale website problem counts."""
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


class CatalogManifestTotalTests(unittest.TestCase):
    def test_manifest_total_matches_domain_shards(self) -> None:
        manifest = json.loads(vp.MANIFEST_PATH.read_text(encoding="utf-8"))
        total = sum(
            len(json.loads((vp.WEB_DIR / shard["path"]).read_text(encoding="utf-8")))
            for shard in manifest["shards"]
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "catalog_manifest.json"
            for declared, expected_status in ((total, 0), (total - 1, 1), (float(total), 1)):
                with self.subTest(declared=declared):
                    manifest["total_problems"] = declared
                    path.write_text(json.dumps(manifest), encoding="utf-8")
                    output = io.StringIO()
                    with patch.object(vp, "MANIFEST_PATH", path), contextlib.redirect_stdout(output):
                        status = vp.main()
                    self.assertEqual(status, expected_status, output.getvalue())
                    if expected_status:
                        self.assertIn("total_problems", output.getvalue())
                        self.assertIn(str(total), output.getvalue())


if __name__ == "__main__":
    unittest.main()
