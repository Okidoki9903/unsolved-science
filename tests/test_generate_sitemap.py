from __future__ import annotations

import pathlib
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import generate_sitemap

SITEMAP_NS = {"s": "http://www.sitemaps.org/schemas/sitemap/0.9"}


class GenerateSitemapTests(unittest.TestCase):
    def test_generated_routes_omit_unavailable_page_dates(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            output = pathlib.Path(directory) / "sitemap.xml"
            with patch.object(generate_sitemap, "OUT", output):
                self.assertEqual(generate_sitemap.main(), 0)
            sitemap = ET.parse(output)

        locations = sitemap.findall("s:url/s:loc", SITEMAP_NS)
        self.assertEqual(
            [location.text for location in locations],
            [generate_sitemap.BASE + path for path, _, _ in generate_sitemap.ROUTES],
        )
        self.assertFalse(sitemap.findall("s:url/s:lastmod", SITEMAP_NS))

    def test_published_sitemap_omits_unavailable_page_dates(self) -> None:
        sitemap = ET.parse(generate_sitemap.OUT)
        self.assertTrue(sitemap.findall("s:url/s:loc", SITEMAP_NS))
        self.assertFalse(sitemap.findall("s:url/s:lastmod", SITEMAP_NS))


if __name__ == "__main__":
    unittest.main()
