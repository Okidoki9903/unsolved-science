"""Innovation Policy for Grand Challenges. An Economic Geography Perspective

This is a conceptual synthesis of existing literature. The authors state that solutions depend heavily on local skills, competencies, absorptive capacity and regional culture. They state that geographical proximity offers certain advantages for coordinating interaction. They cite Hansen (2015) as empirical support that non-spatial proximity can substitute for geographical proximity, while holding that, all things equal, proximate collaboration is easier. They report no new causal estimate. The proposed test checks whether the capability/network distinction, including both forms of network failure, predicts which regions respond to coordination policy.

Constructed classification, not data. Region A has firms in a related technological field but little cross-organisation interaction: this is a sparse-network failure. Region B has the same competencies, but its actors cooperate only within a closed incumbent circle: this is a closely-tied network failure, where more of the same interaction would not help. Region C lacks the competencies: this is a capabilities failure, where a coordination program alone should not be expected to work. The authors' contrast between the Ruhr environmental technology industry (developed out of need) and fuel cells (emerging where related competences exist) concerns how capabilities originate, not network failure.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://lup.lub.lu.se/search/files/3627170/8046705.pdf'
EDITION_SHA256 = '3d3d48867401ba503f8bdfb2ef133d3761f4bfb504384d069dcb893e9d4dfa90'
ANCHORS = [(16, 'Even when relevant stakeholders are present in the region'), (8, 'lack of appropriate competencies and resources')]

from argparse import ArgumentParser
from hashlib import sha256
from html import unescape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(c.lower() for c in unicodedata.normalize("NFKC", text) if c.isalnum())


class WebText(HTMLParser):
    def __init__(self):
        super().__init__()
        self.text = []
        self.attributes = []
        self.suppressed = 0

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "nav", "noscript", "svg", "footer", "header"):
            self.suppressed += 1
        if tag == "meta":
            self.attributes += [v for _, v in attrs if v]

    def handle_endtag(self, tag):
        if tag in ("script", "style", "nav", "noscript", "svg", "footer", "header"):
            self.suppressed = max(0, self.suppressed-1)

    def handle_data(self, data):
        if not self.suppressed:
            self.text.append(data)


def source_pages(raw):
    if KIND == "pdf":
        if sha256(raw).hexdigest() != EDITION_SHA256:
            raise ValueError("Different PDF edition; check the specified version.")
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "article.pdf"
            p.write_bytes(raw)
            result = subprocess.run(["pdftotext", "-layout", str(p), "-"], capture_output=True, check=True)
        return result.stdout.decode().split("\f")
    if KIND in ("crossref_abstract", "pubmed_abstract"):
        payload = json.loads(raw)
        if KIND == "crossref_abstract":
            s = payload["message"]["abstract"]
        else:
            s = payload["resultList"]["result"][0]["abstractText"]
        text = " ".join(unescape(re.sub(r"<[^<>]*>", " ", s)).split())
        if sha256(text.encode()).hexdigest() != EDITION_SHA256:
            raise ValueError("The deposited abstract changed.")
        return [text]
    p = WebText()
    p.feed(raw.decode(errors="replace"))
    return [" ".join(p.text + p.attributes)]


if __name__ == "__main__":
    parser = ArgumentParser(description="Verify the cited primary-source passages.")
    parser.add_argument("source", type=Path, nargs="?", help="the source PDF, HTML or deposited JSON")
    args = parser.parse_args()
    if args.source:
        data = args.source.read_bytes()
    else:
        request = Request(SOURCE_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response:
            data = response.read()
    pages = source_pages(data)
    for number, excerpt in ANCHORS:
        if not 1 <= number <= len(pages) or normalized(excerpt) not in normalized(pages[number-1]):
            raise ValueError(f"Missing source passage in document/page {number}.")
    print("Both primary-source passages verified.")
