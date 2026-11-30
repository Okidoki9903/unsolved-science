"""Offene Fragen zum Kaufrecht des chinesischen Zivilgesetzbuches – Ein Vergleich mit dem deutschen und europäischen Recht

The passages supplied here are the article's German abstract (page 1) and English abstract (page 15). They establish Möllers's 2021 comparative characterization and the three areas he flags; they do not show the specific Code articles or his detailed doctrinal analysis. The proposed test addresses later judicial concretization and is not a statement of current Chinese law.

Constructed case: one hidden defect found several months after delivery and reported promptly once found, in two versions. In one a retailer buys stock; in the other a private consumer buys the same item for home use. Under a uniform inspection duty, both versions are judged by the same rule. The record assumes, without support in the abstracts, that a consumer-oriented regime of the kind Möllers uses as his comparator would not hold the private consumer to that duty. The proposed coding counts a court as having concretized the rule only if the two versions come out differently.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://www.zchinr.org/index.php/zchinr/article/download/2145/2153'
EDITION_SHA256 = '65bffabe2aea9c677cf45f4c6911bdbd1336eb5e81327699c9f79e7914169ef7'
ANCHORS = [(1, 'der Untersuchungspflicht, der Reihenfolge kaufrechtlicher Gewährleistungsansprüche'), (15, 'more seller-friendly and thus more business-friendly than European sales law')]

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
