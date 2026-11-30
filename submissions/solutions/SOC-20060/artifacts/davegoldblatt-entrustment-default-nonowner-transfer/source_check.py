"""TRANSFER OF CHATTELS BY NON-OWNERS: STILL AN OPEN PROBLEM

This record is based only on the author's abstract. The abstract characterizes current law only as arbitrary and unpredictable, and sets out a proposed reform principle. The article's detailed historical or case analysis is not available here, and the abstract names no jurisdiction or doctrine. The test checks the internal coherence of the proposal, not its fit with any existing law.

These are constructed cases. Owner A lends goods to a dealer, who sells them without authority. Owner B's goods are stolen and then sold. Under the entrustment principle, A takes the risk of the dealer's misdealing. B entrusted the goods to no one, so the principle does not place the risk on B, and the abstract does not state B's outcome. Under the second principle, a security-interest holder who entrusted the goods would take the same risk as A, unless a specific security scheme supplies an exception under the third principle.

The source evidence is the author’s abstract on the publication or repository site. The check is limited to that abstract.
"""

KIND = 'html_abstract'
SOURCE_URL = 'https://www.cambridge.org/core/journals/cambridge-law-journal/article/abs/transfer-of-chattels-by-nonowners-still-an-open-problem/5744FB9C80D7F6B4B84F8CCEDD5DFFEF'
EDITION_SHA256 = 'c33a2dbf88a9e75138a697eb9d1e6755b2b86b9ddd2b35e875773ca79d826839'
ANCHORS = [(1, 'a background rule of entrustment'), (1, 'apply to all proprietary interests and not simply to ownership')]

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
