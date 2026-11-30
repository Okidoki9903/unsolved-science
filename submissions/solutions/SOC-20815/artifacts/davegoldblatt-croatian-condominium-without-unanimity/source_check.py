"""ESTABLISHMENT OF OWNERSHIP OF A SEPARATE PART OF REAL PROPERTY (CONDOMINIUM) AT THE REQUEST OF THE CO-OWNER WHO HAS THE APPROPRIATE CO-OWNERSHIP SHARE – SOME OPEN QUESTIONS

Only the author's abstract was available. It establishes that the author reports divergent Croatian judicial and doctrinal views and uses the 1975 Austrian Act as a reference point. It does not show which answer the author reaches, what the statutory text says, or how courts ruled. The proposed coding of decisions addresses the classification question only. It does not state current Croatian law and is not legal advice.

Constructed paired case: one co-owner holds a co-ownership share that is accepted as appropriate for a specific flat and asks to establish condominium over it. In case A, all co-owners agree. In case B, another co-owner refuses. Both positions allow case A. Only the position that a share-based request can succeed without agreement among all co-owners allows case B, so only case B separates the two views the abstract reports.

The source evidence is the author’s abstract on the publication or repository site. The check is limited to that abstract.
"""

KIND = 'html_abstract'
SOURCE_URL = 'https://ojs.srce.hr/index.php/pravni-vjesnik/article/view/4710'
EDITION_SHA256 = 'b1c2c540189858b3abf44cc956b44d7098b789a58d5261cc732f52983df9d208'
ANCHORS = [(1, 'different points of view about the question'), (1, 'lack of agreement between all co-owners')]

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
