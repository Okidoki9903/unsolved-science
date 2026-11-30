"""Going Nordic—Can the Nordic model tackle grand challenges and be a beacon to follow?

Only the author abstract is available. It reports the authors' synthesis: high within-Nordic variation, a trend toward broader actor involvement, and incremental, often early solutions. It does not report case-level timing, actor counts or causal findings. The proposed test would make the authors' adaptability claim checkable across the challenge types the abstract names. It does not assume any particular result.

Hypothetical cases, not drawn from the special issue. In one, a Nordic country regulates gig-platform work before such work becomes widespread. In the other, a retirement-age reform passes only after years of fiscal pressure. Both may be incremental, but only the first is early. The authors say challenges are solved 'often', not always, at an early stage, so one late case does not refute the claim. The test is whether early responses are common within both the exogenous and the endogenous set rather than confined to one.

The source evidence is the publisher-deposited author abstract in Crossref. The check is limited to that abstract.
"""

KIND = 'crossref_abstract'
SOURCE_URL = 'https://api.crossref.org/works/10.1111/rego.12494'
EDITION_SHA256 = 'b1ee573553ce65e995382b4ba1ce2f87917237208dcc0ac2d3c8281390965336'
ANCHORS = [(1, 'challenges are solved incrementally and often at an early stage'), (1, 'a broader range of actors involved in the policy')]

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
