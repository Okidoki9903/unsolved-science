"""Governing Collaborative Value Creation in the Context of Grand Challenges: A Case Study of a Cross-Sectoral Collaboration in the Textile Industry

Only the author abstract is available. It supports the authors' claim, from one longitudinal, participatory case in the textile industry, that three mechanisms coevolving with collaborative tensions aided value creation and helped facilitate private value capture, integrated into a process model. The abstract reports no comparison cases, and its single case does not by itself establish generalization. No methods beyond those named in the abstract are assumed. The proposed test separates shared value creation, private capture and the collaboration's survival.

Constructed case, not data: two phases with the same rise in partners' private capture. In one, shared output rises. In the other, it is flat. If the collaboration continues in both, survival is consistent with private capture alone sustaining it, and shared value creation is not needed for survival in that comparison. A phase where tensions wane with none of the three mechanisms active would be a control that a single case may not provide.

The source evidence is the publisher-deposited author abstract in Crossref. The check is limited to that abstract.
"""

KIND = 'crossref_abstract'
SOURCE_URL = 'https://api.crossref.org/works/10.1177/0007650320930657'
EDITION_SHA256 = '47370235c81160417c3439bae6049ab3e9ba1e303e1f2b988e467ca44b685fd0'
ANCHORS = [(1, 'three governance mechanisms—safeguarding, bundling and connecting'), (1, 'helped facilitate private value capture')]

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
