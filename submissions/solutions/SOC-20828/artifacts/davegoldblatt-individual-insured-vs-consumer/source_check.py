"""CONSUMER PROTECTION IN INSURANCE CONTRACTS - Open questions and dilemmas

The supplied pages are: the Croatian first page (abstract, keywords and the opening 2012 statistic); one footnote fragment on Commission Regulation (EU) No 267/2010; and the English summary. The body of the article is not among them. The proposed table tests the article's 2013 doctrinal account. It does not presume how the article resolves the distinction. The source states only that 'a large number' of the 7,932,620 contracts were with natural persons. Neither the natural-person share nor the consumer share is established. The trade-or-profession criterion is a coding assumption, not a claim from the source. Nothing here states current law or gives legal advice.

Constructed case, not data. One self-employed craftsman buys two policies from the same insurer. One covers household contents (consumer purpose). The other covers workshop equipment (business purpose). If an instrument covers both policies on the article's reading, its operative category is the individual insured. If it covers only the first, its category is the consumer. In that case, any count of natural-person contracts would overstate the population that instrument protects.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://hrcak.srce.hr/file/171925'
EDITION_SHA256 = '5af45a481fe3fef8208156368c6e55d87309687398fc9f973ce3e37ff10644ff'
ANCHORS = [(1, 'velik broj ugovora sklopljen upravo s fizičkim osobama'), (28, 'Insurance contracts concluded with consumers belong')]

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
