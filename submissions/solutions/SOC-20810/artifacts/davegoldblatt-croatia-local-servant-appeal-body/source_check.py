"""Službenički odnosi u lokalnoj i područnoj (regionalnoj) samoupravi u Hrvatskoj – regulacija i otvorena pitanja

This is a doctrinal and descriptive article covering ZSN-era regulation as of 2018. Rajko's ranking of the appeal structure as the largest deficiency is hedged ('vjerojatno') and comparative, relative to state service. He lists other open issues as well: uncritically copied state norms, formalistic annual evaluation, and extending the 2017 state-service carve-out to local service. He reports no data on appeal outcomes. The comparison above is a constructed empirical test that his argument implies, not something the article performs. Nothing here states current Croatian law.

Illustrative paired case (constructed, not data): the head of a city administrative department issues a first-instance decision transferring a subordinate servant. The servant's appeal is decided by the gradonačelnik, the same executive who appointed that head. An equivalent pre-2017 transfer decision concerning a ministry servant is appealed to the Civil Service Board. Exclusions: local officials (dužnosnici, persons elected to political functions) are outside Rajko's analysis. He does not treat auxiliary employees (namještenici) separately, noting that their position is largely the same as servants'. Rajko applies 'local' to both levels: municipalities and cities, and counties.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://hrcak.srce.hr/file/287346'
EDITION_SHA256 = '1b8a7845ee6031472946915b6489b863fd6ab5faf6c01e515fb4a8f825c4545d'
ANCHORS = [(8, 'odlučuje izvršno tijelo iste lokalne jedinice'), (8, 'Odbor za državnu službu, kao specijalizirano, neovisno tijelo')]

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
from xml.etree import ElementTree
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
    if KIND == "pubmed_xml":
        root = ElementTree.fromstring(raw)
        abstract = root.findall(".//Article/Abstract/AbstractText")
        return [" ".join("".join(section.itertext()) for section in abstract)]
    if KIND == "pdf" or (KIND == "browser_pdf" and raw.startswith(b"%PDF")):
        if KIND == "pdf" and sha256(raw).hexdigest() != EDITION_SHA256:
            raise ValueError("Different PDF edition; check the specified version.")
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "article.pdf"
            p.write_bytes(raw)
            result = subprocess.run(["pdftotext", "-layout", str(p), "-"], capture_output=True, check=True)
        text = result.stdout.decode()
        return [text] if KIND == "browser_pdf" else text.split("\f")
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
    parser.add_argument("source", type=Path, nargs="?", help="the source PDF, HTML, XML, deposited JSON or browser text export")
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
