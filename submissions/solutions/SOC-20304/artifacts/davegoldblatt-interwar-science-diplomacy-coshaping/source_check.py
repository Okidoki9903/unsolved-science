"""Governing Technosciences in the Age of Grand Challenges: A European Historical Perspective on the Entanglement of Science, Technology, Diplomacy, and Democracy

This is a historical-interpretive argument. In these passages the authors support coexistence and co-shaping with illustrative cases: the Technical Committee, and the International Institute of Intellectual Co-operation, founded in 1924, which became UNESCO after the Second World War. The passages do not document how any body's outputs were negotiated or what they produced. The coding test would show whether co-shaping can be told apart from realist coexistence; it would not re-establish the history.

Eijkman's pre-war World Capital, where scientists and experts would forge solutions to global issues and enforce them as law, is the replacement case. Apart from the Peace Palace, now home to the International Court of Justice, that vision never came into being. The League's Technical Committee, made up of civil engineers and member-state representatives, is the candidate co-shaping case. A body of state delegates alone is a constructed appendix comparator, not one the passages describe.

The two passages were checked in the published browser text. Supply a saved copy of the article or its text export to check them offline.
"""

KIND = 'browser_article'
SOURCE_URL = 'https://www.academia.edu/114925835/Governing_Technosciences_in_the_Age_of_Grand_Challenges_A_European_Historical_Perspective_on_the_Entanglement_of_Science_Technology_Diplomacy_and_Democracy'
EDITION_SHA256 = '2fa45876f8c360fda35e2de1ca050b25f785d90a7a95463dfa9dd37b52f88e70'
ANCHORS = [(1, 'did not replace diplomatic relations. Instead, both coexisted'), (1, 'better off if science replaced diplomacy')]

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
