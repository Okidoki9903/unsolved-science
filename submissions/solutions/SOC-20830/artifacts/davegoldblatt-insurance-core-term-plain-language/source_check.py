"""Pre-contractual information duty and unfair contract terms : open questions and dilemmas

The source is a 2013 doctrinal chapter in the AIDA proceedings. It interprets Directive 93/13/EEC and the Principles of European Insurance Contract Law. It cites a comparative compendium for national transposition, noting that the core-term exclusion is accepted in, for example, France, the Netherlands and Germany. The excerpted pages present no case counts or court data. The three-feature coding is this record's own operationalization of the author's core-term and plain-language distinction. The record attributes the reading to the author and does not state current law.

Constructed illustration, not data: a clause limiting theft cover to vehicles that were locked. Stated plainly in the information document, it circumscribes the insured risk. On the author's account it is then outside the fairness test even if it might be unfair. The identical clause printed in small letters and complex professional language comes within reach of the test. A non-negotiated arbitration clause in the same document can be assessed however clearly it is written, because it is not a core term. Being assessable does not make either clause unfair. Unfairness still requires a significant imbalance, contrary to good faith, to the consumer's detriment.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://aidainsurance.org/files/2020-03/IPID%20Booklet%20Lisbon%202013.pdf'
EDITION_SHA256 = '9d89cd70b616654f166806fe1176d4115d97e22e31061a4555e627f63b2a838e'
ANCHORS = [(89, 'terms which clearly define or circumscribe the insured risk'), (89, 'in a very complex way, written in small letters')]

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
