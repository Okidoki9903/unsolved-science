"""New modes of managing grand challenges: Cross-sector collaboration and the refugee crisis of the Asia Pacific

The paper gives a qualitative account of why the government contracted out (predominantly the temporal challenges of the crisis) and of the contracting history. It proposes two mechanisms, structural design and adaptive governance to encourage ambidextrous management, with Proposition 1 stating the structural-design claim. It does not estimate effects of design on outcomes. The proposed test addresses only whether contract-structure changes at the same sites line up with changes in documented performance. It makes no judgment on the policy itself.

Compare Manus Island while G4S held the contract with Manus Island after Transfield took it over as head contractor. The site and policy goal are the same and the contract structure differs, which is the contrast Proposition 1 needs. Detainee numbers and other conditions may still change over time and should be recorded alongside. The IOM period is a weaker comparison: the paper notes that an incoming government abandoned offshore processing before the post-2012 contracts, so policy changed along with structure.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://purehost.bath.ac.uk/ws/files/196073929/Aust_Jnl_Management_2019_Grand_challenges_refugees_AAM_final_version.pdf'
EDITION_SHA256 = '660ae69c49079fa247cc3d29c7b45bd08920ce23c7661dbfb3fe80a3c16f8699'
ANCHORS = [(26, 'structural design of the cross-sector collaboration creates incentives'), (13, 'the Australian government consolidated the private contracts on both islands')]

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
