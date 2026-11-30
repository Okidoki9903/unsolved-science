"""Negotiating Meaning Systems in Multi-stakeholder Partnerships Addressing Grand Challenges: Homelessness in Western Canada

Only the abstract and part of the reference list are available. They establish the study design (a 16-month ethnography of one partnership in Western Canada, using a negotiated-culture perspective) and the contribution claimed (a process model). They do not establish the model's stages or any empirical findings. The proposed coding test would address whether the model generalizes, and whether the three levels are empirically separable. It does not restate results the authors did not give here.

Constructed contrast, not data from the study. A nonprofit caseworker objects to an intake rule by citing their agency's established practice; this is coded organizational, because that is the level invoked. A city official objects to a definition of 'ending' homelessness by citing public-sector accountability rules; this is coded sectoral. Whether the two parties share a sector does not settle the code, because each actor brings individual, organizational and sectoral meanings at once. The levels are separable only if coders agree on the invoked level and the negotiation then differs by level.

The passages come from the publisher or author-repository HTML version.
"""

KIND = 'html'
SOURCE_URL = 'https://link.springer.com/article/10.1007/s10551-022-05064-7?error=cookies_not_supported&code=e69b9f27-da65-4e79-bdf1-a83739f2fa19'
EDITION_SHA256 = '18c89b074e3eaca5a0e661fe9638903b5814e779e0842853d818bbe041d6f5ef'
ANCHORS = [(1, 'In this 16-month ethnographic study, we take up'), (1, 'negotiate multi-level meaning systems to reach partnership goals')]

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
