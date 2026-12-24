"""The Judgments Convention: Some Open Questions

The supplied document is IBA Information Document No 8 (February 2017) on the 2016 preliminary draft, not the 2020 article named in the catalog. It records practitioner disagreement and the IBA's drafting proposals and reasons, attributed to the IBA at that date. It does not show how any later text or any court treats express consent, and nothing here states current law. The proposed classification exercise isolates the cases on which the competing definitions diverge.

The contested case is a defendant who appears and argues only the merits without contesting jurisdiction. Some attorneys call this express consent and others do not, and the IBA says its proposed Article 5(1)(f) separately addresses a situation some legal traditions would treat as tacit assent. A defendant who files a written acceptance of jurisdiction after service is a clear express-consent case inside the service-based window. A consent clicked in a clickwrap agreement before the suit is filed falls outside 'in the course of the proceedings'; the IBA says the limitation exists to prevent exactly this. Consent given after the defendant learns of the filing but before formal service is outside the window under the service-based definition and inside it under the constructed knowledge-based one. Against a consumer or an employee, bracketed sub-paragraph 1(e) applies only if the consent was given before the court.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://assets.hcch.net/docs/03311845-08cd-4048-953b-285914e44e25.pdf'
EDITION_SHA256 = '8907b023c945f04ed4f839bdcb4146816d83a16fd65390176f17facbba10529e'
ANCHORS = [(20, 'Attorneys from different States disagree as to the meaning'), (20, 'prevents a situation where a soon-to-be plaintiff bullies or tricks')]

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
