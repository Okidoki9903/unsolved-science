"""The Commission Investigation into Pay TV Services: Open Questions

The supplied pages are Paramount's commitments text in Case AT.40023, not the 2014 article named in the catalog. They contain the preamble (the Commission's preliminary view and the conditions under which the commitments are offered), the review clause, the non-circumvention clause, and parts of the monitoring-trustee and Paramount-duties clauses. No substantive commitment clause appears in them. The commitments are given without admission of infringement, so the document establishes no Article 101 violation and no market effect. The proposed coding tests compliance with the clause types the Commission's concerns address.

A consumer living and located in another EEA state who contacts Sky unprompted falls within the concern as described. Sky directing its own marketing at that state is not described in the passage as part of the objection. A consumer who resides in Sky's territory but is temporarily located elsewhere does not meet the conjunctive 'residing and located' wording.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://ec.europa.eu/competition/antitrust/cases/dec_docs/40023/40023_5274_2.pdf'
EDITION_SHA256 = '37587a2b80f50fb4d9c1085bc55d4f93304f31114f1a4e020023fcf3c962e6ad'
ANCHORS = [(1, 'prevent or limit Sky from responding to unsolicited requests'), (1, 'without admission of infringement by Paramount')]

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
