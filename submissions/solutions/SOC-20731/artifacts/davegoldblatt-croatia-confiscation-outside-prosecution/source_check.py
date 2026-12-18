"""Act on the Procedure of Confiscation of Pecuniary Gain Acquired through a Criminal Offence and Misdemeanour: some open questions and possible solutions

Only page 1 (title and abstract; received November 2011) was supplied. It establishes that the author critically reviews ZOPOIK as a special law, the rule that the procedure runs on the prosecutor's proposal, and confiscation outside criminal proceedings: its legal nature, the impossibility of extended confiscation and its statutory preconditions. It also covers novelties in securing confiscation. This record infers no article details and makes no claim about current Croatian law.

Constructed paired case: two otherwise identical gain-producing offences. In the first, prosecution proceeds; in the second, a circumstance excludes prosecution. Only the second falls within the outside-criminal-proceedings procedure the abstract singles out, and that is the setting in which the author discusses the impossibility of extended confiscation. The analysis must say why that procedure's nature or preconditions produce the difference. The abstract itself does not say how extended confiscation is treated in the first case.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://hrcak.srce.hr/file/129687'
EDITION_SHA256 = '8b060817dcf0684f3bf66cd11c5d9a6f3ab148d86340fa096136dbc5e4848fa9'
ANCHORS = [(1, 'imovinske koristi izvan kaznenog postupka'), (1, 'samog postupka i mjere oduzimanja')]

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
