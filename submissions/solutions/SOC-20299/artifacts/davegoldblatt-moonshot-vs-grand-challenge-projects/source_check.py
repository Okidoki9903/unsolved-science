"""Policy-driven projects: Empowering the world to confront grand challenges

This is a 2024 reflective essay ('Reflections on Europe'). It proposes the moonshot/bet-the-company versus grand challenge project distinction and the mission-oriented versus challenge-driven policy distinction. It asserts that projects called for by grand challenges tend to fall short of their goals. The pages supplied report no systematic outcome comparison. The proposed test would check whether the authors' classification predicts shortfall.

The authors give NASA's Apollo moon landing as a moonshot example; on this record's reading, its goal had a single verifiable technical end state. As a constructed contrast, a project meant to deliver a Sustainable Development Goal target faces goals that stakeholders contest and that keep evolving, so it is a grand challenge project. Classes are fixed before outcomes, so a grand challenge project that misses its target through a purely technical delay still counts in the grand challenge class. Recording the cause of each shortfall shows whether any gap between the classes comes from problem complexity or from ordinary technical delay.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://re.public.polimi.it/bitstream/11311/1278102/1/Policy-driven%20projects%20IN%20PRESSpdf.pdf'
EDITION_SHA256 = '334aba1eca7405ee54f6c11552aabf12a5d1af3f007fe85181d19d4312fa0923'
ANCHORS = [(4, 'confront tractable problems and hurdles of mainly a technical'), (1, 'projects tend to fall short of their')]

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
