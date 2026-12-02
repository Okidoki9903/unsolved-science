"""Harmonious interpretation, lex specialis, and IHL-compliance in Ukraine and the Netherlands v Russia: an open question on the right to life

Pages 1 to 4 of the blog post set out the authors' reading of the judgment. They prefer a Hassan-style reading of Article 2 but concede it is hard to justify in formal terms. The proposed test addresses only the inverse question. It does not cover jurisdiction or the law on the use of force between States (jus ad bellum), and it makes no claim about current law.

Paired case: the extrajudicial killings of civilians and soldiers hors de combat in occupied territory (paras 1036-1045). For these the Court found 'no evidence … to suggest that the use of force might have been justified under international humanitarian law' (para 1042) and held Russia responsible for an administrative practice in violation of Article 2 for the period 11 May 2014 to 16 September 2022. These killings fall on the settled side. Constructed witness case: a strike on an active enemy combatant that fully complies with IHL, by a State that has not derogated and over which Article 2 jurisdiction is established. Only a case of this kind forces the inverse question.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://ora.ox.ac.uk/objects/uuid:7dac5fd3-19b0-4e5d-a150-ed8f22d53ee2/files/s7m01bp41m'
EDITION_SHA256 = '0310f6e86a4d7d5ea24492cb68239fad821624b5136bf5486e9f026af609d063'
ANCHORS = [(4, 'The harder question is the inverse one'), (3, 'breach of IHL will constitute a breach of IHRL')]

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
