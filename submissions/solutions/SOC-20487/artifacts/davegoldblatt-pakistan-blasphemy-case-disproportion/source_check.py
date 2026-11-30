"""The Dilemma of “Blasphemy Laws” in Pakistan – Symptomatic of Unsolved Problems in the Post-Colonial Period?

This is Badry's 2019 historical and doctrinal argument; it is not a statement of current Pakistani law. The proposed test does not reassess her legal critique. It specifies how her empirical claims, a post-1986 rise and disproportion relative to a 3–4% population share, could be checked stage by stage. The 40% figure in the calculation is illustrative and is not a source number.

Badry writes that until the time of her article no one had been executed on a 'blasphemy' indictment. She attributes this to the prosecution or complainant failing to prove the case beyond reasonable doubt, or to a lack of conclusive proof. Yet accused persons have been killed by vigilante justice and may wait years to prove their innocence. Constructed paired case: an accused acquitted on appeal after years in custody and an accused killed before trial both count as 'affected'. Neither appears in a conviction or execution count, so a measure based only on formal sentences would understate the effects she describes.

Illustrative only: if non-Muslims were 4% of the population (the upper end of Badry's 3–4%) but a hypothetical 40% of registered accusations, their representation ratio would be 10. Computing this ratio separately for accusations, convictions and vigilante killings shows where the disproportion arises. Arithmetic: (40/100)/(4/100) = 10.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://journals.akademicka.pl/politeja/article/download/1139/982'
EDITION_SHA256 = 'c6be8c2a03a0dea59bd15c251979d92f19aa14955f1ab602b4a668684d1a68f6'
ANCHORS = [(9, 'although they constitute only 3-4% of the total population'), (10, 'It is true that until now no one has ever been')]
WORKED_COMPARISON = ('(40/100)/(4/100)', '10')

from argparse import ArgumentParser
from ast import BinOp, Constant, Div, Expression, Mult, Add, Sub, UnaryOp, UAdd, USub, parse
from fractions import Fraction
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


def evaluate(node):
    if isinstance(node, Expression):
        return evaluate(node.body)
    if isinstance(node, Constant) and type(node.value) is int:
        return Fraction(node.value)
    if isinstance(node, UnaryOp) and isinstance(node.op, (UAdd, USub)):
        value = evaluate(node.operand)
        return -value if isinstance(node.op, USub) else value
    if isinstance(node, BinOp):
        a, b = evaluate(node.left), evaluate(node.right)
        if isinstance(node.op, Add):
            return a+b
        if isinstance(node.op, Sub):
            return a-b
        if isinstance(node.op, Mult):
            return a*b
        if isinstance(node.op, Div):
            return a/b
    raise ValueError("Unsupported operation in the worked comparison.")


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
    if WORKED_COMPARISON:
        expression, expected = WORKED_COMPARISON
        value = evaluate(parse(expression, mode="eval"))
        if value != Fraction(expected):
            raise ValueError("Worked comparison failed.")
        print("Worked comparison:", expression, "=", value)
