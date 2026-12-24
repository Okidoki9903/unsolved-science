"""Some Open Problems in Cooperative Games

The source gives the six-score example and the values the classical rules produce on it: 7 for the arithmetic mean, 7.75 for the 2/3 trimmed mean, and 7.50 for the 1/3 trimmed mean and the median. It also gives the common-sense result of 8, which the Coherent Majority Average reaches. It states the game-based evaluation idea and the sub-additive or inessential criterion. It reports no computed games for any rule. It describes the Anti Collusion Average's collusion index only as based on scores across the whole competition. The manipulations, the 0–10 bound and the use of absolute shifts are illustrative constructions on the source's scores. The proposed test is the evaluation the authors pose as open.

Use the source's six scores 2, 7, 7, 8, 9, 9 on an assumed 0–10 scale, and track one direction of manipulation at a time. Under the arithmetic mean, two judges at 7 raising their scores to 10 shift the result by 1. That is exactly the sum of their solo upward shifts of 0.5 each, so there is no surplus. Their largest solo shifts are downward, 7/6 each, and those are also additive. Under the median, either judge at 9 dropping to 0 alone moves the result from 7.5 to 7. That shift of 0.5 is the largest either can force alone, since raising a 9 to 10 leaves 7.5. Both together move the result to 4.5, a superadditive gain.

Illustrative: under the median, the two judges who scored 9 gain 2 points of downward distortion by colluding, beyond the sum of their solo distortions. The same comparison under the arithmetic mean gives 0. Arithmetic: ((7 + 8) / 2 - (2 + 7) / 2) - 2 * ((7 + 8) / 2 - (7 + 7) / 2) = 2.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://zenodo.org/records/14332566/files/fulltext.pdf'
EDITION_SHA256 = '4f5a1e307eaeda0c756c4589daf46e7886daa123a9685fc1c3ad2437258502fb'
ANCHORS = [(3, 'case of collusion among some suppliers of such data'), (4, 'sub-additive or inessential, then there is no advantage')]
WORKED_COMPARISON = ('((7 + 8) / 2 - (2 + 7) / 2) - 2 * ((7 + 8) / 2 - (7 + 7) / 2)', '2')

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
    if WORKED_COMPARISON:
        expression, expected = WORKED_COMPARISON
        value = evaluate(parse(expression, mode="eval"))
        if value != Fraction(expected):
            raise ValueError("Worked comparison failed.")
        print("Worked comparison:", expression, "=", value)
