"""Political Freedom as an Open Question

The essay is normative political theory that uses survey and turnout figures as illustrations. It does not estimate the link between partisanship and satisfaction, and it does not report whether the survey recorded party support. The proposed breakdown and its predicted pattern are this record's derivation from Chrobak's diagnostic claim. The calculation uses only the reported figures, and the August 2017 levels are derived from the stated changes.

Constructed pair: two respondents both answer 'satisfied with how democracy works.' One is satisfied because their party governs. The other opposes the government but is satisfied because opposing views are still treated as legitimate in public debate. The raw item scores them the same. Only the second answer reflects the respect for different worldviews that Chrobak calls the fundamental issue (p.7). The pair is illustrative, not data.

Derived from the reported changes, net satisfaction moved from 40 minus 52 (that is, -12) in August 2017 to 48 minus 43 (+5), a 17-point net swing. The record's derived test asks whether this swing sits mainly among ruling-party supporters, as a partisan reading of the item would suggest. Arithmetic: (48 - 43) - ((48 - 8) - (43 + 9)) = 17.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://doi.org/10.26913/avant.2019.01.05'
EDITION_SHA256 = '2aa5dab61a33644ed7e574e5401abebbe7fc4ec806366f75e28df368bf9ea967'
ANCHORS = [(7, 'equivalent to the question of support for a given ruling party'), (7, 'high voter turnout does not have to translate')]
WORKED_COMPARISON = ('(48 - 43) - ((48 - 8) - (43 + 9))', '17')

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
