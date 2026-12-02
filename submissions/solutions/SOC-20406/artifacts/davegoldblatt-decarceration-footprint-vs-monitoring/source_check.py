"""Policy Recommendations for Meeting the Grand Challenge to Promote Smart Decarceration

The supplied pages are a 2024 policy brief from the Grand Challenge to Promote Smart Decarceration; the catalog lists the item as 2017. The pages contain the issue statement, the four recommendation headings, the opening of the community reinvestment recommendation, and references. The brief cites national counts (1.9 million confined, 3.7 million on probation or parole) but reports no original estimates. The electronic monitoring recommendation appears here only as a heading. The proposed test makes the brief's two stated goals separately measurable. It does not assess whether any policy achieves them.

Illustrative synthetic county: jail falls from 1,000 to 800 because 200 people are placed on electronic monitoring, so supervision rises from 2,000 to 2,200. Incarceration falls by 20 percent, the footprint is unchanged, and the result runs against the brief's monitoring recommendation. A county that diverts the same 200 people to community services with no monitoring shrinks both counts.

Illustrative synthetic county: the confined count fell by 200, but the total footprint (confined plus supervised or monitored) changed by 0. Incarceration fell while the system's overall footprint did not shrink. Arithmetic: (800+2200)-(1000+2000) = 0.

Related work: Daryl Martis’s PR #1856 audits the general benchmark for this policy brief. The county comparison here tests the specific case in which jail counts fall as electronic monitoring expands. https://github.com/Okidoki9903/unsolved-science/pull/1856

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://grandchallengesforsocialwork.org/wp-content/uploads/2024/07/240730-SmartDecarceration_PB_final.pdf'
EDITION_SHA256 = '2fe6b474b89ba5a21a55db946dbd4cd396a66e8606d006593784185116c631e7'
ANCHORS = [(1, 'Stop the increased use of electronic monitoring'), (1, 'shrink the footprint of the criminal legal system')]
WORKED_COMPARISON = ('(800+2200)-(1000+2000)', '0')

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
