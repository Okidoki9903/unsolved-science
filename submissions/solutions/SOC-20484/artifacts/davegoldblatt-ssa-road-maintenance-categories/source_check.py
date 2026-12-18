"""Road maintenance policies in Sub-Saharan Africa: unsolved problems and acting strategies

The source passages establish five things: the authors' qualitative argument, World Bank figures on 1980s network condition (about half of paved and roughly 80% of unpaved roads needing reconstruction), the 1990s minimum need estimates for rehabilitation and maintenance, the European Commission's 22.1% share of sectoral ODA to the region in the 1990s, and EC transport aid growth rates (7.9% per year in 1985–1992, 13.6% in 1993–1999). The passages do not report a project-level classification. They do not contain the Section 3 problem list, and they do not show the authors' statement on routine and preventive maintenance, which is truncated. None of these is inferred here.

Constructed hypothetical, not data: a grant that resurfaces a paved trunk road is periodic maintenance. A grant that funds yearly grading and drainage clearing of an unpaved rural road is routine maintenance. The two must be classified differently before any claim about donor progress by category can be checked. Under the 1990s need estimates as supplied, both fall into the single 'maintenance' total. A problem that recurs identically in road and health or water projects in the same country would fit the cross-sector reading. A problem that appears only in road projects would not.

Using the source's 1990s minimum need estimates, rehabilitation needs were about 6 times maintenance needs. Because maintenance appears as a single total, these figures cannot show how much of the need was periodic versus routine and preventive. Those are the categories the authors' conclusion separates. Arithmetic: 27500 / 4600 = 275/46.

The two passages were checked in the published browser text. Supply a saved copy of the article or its text export to check them offline.
"""

KIND = 'browser_article'
SOURCE_URL = 'https://www.sciencedirect.com/science/article/abs/pii/S0967070X01000099'
EDITION_SHA256 = '13b93c357aca12f51abc91b5b8636c34755cca492b27b4e00135eda5ec80fdbe'
ANCHORS = [(1, 'some progress in the funding of periodical road maintenance'), (1, 'found mainly outside the road transportation sector')]
WORKED_COMPARISON = ('27500 / 4600', '275/46')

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
