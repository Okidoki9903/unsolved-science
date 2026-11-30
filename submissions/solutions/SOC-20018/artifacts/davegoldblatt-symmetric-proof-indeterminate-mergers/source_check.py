"""Modern Industrial Economics and Competition Policy: Open Problems and Possible Limits

In the cited footnote, the author raises the symmetric-standard gap and points to Aigner et al. (2007) for an analysis. The passage itself proposes no default rule and reports no count of indeterminate cases. These statements describe the author's 2009 account of the Sony/BMG judgment, not current law. The probability threshold and the three-way coding scheme are constructed for this record and are not taken from the source. The proposed test would make the default for the indeterminate band explicit and measurable.

Merger A has evidence that meets the harm threshold, so the symmetric standard classifies it as a prohibition. Merger B has evidence that is evenly balanced, so the standard classifies it as neither and the default rule alone decides it. A merger that turns on an efficiency claim is a different case, because the burden sits only on the merging companies, so the indeterminate band does not arise symmetrically.

Illustrative only. Suppose both prohibition and clearance require a certainty of 3/4. Harm counts as proved when its probability is at least 3/4. Absence of harm counts as proved when the probability of harm is at most 1/4. The probabilities between 1/4 and 3/4 form a band of width 1/2, and inside it neither side is proved, so the outcome depends entirely on the unstated default. Arithmetic: (3/4) - (1 - 3/4) = 1/2.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://www.sdu.dk/~/media/Files/Om_SDU/Institutter/Miljo/ime/wp/budzinski93.ashx'
EDITION_SHA256 = '516372b2dc64ff7cef6c23aa03ff24fbe3f4e48622fa619a04e9a124c24b0894'
ANCHORS = [(27, 'standard of proof for prohibitions (proof of harm)'), (27, 'neither harm nor the absence of harm can be proved')]
WORKED_COMPARISON = ('(3/4) - (1 - 3/4)', '1/2')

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
