"""Some open questions related to the minimum wage in the Republic of Serbia

Only page 1 was supplied: the article header and the authors' Serbian-language summary. It establishes that the minimum wage is determined from three inputs: the minimum price of labor set under the Labor Law, working time, and the taxes and contributions paid from wages. It also poses whether, under the Government and Social-Economic Council decisions, the minimum price of labor can be viewed as a net hourly amount for the work engagement of all persons regardless of legal basis. The page begins an argument in favour of that position ('Ова­квом ста­ву у при­лог го­во­ри…'), but the text is cut off. The authors' full reasoning, their conclusion and actual rates are therefore not shown. The calculation uses synthetic figures. These are the authors' 2023 arguments, not current law.

Paired case: an employee and a person working on another legal basis each work 160 hours. Under a net, all-persons reading, both must take home at least the floor times the hours. Under a gross reading, both take-home amounts can fall below that figure by the amount deducted. Under an employee-only reading, the floor does not bind the non-employee's pay at all. Comparing the two workers isolates the coverage question. Comparing either worker's take-home pay with floor×hours isolates the net question.

Illustrative only: with a synthetic hourly floor of 300 dinars, 160 hours, and a hypothetical 20% deduction, treating the floor as gross rather than net leaves the worker 9600 dinars short of the net reading (48000 versus 38400). Arithmetic: 300*160 - 300*160*80/100 = 9600.

PDF pages are counted from 1. The check matches both passages against the cited edition.
"""

KIND = 'pdf'
SOURCE_URL = 'https://scindeks-clanci.ceon.rs/data/pdf/0550-2179/2023/0550-21792304241A.pdf'
EDITION_SHA256 = '175b40b2bd0638c2d5f735ccdb960c7a6a6356bef60eb2a0b5c6713ae1b1a3ff'
ANCHORS = [(1, 'без об\xadзи\xadра на прав\xadни основ њи\xadхо\xadвог ра\xadда'), (1, 'по\xadсма\xadтра\xadти као не\xadто из\xadнос')]
WORKED_COMPARISON = ('300*160 - 300*160*80/100', '9600')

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
