"""The new Act on right to access information – genesis and open questions

Only the author's abstract was available. The abstract states the following. The second Croatian Act has been in force since March 2013. It rests on the foundation of the 2003 Act (amended 2010/2011). In most segments it makes a step forward: in defining the obliged public-sector entities, upgrading the test of proportionality and public interest, strengthening the powers of the independent supervisory authority, and enlarging the mandatory active measures of the public sector. The abstract lists open questions but reports no methods or case data. It does not identify which bodies hold the separated controls or how they interact. The proposed classification addresses only the supervision-split question as the author framed it in 2014. It does not state current Croatian law.

Constructed case, not data. Someone requests a ministry contract that names private individuals. Variant (a): the access-side control orders disclosure with the names redacted, and the data-protection-side control raises no objection. The pair is consistent. Variant (b): the access-side control orders full disclosure after the proportionality and public-interest test, while the data-protection-side control treats publishing the names as impermissible. The pair is divergent. Only variant (b) shows a conflict attributable to separate controls. A contract containing no personal data cannot show such a conflict at all.

The source evidence is the author’s abstract on the publication or repository site. The check is limited to that abstract.
"""

KIND = 'html_abstract'
SOURCE_URL = 'https://hrcak.srce.hr/clanak/177257'
EDITION_SHA256 = 'ab7e7afbbfcd99d9103f5d57495f0e1b93530e8d02b4474e41deda957bece14a'
ANCHORS = [(1, 'organizational separation of control over access of information'), (1, 'protection of personal data')]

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
